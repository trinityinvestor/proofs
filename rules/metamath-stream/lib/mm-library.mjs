// Metamath library streaming support: find statement boundaries and labels, build the
// dependency graph, and keep saved results made by this machine only.
// This file does NOT check proofs. Every verdict comes from the checker generated from the
// LexLean model (lib/checker.mjs).
// Status: TESTED, NOT PROVED.

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import crypto from "node:crypto";
import { contentKappa } from "./core-bridge.mjs";

const WS = (c) => c === 32 || c === 9 || c === 10 || c === 12 || c === 13;

export function tokenize(bytes) {
  const toks = [];
  let i = 0;
  const n = bytes.length;
  let inComment = false;
  while (i < n) {
    while (i < n && WS(bytes[i])) i++;
    if (i >= n) break;
    const start = i;
    while (i < n && !WS(bytes[i])) i++;
    const tok = Buffer.from(bytes.buffer, bytes.byteOffset + start, i - start).toString("latin1");
    if (inComment) {
      if (tok === "$)") inComment = false;
      continue;
    }
    if (tok === "$(") {
      inComment = true;
      continue;
    }
    toks.push({ tok, start, end: i });
  }
  return toks;
}

export function splitStatements(bytes) {
  const toks = tokenize(bytes);
  const stmts = [];
  let i = 0;
  while (i < toks.length) {
    const t = toks[i].tok;
    if (t === "${" || t === "$}") {
      stmts.push({ kind: t, label: null, from: i, to: i, tokens: [t], complete: true });
      i++;
      continue;
    }
    let j = i;
    while (j < toks.length && toks[j].tok !== "$.") j++;
    const complete = j < toks.length;
    const slice = toks.slice(i, Math.min(j + 1, toks.length));
    const words = slice.map((x) => x.tok);
    let kind = words[0];
    let label = null;
    if (kind !== undefined && !kind.startsWith("$") && words.length > 1) {
      label = words[0];
      kind = words[1];
    }
    stmts.push({ kind, label, from: i, to: Math.min(j, toks.length - 1), tokens: words, complete });
    i = j + 1;
  }
  for (const s of stmts) {
    s.start = toks[s.from].start;
    s.end = toks[s.to].end;
  }
  return { toks, stmts };
}

export function canonicalTokens(tokens) {
  return Buffer.from(tokens.join(" "), "latin1");
}

export function statementBytes(stmt) {
  const e2 = stmt.tokens.indexOf("$=");
  const head = e2 >= 0 ? stmt.tokens.slice(0, e2) : stmt.tokens;
  return canonicalTokens(head);
}

export function statementKappa(stmt) {
  return contentKappa(statementBytes(stmt));
}

export function proofTokens(stmt) {
  const eq = stmt.tokens.indexOf("$=");
  if (eq < 0) return [];
  return stmt.tokens.slice(eq + 1, stmt.tokens.length - 1);
}

export function proofBytes(stmt) {
  return canonicalTokens(proofTokens(stmt));
}

export function proofKappa(stmt) {
  return contentKappa(proofBytes(stmt));
}

export function citedLabels(stmt) {
  const p = proofTokens(stmt);
  if (p[0] === "(") {
    const close = p.indexOf(")");
    return p.slice(1, close < 0 ? p.length : close);
  }
  return p.filter((x) => x !== "?");
}

export function theoremLabels(stmts) {
  return stmts.filter((s) => s.kind === "$p" && s.label && s.complete).map((s) => s.label);
}

export function dependencyGraph(stmts) {
  const dependents = new Map();
  const declared = new Set();
  for (const s of stmts) if (s.label) declared.add(s.label);
  for (const s of stmts) {
    if (s.kind !== "$p" || !s.label) continue;
    for (const c of new Set(citedLabels(s))) {
      if (!declared.has(c)) continue;
      if (!dependents.has(c)) dependents.set(c, new Set());
      dependents.get(c).add(s.label);
    }
  }
  return dependents;
}

export function transitiveDependents(dependents, label) {
  const out = new Set();
  const q = [...(dependents.get(label) || [])];
  while (q.length) {
    const d = q.pop();
    if (out.has(d)) continue;
    out.add(d);
    for (const n of dependents.get(d) || []) if (!out.has(n)) q.push(n);
  }
  return out;
}

// Saved results, local to this machine.
// A saved result counts only if it carries a MAC under a secret kept on this machine
// (created on first use, mode 0600), the checker kappa equals the kappa of the checker
// binary now running, and the claim and proof bytes rehash to the kappas in the key.
// Results loaded from a file or another machine are hints only and are rechecked.

function secretPath() {
  const base = process.env.UOR_STREAM_STATE_DIR || path.join(os.homedir(), ".cache", "uor-stream");
  fs.mkdirSync(base, { recursive: true, mode: 0o700 });
  return path.join(base, "machine-secret.bin");
}

let cachedSecret = null;
function machineSecret() {
  if (cachedSecret) return cachedSecret;
  const p = secretPath();
  if (!fs.existsSync(p)) fs.writeFileSync(p, crypto.randomBytes(32), { mode: 0o600 });
  cachedSecret = fs.readFileSync(p);
  return cachedSecret;
}

function mac(fields) {
  return crypto.createHmac("sha256", machineSecret()).update(fields.join("|")).digest("hex");
}

export class SavedResults {
  constructor(checkerKappa) {
    this.checkerKappa = checkerKappa;
    this.map = new Map();
    this.foreign = new Map();
    this.stats = { hits: 0, misses: 0, rejectedForeign: 0, rejectedRehash: 0, rejectedChecker: 0 };
  }

  key(stmtK, proofK, depsK) {
    return [this.checkerKappa, stmtK, proofK, depsK].join("|");
  }

  put(stmtK, proofK, depsK, verdict) {
    const rec = { checkerKappa: this.checkerKappa, stmtK, proofK, depsK, verdict };
    rec.mac = mac([rec.checkerKappa, stmtK, proofK, depsK, verdict]);
    this.map.set(this.key(stmtK, proofK, depsK), rec);
  }

  get(stmtK, proofK, depsK, claimBytes, proofBytes) {
    const k = this.key(stmtK, proofK, depsK);
    const rec = this.map.get(k) ?? this.foreign.get(k);
    if (!rec) {
      this.stats.misses++;
      return null;
    }
    if (rec.checkerKappa !== this.checkerKappa) {
      this.stats.rejectedChecker++;
      return null;
    }
    const expect = mac([rec.checkerKappa, rec.stmtK, rec.proofK, rec.depsK, rec.verdict]);
    if (typeof rec.mac !== "string" || rec.mac.length !== expect.length ||
        !crypto.timingSafeEqual(Buffer.from(rec.mac), Buffer.from(expect))) {
      this.stats.rejectedForeign++;
      return null;
    }
    if (contentKappa(claimBytes) !== stmtK || contentKappa(proofBytes) !== proofK) {
      this.stats.rejectedRehash++;
      return null;
    }
    this.stats.hits++;
    return rec.verdict;
  }

  loadHints(records) {
    this.foreign = new Map();
    for (const r of records) this.foreign.set([r.checkerKappa, r.stmtK, r.proofK, r.depsK].join("|"), r);
  }

  exportRecords() {
    return [...this.map.values()];
  }
}
