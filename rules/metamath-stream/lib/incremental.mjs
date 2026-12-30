// Changes only: recheck a changed Metamath library by rechecking only the theorems whose
// own statement or proof changed, plus the theorems whose dependencies changed.
//
// For every theorem T the dependency key is BLAKE3 of:
//   the statement of T, the proof of T, the active frame of T (every $f, $e, $d and $v
//   active at T, in order, with scopes), every $c declaration before T, and the statement
//   (not the proof) of every assertion T cites directly.
// Why this is enough (argument, not a Lean proof): in Metamath the check of a proof depends
// only on the statement and proof of T, the active frame, the declared constants, and the
// statement and frame of each cited assertion. The frame of a cited assertion is fixed by the
// declarations before it, which are also before T. So if the key is unchanged, the result of
// checking T is unchanged. If a cited theorem's statement changes, the key of every theorem
// citing it changes, and so on transitively.
//
// Recheck method: build a reduced library with the same declarations in the same order. A
// theorem that can be reused is written as an axiom with the same label and statement
// (`label $a <statement> $.`). A theorem to recheck is written unchanged. The reduced library
// is checked by the checker generated from the LexLean model (stream-checker --emit-theorems).
// Every verdict comes from that checker.
//
// Saved results are local to this machine (SavedResults: MAC with a machine secret, checker
// kappa must match, claim and proof bytes rehashed before reuse).
// Status: TESTED, NOT PROVED.

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { contentKappa } from "./core-bridge.mjs";
import { checkerPath, checkerKappaOf } from "./checker.mjs";
import {
  splitStatements,
  statementBytes,
  proofBytes,
  citedLabels,
  SavedResults,
} from "./mm-library.mjs";

const lat = (s) => Buffer.from(s, "latin1");

/** Analyse a library: statements, per theorem keys. */
export function analyse(bytes) {
  const { stmts } = splitStatements(bytes);
  const scopes = [[]]; // stack of frames; each frame: list of strings
  const decls = []; // $c and $v statements so far
  const stmtOf = new Map(); // label -> statement kappa (assertions, hypotheses)
  const theorems = [];
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    const text = s.tokens.join(" ");
    if (s.kind === "${") scopes.push([]);
    else if (s.kind === "$}") scopes.pop();
    else if (s.kind === "$c" || s.kind === "$v") {
      decls.push(text);
      if (s.kind === "$v") scopes[scopes.length - 1].push(text);
    } else if (s.kind === "$d" || s.kind === "$f" || s.kind === "$e") {
      scopes[scopes.length - 1].push(text);
      if (s.label) stmtOf.set(s.label, contentKappa(statementBytes(s)));
    } else if (s.kind === "$a") {
      if (s.label) stmtOf.set(s.label, contentKappa(statementBytes(s)));
    } else if (s.kind === "$p") {
      const sb = statementBytes(s);
      const pb = proofBytes(s);
      const frame = scopes.map((f) => f.join(" ; ")).join(" { ");
      const cited = [...new Set(citedLabels(s))].sort();
      const citedPart = cited.map((c) => c + "=" + (stmtOf.get(c) ?? "?")).join(",");
      const depsText = "FRAME " + frame + "\nDECL " + decls.join(" ; ") + "\nCITED " + citedPart;
      theorems.push({
        label: s.label,
        stmtIndex: i,
        stmtKappa: contentKappa(sb),
        proofKappa: contentKappa(pb),
        depsKappa: contentKappa(lat(depsText)),
        stmtBytes: sb,
        proofBytes: pb,
        cited,
      });
      if (s.label) stmtOf.set(s.label, contentKappa(sb));
    }
  }
  return { stmts, theorems };
}

function reducedLibrary(stmts, recheck) {
  const out = [];
  for (const s of stmts) {
    if (s.kind === "$p" && !recheck.has(s.label)) {
      const e = s.tokens.indexOf("$=");
      const head = e >= 0 ? s.tokens.slice(0, e) : s.tokens;
      out.push(head[0] + " $a " + head.slice(2).join(" ") + " $.");
    } else {
      out.push(s.tokens.join(" "));
    }
  }
  return lat(out.join("\n") + "\n");
}

export class IncrementalChecker {
  constructor({ binary = checkerPath(), stateDir = null } = {}) {
    this.binary = binary;
    this.checkerKappa = checkerKappaOf(binary);
    if (stateDir) process.env.UOR_STREAM_STATE_DIR = stateDir;
    this.saved = new SavedResults(this.checkerKappa);
    this.previous = null; // Map label -> theorem record of the last accepted version
  }

  runChecker(file) {
    const t = Date.now();
    const r = spawnSync(this.binary, ["--emit-theorems", file], { encoding: "latin1", maxBuffer: 1 << 28 });
    const lines = r.stdout.split("\n").filter(Boolean);
    const last = lines[lines.length - 1] ?? "";
    const verdicts = new Map();
    for (const l of lines) {
      const f = l.split("\t");
      if (f[0] === "THM") verdicts.set(f[2], f[3]);
    }
    return { exit: r.status, last, verdicts, ms: Date.now() - t };
  }

  /** Check a new version. full=true forces every theorem to be checked. */
  update(bytes, { workDir, full = false } = {}) {
    const t0 = Date.now();
    const { stmts, theorems } = analyse(bytes);
    const recheck = new Set();
    let reused = 0;
    for (const th of theorems) {
      if (full) {
        recheck.add(th.label);
        continue;
      }
      const v = this.saved.get(th.stmtKappa, th.proofKappa, th.depsKappa, th.stmtBytes, th.proofBytes);
      if (v === "PROVEN") reused++;
      else recheck.add(th.label);
    }
    const reduced = reducedLibrary(stmts, recheck);
    fs.mkdirSync(workDir, { recursive: true });
    const file = path.join(workDir, "reduced.mm");
    fs.writeFileSync(file, reduced);
    const res = this.runChecker(file);
    const accepted = res.exit === 0 && res.last.startsWith("DONE");
    // Save results only from a library the checker accepted, and only for theorems it rechecked.
    if (accepted) {
      for (const th of theorems) {
        if (recheck.has(th.label) && res.verdicts.get(th.label) === "CHECKED_SO_FAR") {
          this.saved.put(th.stmtKappa, th.proofKappa, th.depsKappa, "PROVEN");
        }
      }
    }
    return {
      accepted,
      checkerLastLine: res.last,
      checkerExit: res.exit,
      theorems: theorems.length,
      rechecked: recheck.size,
      reused,
      recheckedLabels: [...recheck],
      bytesSentToChecker: reduced.length,
      checkerMs: res.ms,
      totalMs: Date.now() - t0,
      savedStats: { ...this.saved.stats },
    };
  }
}
