#!/usr/bin/env node
// Cite Mathlib theorems in the example LexLean project from the shipped objects, using local files only.
// Usage: node cite.mjs [theorem name | proof kappa | --all] [--objects <dir>] [--project <dir>] [--lean <path>] [--keep-ndjson <file>]
// Every object is rehashed on use: kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x)).
import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { execFileSync, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { kappa } from "./lib/kappa.mjs";
import { reassembleV2ToNdjson } from "./lib/reassemble-multi.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));

export function refsOf(obj) {
  const out = [];
  if (obj.statementKappa && obj.kind === "thm") out.push(obj.statementKappa);
  for (const f of ["proofDeps", "deps", "typeDeps"]) if (obj[f]) for (const v of Object.values(obj[f])) out.push(v);
  return out;
}

// Reads the closure of the given roots from a local folder of objects named by hex digest.
// Recomputes the kappa of every object and refuses missing, altered or mismatched pieces.
export function loadClosure(objectsDir, roots) {
  const objs = new Map();
  const stats = { read: 0, bytes: 0, recomputed: 0, perRoot: {} };
  for (const root of roots) {
    const q = [root.proofKappa];
    const seen = new Set(q);
    let n = 0;
    while (q.length) {
      const k = q.shift();
      if (!/^blake3:[0-9a-f]{64}$/.test(k)) throw new Error(`BAD KAPPA ${k} for ${root.name}`);
      const p = path.join(objectsDir, k.slice(7));
      if (!fs.existsSync(p)) throw new Error(`MISSING piece ${k} for ${root.name}`);
      const bytes = fs.readFileSync(p);
      stats.read++; stats.bytes += bytes.length;
      const got = kappa(bytes); stats.recomputed++;
      if (got !== k) throw new Error(`KAPPA MISMATCH: requested ${k}, got ${got}`);
      const obj = JSON.parse(bytes.toString("utf8"));
      objs.set(k, obj); n++;
      for (const d of refsOf(obj)) if (!seen.has(d)) { seen.add(d); q.push(d); }
    }
    const rootObj = objs.get(root.proofKappa);
    if (rootObj.kind !== "thm") throw new Error(`WRONG KIND: ${root.name} root is ${rootObj.kind}, expected thm`);
    if (rootObj.statementKappa !== root.stmtKappa) throw new Error(`STATEMENT MISMATCH for ${root.name}`);
    stats.perRoot[root.name] = n;
  }
  return { objs, stats };
}

export function renameCitedNdjson(ndjson, namesList) {
  const L = ndjson.split("\n");
  const names = new Map();
  let maxId = 0;
  for (const l of L) {
    if (!l.startsWith('{"in"')) continue;
    const o = JSON.parse(l);
    names.set(o.in, o.str ? { pre: o.str.pre, s: o.str.str } : { pre: o.num.pre, s: String(o.num.i) });
    maxId = Math.max(maxId, o.in);
  }
  const full = (i) => { const p = []; while (i > 0) { const n = names.get(i); p.unshift(n.s); i = n.pre; } return p.join("."); };
  const targets = new Set(namesList);
  const a = ++maxId;
  const extra = [JSON.stringify({ in: a, str: { pre: 0, str: "UORExplicit" } })];
  const ren = new Map();
  for (const [id] of names) {
    const f = full(id);
    if (targets.has(f)) {
      const nb = ++maxId;
      extra.push(JSON.stringify({ in: nb, str: { pre: a, str: f } }));
      ren.set(id, nb);
    }
  }
  const out = [];
  let inserted = false;
  for (const l of L) {
    if (!inserted && /^\{"(thm|def|axiom|opaque|inductive|quot)"/.test(l)) { out.push(...extra); inserted = true; }
    if (l.startsWith('{"thm"')) {
      const o = JSON.parse(l);
      if (ren.has(o.thm.name)) {
        o.thm.name = ren.get(o.thm.name);
        o.thm.all = o.thm.all.map(x => ren.get(x) ?? x);
        out.push(JSON.stringify(o));
        continue;
      }
    }
    out.push(l);
  }
  return out.join("\n");
}

export function adaptInductives(ndjson) {
  return ndjson.split("\n").map((l) => {
    if (!l.startsWith('{"inductive"')) return l;
    const o = JSON.parse(l);
    const byName = new Map(o.inductive.ctors.map(c => [c.name, c]));
    for (const t of o.inductive.types) {
      t.ctors = t.ctors.map(id => {
        const c = byName.get(id);
        if (!c) throw new Error("ctor id not found " + id);
        return { name: c.name, type: c.type };
      });
    }
    return JSON.stringify(o);
  }).join("\n");
}

export function reassemble(selected, objs) {
  const re = reassembleV2ToNdjson(selected.map(c => c.proofKappa), objs);
  return renameCitedNdjson(adaptInductives(re.ndjson), selected.map(c => c.name));
}

function which(name) {
  for (const d of (process.env.PATH || "").split(path.delimiter)) {
    if (!d) continue;
    const p = path.join(d, name);
    try { fs.accessSync(p, fs.constants.X_OK); return p; } catch {}
  }
  return null;
}

export function findLean(flag) {
  const lean = flag || process.env.LEAN || which("lean");
  if (!lean) return null;
  const dir = path.dirname(fs.realpathSync(lean));
  const checker = path.join(dir, "leanchecker");
  return { lean, leanchecker: fs.existsSync(checker) ? checker : which("leanchecker") };
}

function parseArgs(argv) {
  const opts = { target: null, objects: path.join(HERE, "objects"), project: path.join(HERE, "example"), lean: null, all: false, keepNdjson: null, citations: path.join(HERE, "citations.json") };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--objects") opts.objects = path.resolve(argv[++i]);
    else if (a === "--project") opts.project = path.resolve(argv[++i]);
    else if (a === "--lean") opts.lean = argv[++i];
    else if (a === "--citations") opts.citations = path.resolve(argv[++i]);
    else if (a === "--keep-ndjson") opts.keepNdjson = path.resolve(argv[++i]);
    else if (a === "--all") opts.all = true;
    else if (!opts.target) opts.target = a;
  }
  return opts;
}

function run(cmd, args, env) {
  const r = spawnSync(cmd, args, { env, encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (r.error) throw new Error(`${path.basename(cmd)} could not start: ${r.error.message}`);
  if (r.status !== 0) throw new Error(`${path.basename(cmd)} ${args.join(" ")} exit ${r.status}\n${(r.stdout || "") + (r.stderr || "")}`.trim());
  return ((r.stdout || "") + (r.stderr || "")).trim();
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (!opts.target && !opts.all) {
    console.error("Usage: node cite.mjs [theorem name | proof kappa | --all] [--objects <dir>] [--project <dir>] [--lean <path>]");
    process.exit(2);
  }
  const catalog = JSON.parse(fs.readFileSync(opts.citations, "utf8"));
  let selected;
  if (opts.all) selected = catalog;
  else {
    const entry = catalog.find(c => c.name === opts.target || c.proofKappa === opts.target || c.stmtKappa === opts.target);
    if (!entry) {
      console.error(`REFUSED: unknown theorem or kappa: ${opts.target}`);
      console.error("Shipped theorems: " + catalog.map(c => `${c.name} (${c.proofKappa})`).join(", "));
      process.exit(1);
    }
    selected = [entry];
  }
  const tStart = performance.now();
  let tmpNdjson = null;
  try {
    const tFetch0 = performance.now();
    const { objs, stats } = loadClosure(opts.objects, selected);
    const tFetch1 = performance.now();
    const renamed = reassemble(selected, objs);
    tmpNdjson = opts.keepNdjson || path.join(os.tmpdir(), `uor-cite-${process.pid}.ndjson`);
    fs.writeFileSync(tmpNdjson, renamed);
    const tRe1 = performance.now();

    const tools = findLean(opts.lean);
    if (!tools) throw new Error("Lean not found: put lean 4.32.2 on PATH, or pass --lean <path to lean>");
    if (!tools.leanchecker) throw new Error("leanchecker not found next to lean or on PATH");
    const version = run(tools.lean, ["--version"], process.env);

    const libDir = path.join(opts.project, ".lake", "build", "lib", "lean");
    fs.mkdirSync(path.join(libDir, "UORSlice"), { recursive: true });
    fs.mkdirSync(path.join(libDir, "Mathlib", "Logic"), { recursive: true });
    for (const f of ["Explicit.olean", "Explicit.olean.private", "Explicit.olean.server", "Explicit.ir"]) fs.rmSync(path.join(libDir, "UORSlice", f), { force: true });
    for (const f of ["Basic.olean", "Basic.olean.private", "Basic.olean.server", "Basic.ir"]) fs.rmSync(path.join(libDir, "Mathlib", "Logic", f), { force: true });

    const tBuild0 = performance.now();
    const sliceOut = run(tools.lean, ["-M", "5000", "--run", path.join(HERE, "lean", "SliceToOleanModule.lean"), tmpNdjson, path.join(libDir, "UORSlice", "Explicit.olean")], process.env);
    const leanStdLib = run(tools.lean, ["--print-libdir"], process.env);
    const leanEnv = { ...process.env, LEAN_PATH: `${libDir}:${leanStdLib}` };
    const basicLines = ["module", "public import UORSlice.Explicit", ""];
    for (const c of selected) basicLines.push(`public theorem ${c.name} ${c.leanSignature} := @_root_.UORExplicit.${c.name} a b`);
    const basicLeanPath = path.join(libDir, "Mathlib", "Logic", "Basic.lean");
    fs.writeFileSync(basicLeanPath, basicLines.join("\n") + "\n");
    run(tools.lean, ["-M", "5000", "-R", libDir, "-o", path.join(libDir, "Mathlib", "Logic", "Basic.olean"), basicLeanPath], leanEnv);
    const tBuild1 = performance.now();
    run(tools.leanchecker, ["UORSlice.Explicit"], leanEnv);
    run(tools.leanchecker, ["Mathlib.Logic.Basic"], leanEnv);
    const tCheck1 = performance.now();

    for (const c of selected) {
      console.log(`Theorem:   ${c.name}`);
      console.log(`Statement: ${c.plainStatement}`);
      console.log(`Lean type: ${c.leanSignature}`);
      console.log(`Proof kappa:     ${c.proofKappa}`);
      console.log(`Statement kappa: ${c.stmtKappa}`);
      console.log(`Closure:   ${stats.perRoot[c.name]} objects`);
    }
    console.log(`Objects:   ${objs.size} unique, ${stats.bytes} bytes read, ${stats.recomputed} kappas recomputed and matched`);
    console.log(`Lean:      ${version}`);
    console.log(`Verdict:   CHECKED (every kappa matched; Lean kernel accepted the slice; leanchecker replayed UORSlice.Explicit and Mathlib.Logic.Basic, exit 0)`);
    console.log(`Timings:   read and rehash=${((tFetch1 - tFetch0) / 1000).toFixed(3)}s | reassemble=${((tRe1 - tFetch1) / 1000).toFixed(3)}s | build=${((tBuild1 - tRe1) / 1000).toFixed(3)}s | leanchecker=${((tCheck1 - tBuild1) / 1000).toFixed(3)}s | total=${((performance.now() - tStart) / 1000).toFixed(3)}s`);
    console.log(`Builder:   ${sliceOut.split("\n").pop()}`);
  } catch (e) {
    console.error("Verdict:   REFUSED (" + (e.message || e) + ")");
    process.exitCode = 1;
  } finally {
    if (tmpNdjson && !opts.keepNdjson) fs.rmSync(tmpNdjson, { force: true });
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
