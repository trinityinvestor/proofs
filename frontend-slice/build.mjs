#!/usr/bin/env node
// Builds the LexLean front end slice and its runners with the LexLean release/v0.5 compiler and Lean 4 (v4.32.2).
//   node frontend-slice/build.mjs [--runtime-library <folder>]
// Steps:
//   1. lexlean build of app/ gives the Lean of the six modules (generation 0).
//   2. The LexLean runtime Lean (LexLeanRuntime.Portable and LexLeanRuntime.Collections) comes from
//      --runtime-library, or LEXLEAN_RUNTIME_LIBRARY, a folder with the runtime 1.2 library sources,
//      built with lexlean. Without it, the copy in frontend-slice/runtime is used.
//   3. Lean compiles the runtime and generation 0, and leanc links emit_one and forge (generation 1).
//   4. Generation 1 lowers the six modules again. Lean compiles that output and links generation 2.
//   5. Generation 2 lowers the six modules again. The fixed point holds when generation 2 equals generation 1.
//      Generation 0 is the output of the lexlean build. With LexLean 0.4.4 it equals generation 1; with the
//      release/v0.5 compiler it differs in type ascriptions, so that comparison is reported, not required.
// Output goes to frontend-slice/.lake/build. Without lexlean or Lean, prints NOT RUN and exits 0.
import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const APP = path.join(HERE, "app");
const STD = path.join(HERE, "stdlib");
const TOOLS = path.join(HERE, "tools");
const OUT = path.join(HERE, ".lake", "build");
const exe = process.platform === "win32" ? ".exe" : "";
const win = process.platform === "win32";

function whichAll(name) {
  const found = [];
  const exts = win ? ["", ".exe", ".cmd"] : [""];
  for (const d of (process.env.PATH || "").split(path.delimiter)) {
    if (!d) continue;
    for (const e of exts) { const p = path.join(d, name + e); try { fs.accessSync(p, fs.constants.X_OK); found.push(p); } catch {} }
  }
  return found;
}
function which(name) { return whichAll(name)[0] || null; }
function run(cmd, args, opts = {}) {
  const r = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 256 * 1024 * 1024, ...opts });
  return { code: r.error ? -1 : r.status, out: (r.stdout || "") + (r.stderr || "") };
}
const flag = (n) => { const i = process.argv.indexOf(n); return i > 0 ? process.argv[i + 1] : null; };
const notRun = (why) => { console.log("NOT RUN front end slice build: " + why); process.exit(0); };

const lean = process.env.LEAN || which("lean");
const leanc = lean ? path.join(path.dirname(fs.realpathSync(lean)), "leanc" + exe) : null;
if (!lean || !fs.existsSync(leanc)) notRun("Lean 4 (v4.32.2) with leanc not found on PATH");
const leanVersion = run(lean, ["--version"]).out;
if (!/version 4\.32\.2/.test(leanVersion)) notRun("Lean is not version 4.32.2: " + leanVersion.trim());

// The LexLean compiler lists a "build" command. Another program called lexlean may be on PATH.
function isCompiler(bin) { const h = run(bin, ["--help"]); return h.code === 0 && /^\s+build\b/m.test(h.out); }
let lexlean = process.env.LEXLEAN || flag("--lexlean") || null;
if (lexlean && !isCompiler(lexlean)) notRun("the lexlean given in LEXLEAN or --lexlean is not the LexLean compiler");
if (!lexlean) lexlean = whichAll("lexlean").find(isCompiler) || null;
if (!lexlean) notRun("the LexLean compiler was not found on PATH; set LEXLEAN to it");

const t0 = Date.now();
fs.rmSync(OUT, { recursive: true, force: true });
fs.mkdirSync(OUT, { recursive: true });
const log = (m) => console.log(m);

// 1. generation 0
let r = run(lexlean, ["build"], { cwd: APP });
let m = /built \d+ modules at (\S+)/.exec(r.out);
if (r.code !== 0 || !m) {
  const l = run(lexlean, ["lock"], { cwd: APP });
  r = run(lexlean, ["build"], { cwd: APP });
  m = /built \d+ modules at (\S+)/.exec(r.out);
  if (r.code !== 0 || !m) { console.error("lexlean build failed:\n" + r.out.slice(-2000)); process.exit(1); }
  log("lexlean lock was refreshed for this compiler (lock exit " + l.code + ")");
}
const gen0 = path.join(APP, m[1], "modules");
log("generation 0: " + path.relative(HERE, gen0).split(path.sep).join("/"));

// 2. runtime
const RT = path.join(OUT, "runtime");
fs.mkdirSync(path.join(RT, "LexLeanRuntime"), { recursive: true });
const rtLib = flag("--runtime-library") || process.env.LEXLEAN_RUNTIME_LIBRARY;
if (rtLib) {
  const tmp = path.join(OUT, "runtime-library");
  fs.cpSync(path.resolve(rtLib), tmp, { recursive: true });
  run(lexlean, ["lock"], { cwd: tmp });
  const b = run(lexlean, ["build"], { cwd: tmp });
  const bm = /built \d+ modules at (\S+)/.exec(b.out);
  if (b.code !== 0 || !bm) { console.error("runtime library build failed:\n" + b.out.slice(-2000)); process.exit(1); }
  for (const f of ["Portable.lean", "Collections.lean"]) fs.copyFileSync(path.join(tmp, bm[1], "modules", "LexLeanRuntime", f), path.join(RT, "LexLeanRuntime", f));
  log("runtime: built from " + rtLib);
} else {
  for (const f of ["Portable.lean", "Collections.lean"]) fs.copyFileSync(path.join(HERE, "runtime", "LexLeanRuntime", f), path.join(RT, "LexLeanRuntime", f));
  log("runtime: copied from frontend-slice/runtime");
}

const env = { ...process.env, LEAN_PATH: OUT + path.delimiter + RT };
function leanC(root, src, olean, c) {
  const a = ["-M", "5000", "-R", root];
  if (olean) a.push("-o", olean);
  a.push("-c", c, src);
  const x = run(lean, a, { env });
  if (x.code !== 0) { console.error("lean failed on " + src + ":\n" + x.out.slice(-3000)); process.exit(1); }
}
const rtC = [];
for (const mname of ["Portable", "Collections"]) {
  const c = path.join(RT, "RT_" + mname + ".c");
  leanC(RT, path.join(RT, "LexLeanRuntime", mname + ".lean"), path.join(RT, "LexLeanRuntime", mname + ".olean"), c);
  rtC.push(c);
}
log("runtime compiled");

const MODS = [
  ["LexLeanStd", "Text", STD], ["LexLeanStd", "Buffer", STD], ["LexLeanStd", "Numeral", STD],
  ["LexLeanSlice", "PrimitiveScan", APP], ["LexLeanSlice", "StructuralGrammar", APP], ["LexLeanSlice", "SurfaceLower", APP],
];
function compileGen(srcRoot, genDir, runnerSrcs, runnerOut) {
  fs.mkdirSync(genDir, { recursive: true });
  const cs = [];
  for (const [pfx, mod] of MODS) {
    fs.mkdirSync(path.join(OUT, pfx), { recursive: true });
    const c = path.join(genDir, pfx + "_" + mod + ".c");
    leanC(srcRoot, path.join(srcRoot, pfx, mod + ".lean"), path.join(OUT, pfx, mod + ".olean"), c);
    cs.push(c);
  }
  const outs = [];
  for (const [name, src] of runnerSrcs) {
    const c = path.join(genDir, name + ".c");
    leanC(TOOLS, path.join(TOOLS, src), null, c);
    const o = path.join(genDir, name + exe);
    const l = run(leanc, ["-O2", "-o", o, ...rtC, ...cs, c]);
    if (l.code !== 0) { console.error("leanc failed:\n" + l.out.slice(-3000)); process.exit(1); }
    outs.push(o);
  }
  return outs;
}
function lowerAll(runner, outRoot) {
  for (const [pfx, mod, base] of MODS) {
    fs.mkdirSync(path.join(outRoot, pfx), { recursive: true });
    const x = run(runner, ["src/" + mod + ".lex.tex", path.join(base, "src", mod + ".lex.tex"), mod, pfx, path.join(outRoot, pfx, mod + ".lean")]);
    if (x.code !== 0) { console.error("lowering failed for " + mod + ": " + x.out); process.exit(1); }
  }
}
function compare(a, b, label) {
  let same = 0;
  for (const [pfx, mod] of MODS) {
    if (fs.readFileSync(path.join(a, pfx, mod + ".lean")).equals(fs.readFileSync(path.join(b, pfx, mod + ".lean")))) same++;
    else console.log("DIFFERENT " + label + " " + pfx + "." + mod);
  }
  log(label + ": " + same + " of " + MODS.length + " modules identical");
  return same === MODS.length;
}

const gen1Dir = path.join(OUT, "gen1");
const [emit1] = compileGen(gen0, gen1Dir, [["emit_one_gen1", "emit_one.lean"]], null);
log("generation 1 runner built");
const gen1Out = path.join(gen1Dir, "out");
lowerAll(emit1, gen1Out);
const ok1 = compare(gen0, gen1Out, "generation 1 against generation 0 (the lexlean build)");
if (!ok1) log("Note: the lexlean build output can differ from the slice output in type ascriptions, depending on the compiler release. The fixed point is checked between generation 1 and generation 2.");

const gen2Dir = path.join(OUT, "gen2");
const [emit2, forge2] = compileGen(gen1Out, gen2Dir, [["emit_one_gen2", "emit_one.lean"], ["forge_gen2", "forge.lean"]], null);
log("generation 2 runners built");
const gen2Out = path.join(gen2Dir, "out");
lowerAll(emit2, gen2Out);
const ok2 = compare(gen1Out, gen2Out, "generation 2 against generation 1");
fs.copyFileSync(emit2, path.join(OUT, "emit_one" + exe));
fs.copyFileSync(forge2, path.join(OUT, "forge" + exe));
log((ok2 ? "FIXED POINT HOLDS" : "FIXED POINT FAILED") + ": generation 2 equals generation 1 on " + (ok2 ? "all six modules" : "fewer than six modules") + "; generation 1 equals the lexlean build: " + (ok1 ? "yes" : "no") + "; " + ((Date.now() - t0) / 1000).toFixed(1) + " s");
process.exit(ok2 ? 0 : 1);
