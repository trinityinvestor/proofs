#!/usr/bin/env node
// Builds the self hosted LexLean front end slice and its runners with Lean 4 (v4.32.2).
//   node frontend-slice/build.mjs [--runtime-library <folder>] [--lexlean <path>]
// The runners are compiled from the Lean text that lexlean verify proved, shipped in
// frontend-slice/generated-lean/verified-0.4.0. The LexLean compiler is not needed for this.
// Steps:
//   1. The LexLean runtime Lean (LexLeanRuntime.Portable and LexLeanRuntime.Collections) comes from
//      frontend-slice/runtime, or from --runtime-library or LEXLEAN_RUNTIME_LIBRARY, a folder with the
//      runtime 1.2 library sources, built with the LexLean compiler.
//   2. Lean compiles the runtime and the six verified modules, and leanc links four runners:
//      emit_one, forge, reg_driver and corpus_runner.
//   3. emit_one lowers the six source modules again. Lean compiles that output and links emit_one again.
//   4. That runner lowers the six source modules once more. The fixed point holds when the output of
//      step 4 equals the output of step 3 on all six modules.
//      The output of the runners follows the LexLean 0.4.4 text, so it differs from the verified
//      LexLean 0.4.0 text. That comparison is reported, not required.
//   5. With the LexLean compiler, lexlean build of app/ is also run and compared with the verified Lean.
// Output goes to frontend-slice/.lake/build. Without Lean 4.32.2, prints NOT RUN and exits 0.
import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const APP = path.join(HERE, "app");
const STD = path.join(HERE, "stdlib");
const TOOLS = path.join(HERE, "tools");
const VERIFIED = path.join(HERE, "generated-lean", "verified-0.4.0");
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
const rel = (p) => path.relative(HERE, p).split(path.sep).join("/");

const lean = process.env.LEAN || which("lean");
const leanc = lean ? path.join(path.dirname(fs.realpathSync(lean)), "leanc" + exe) : null;
if (!lean || !fs.existsSync(leanc)) notRun("Lean 4 (v4.32.2) with leanc not found on PATH");
const leanVersion = run(lean, ["--version"]).out;
if (!/version 4\.32\.2/.test(leanVersion)) notRun("Lean is not version 4.32.2: " + leanVersion.trim());

const t0 = Date.now();
fs.rmSync(OUT, { recursive: true, force: true });
fs.mkdirSync(OUT, { recursive: true });
const log = (m) => console.log(m);

// 1. runtime
const RT = path.join(OUT, "runtime");
fs.mkdirSync(path.join(RT, "LexLeanRuntime"), { recursive: true });
const rtLib = flag("--runtime-library") || process.env.LEXLEAN_RUNTIME_LIBRARY;
function isCompiler(bin) { const h = run(bin, ["--help"]); return h.code === 0 && /^\s+build\b/m.test(h.out); }
let lexlean = process.env.LEXLEAN || flag("--lexlean") || null;
if (lexlean && !isCompiler(lexlean)) { console.log("Note: the lexlean given in LEXLEAN or --lexlean is not the LexLean compiler; it is not used"); lexlean = null; }
if (!lexlean) lexlean = whichAll("lexlean").find(isCompiler) || null;
if (rtLib) {
  if (!lexlean) notRun("--runtime-library needs the LexLean compiler; without it, leave the option out and the shipped runtime is used");
  const tmp = path.join(OUT, "runtime-library");
  fs.cpSync(path.resolve(rtLib), tmp, { recursive: true });
  run(lexlean, ["lock"], { cwd: tmp });
  const b = run(lexlean, ["build"], { cwd: tmp });
  const bm = /built \d+ modules at (\S+)/.exec(b.out);
  if (b.code !== 0 || !bm) { console.error("runtime library build failed:\n" + b.out.slice(-2000)); process.exit(1); }
  for (const f of ["Portable.lean", "Collections.lean"]) fs.copyFileSync(path.join(tmp, bm[1], "modules", "LexLeanRuntime", f), path.join(RT, "LexLeanRuntime", f));
  log("runtime: built from the runtime library given");
} else {
  for (const f of ["Portable.lean", "Collections.lean"]) fs.copyFileSync(path.join(HERE, "runtime", "LexLeanRuntime", f), path.join(RT, "LexLeanRuntime", f));
  log("runtime: copied from frontend-slice/runtime");
}

let oleanPath = OUT;
const leanEnv = () => ({ ...process.env, LEAN_PATH: [oleanPath, RT].join(path.delimiter) });
function leanC(root, src, olean, c) {
  const a = ["-M", "5000", "-R", root];
  if (olean) a.push("-o", olean);
  a.push("-c", c, src);
  const x = run(lean, a, { env: leanEnv() });
  if (x.code !== 0) { console.error("lean failed on " + rel(src) + ":\n" + x.out.slice(-3000)); process.exit(1); }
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
const RUNNERS = [["emit_one", "emit_one.lean"], ["forge", "forge.lean"], ["reg_driver", "runner-glue/reg_driver.lean"], ["corpus_runner", "runner-glue/corpus_runner_mods.lean"]];
function compileGen(srcRoot, genDir, oleanRoot, runners) {
  fs.mkdirSync(genDir, { recursive: true });
  oleanPath = oleanRoot;
  const cs = [];
  for (const [pfx, mod] of MODS) {
    const odir = path.join(oleanRoot, pfx);
    fs.mkdirSync(odir, { recursive: true });
    const c = path.join(genDir, pfx + "_" + mod + ".c");
    leanC(srcRoot, path.join(srcRoot, pfx, mod + ".lean"), path.join(odir, mod + ".olean"), c);
    cs.push(c);
  }
  const outs = {};
  for (const [name, src] of runners) {
    const c = path.join(genDir, name + ".c");
    leanC(TOOLS, path.join(TOOLS, src), null, c);
    const o = path.join(genDir, name + exe);
    const l = run(leanc, ["-O2", "-o", o, ...rtC, ...cs, c]);
    if (l.code !== 0) { console.error("leanc failed:\n" + l.out.slice(-3000)); process.exit(1); }
    outs[name] = o;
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

// 2. runners from the verified Lean
const VER = path.join(OUT, "verified");
const built = compileGen(VERIFIED, VER, VER, RUNNERS);
for (const [name] of RUNNERS) fs.copyFileSync(built[name], path.join(OUT, name + exe));
log("runners built from the verified Lean: " + RUNNERS.map(([n]) => n).join(", "));

// 3 and 4. fixed point of the self generated text
const self1 = path.join(OUT, "self1");
lowerAll(built.emit_one, self1);
const sameV1 = compare(self1, VERIFIED, "self generated output against the verified LexLean 0.4.0 Lean");
const selfDir = path.join(OUT, "self");
const selfBuilt = compileGen(self1, selfDir, selfDir, [["emit_one", "emit_one.lean"]]);
const self2 = path.join(selfDir, "out");
lowerAll(selfBuilt.emit_one, self2);
const ok2 = compare(self2, self1, "second self generated output against the first");

// 5. optional: the lexlean build
let lexNote = "not run (the LexLean compiler was not found)";
if (lexlean) {
  let r = run(lexlean, ["build"], { cwd: APP });
  let m = /built \d+ modules at (\S+)/.exec(r.out);
  if (r.code !== 0 || !m) {
    run(lexlean, ["lock"], { cwd: APP });
    r = run(lexlean, ["build"], { cwd: APP });
    m = /built \d+ modules at (\S+)/.exec(r.out);
  }
  if (r.code === 0 && m) {
    const same = compare(path.join(APP, m[1], "modules"), VERIFIED, "lexlean build output against the verified LexLean 0.4.0 Lean");
    lexNote = same ? "identical" : "different";
  } else lexNote = "failed";
}
log((ok2 ? "FIXED POINT HOLDS" : "FIXED POINT FAILED") + ": the second self generated output equals the first on " + (ok2 ? "all six modules" : "fewer than six modules") + "; self generated output equals the verified Lean: " + (sameV1 ? "yes" : "no") + "; lexlean build: " + lexNote + "; " + ((Date.now() - t0) / 1000).toFixed(1) + " s");

// Build record. This record is ours. It is not the LexLean attestation, and the attestation
// holds no hash of any binary. The record names by kappa the attestation, the six verified Lean
// files, the runtime and glue sources, this build script, and each runner binary built here.
{
  const { blake3Hex } = await import("../core/lib/blake3.mjs");
  const k = (f) => "blake3:" + blake3Hex(new Uint8Array(fs.readFileSync(f)));
  const inputs = [
    "evidence/attestation.json",
    ...MODS.map(([pfx, mod]) => "generated-lean/verified-0.4.0/" + pfx + "/" + mod + ".lean"),

    "tools/emit_one.lean", "tools/forge.lean", "tools/runner-glue/reg_driver.lean", "tools/runner-glue/corpus_runner_mods.lean",
    "build.mjs",
  ];
  const rec = {
    spec: "proofs/frontend-slice-build-record/1",
    note: "Written by frontend-slice/build.mjs. This record is ours, not the LexLean attestation. It shows which inputs and which binaries belong together. It does not prove that the translation is right.",
    address_rule: "kappa(x) = blake3: + hex(BLAKE3(exact bytes of x))",
    lean: leanVersion.trim(),
    inputs: Object.fromEntries(inputs.map((f) => [f, k(path.join(HERE, f))])),
    runtime_used: Object.fromEntries(["Portable.lean", "Collections.lean"].map((f) => [".lake/build/runtime/LexLeanRuntime/" + f, k(path.join(RT, "LexLeanRuntime", f))])),
    binaries: Object.fromEntries(RUNNERS.map(([name]) => [name, k(path.join(OUT, name + exe))])),
  };
  fs.writeFileSync(path.join(OUT, "build-record.json"), JSON.stringify(rec, null, 2) + "\n");
  log("build record: " + rel(path.join(OUT, "build-record.json")));
}
process.exit(ok2 ? 0 : 1);
