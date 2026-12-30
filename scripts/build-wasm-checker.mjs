#!/usr/bin/env node
// Builds the optional native runners of the WebAssembly checker written in LexLean, with Lean 4 (v4.32.2),
// and rechecks the three soundness proofs with leanchecker.
//   node scripts/build-wasm-checker.mjs
import path from "node:path";
import fs from "node:fs";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const LEAN = path.join(ROOT, "rules", "wasm-checker", "lean");
const B = path.join(LEAN, ".lake", "build");
const exe = process.platform === "win32" ? ".exe" : "";
function run(cmd, args, env = process.env) {
  const r = spawnSync(cmd, args, { cwd: LEAN, stdio: "inherit", env });
  if (r.error) {
    console.error("Could not run " + cmd + ". Install Lean 4.32.2 and put lean, leanchecker and leanc on PATH.");
    process.exit(1);
  }
  if (r.status !== 0) process.exit(r.status ?? 1);
}
const mods = ["LexLeanRuntime/Portable", "OneCheckerWasm/WasmChecker", "OneCheckerWasm/WasmCheckerV21", "OneCheckerWasm/WasmCheckerV22", "OneCheckerWasm/WasmCheckerV23"];
for (const m of mods) {
  fs.mkdirSync(path.dirname(path.join(B, "lib", m)), { recursive: true });
  fs.mkdirSync(path.dirname(path.join(B, "ir", m)), { recursive: true });
}
const env = { ...process.env, LEAN_PATH: path.join(B, "lib") + (process.env.LEAN_PATH ? path.delimiter + process.env.LEAN_PATH : "") };
for (const m of mods) run("lean", ["-M", "5000", "-R", ".", "-o", B + "/lib/" + m + ".olean", "-c", B + "/ir/" + m + ".c", m + ".lean"], env);
for (const m of ["WasmSoundnessV1Gen", "WasmSoundnessV21Gen", "WasmSoundnessV22Gen",
  "V23ProgDefs", "V23CertSound", "V23ProgSound", "V23EvalCallEquiv", "V23PageDefs", "V23PageCertSound", "V23PageProgSound", "V23CodecMulti", "WasmSoundnessV23Gen"]) {
  run("lean", ["-M", "5000", "-R", ".", "-o", B + "/lib/" + m + ".olean", m + ".lean"], env);
  run("leanchecker", [m], env);
  console.log("PROOF RECHECKED " + m);
}
fs.mkdirSync(path.join(B, "bin"), { recursive: true });
const runners = [
  ["wasm-v1-runner", "WasmCheckerV1GenRunner", ["OneCheckerWasm/WasmChecker"]],
  ["wasm-v21-runner", "WasmCheckerV21GenRunner", ["OneCheckerWasm/WasmCheckerV21"]],
  ["wasm-v22-runner", "WasmCheckerV22GenRunner", ["OneCheckerWasm/WasmCheckerV22"]],
  ["wasm-equiv-runner", "WasmV22vsV21EquivRunner", ["OneCheckerWasm/WasmCheckerV21", "OneCheckerWasm/WasmCheckerV22"]],
  ["wasm-v23-runner", "WasmCheckerV23GenRunner", ["OneCheckerWasm/WasmCheckerV23"]],
];
for (const [out, src, deps] of runners) {
  run("lean", ["-M", "5000", "-R", ".", "-c", B + "/ir/" + src + ".c", src + ".lean"], env);
  run("leanc", ["-O2", "-o", B + "/bin/" + out + exe, B + "/ir/" + src + ".c", ...deps.map((d) => B + "/ir/" + d + ".c"), B + "/ir/LexLeanRuntime/Portable.c"]);
  console.log("BUILT rules/wasm-checker/lean/.lake/build/bin/" + out + exe);
}
