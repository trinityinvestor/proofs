#!/usr/bin/env node
// Builds the optional multi core Metamath checker mm-par with Lean 4 (v4.32.2).
// lakefile.toml is not changed, because the Metamath proof record names its kappa.
// So mm-par is compiled directly: lake build mm-runner builds the shared modules,
// then lean compiles MainPar.lean and leanc links it.
//   node scripts/build-metamath-parallel.mjs
import path from "node:path";
import fs from "node:fs";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { contentKappa } from "../core/lib/object.mjs";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const HOST = path.join(ROOT, "rules", "metamath", "lean-host");
const win = process.platform === "win32";
function run(cmd, args) {
  const r = spawnSync(cmd, args, { cwd: HOST, stdio: "inherit" });
  if (r.error) {
    console.error("Could not run " + cmd + ". Install Lean 4.32.2 and put lake and leanc on PATH. The Node.js checker still works without Lean.");
    process.exit(1);
  }
  if (r.status !== 0) process.exit(r.status ?? 1);
}
run("lake", ["build", "mm-runner"]);
fs.mkdirSync(path.join(HOST, ".lake", "build", "ir"), { recursive: true });
fs.mkdirSync(path.join(HOST, ".lake", "build", "bin"), { recursive: true });
run("lake", ["env", "lean", "-M", "5000", "-c", ".lake/build/ir/MainPar.c", "MainPar.lean"]);
const out = ".lake/build/bin/" + (win ? "mm-par.exe" : "mm-par");
run("leanc", ["-O2", "-o", out, ".lake/build/ir/MainPar.c", ".lake/build/ir/UniversalKernel/MmKernel.c", ".lake/build/ir/LexLeanRuntime/Portable.c"]);
const bin = path.join(HOST, out);
console.log("MULTI CORE RUNNER " + path.relative(ROOT, bin).split(path.sep).join("/") + " " + contentKappa(new Uint8Array(fs.readFileSync(bin))));
