#!/usr/bin/env node
// Builds the optional native Metamath runner and checks its soundness proofs with Lean 4.
//   npm run build:metamath
import path from "node:path";
import fs from "node:fs";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { contentKappa } from "../core/lib/object.mjs";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const HOST = path.join(ROOT, "rules", "metamath", "lean-host");
for (const args of [["build", "MmSoundness", "mm-runner"], ["env", "leanchecker", "MmSoundness"]]) {
  const r = spawnSync("lake", args, { cwd: HOST, stdio: "inherit" });
  if (r.error) {
    console.error("Could not run lake. Install Lean 4.32.2 and put lake on PATH. The Node.js checker still works without Lean.");
    process.exit(1);
  }
  if (r.status !== 0) process.exit(r.status ?? 1);
}
const bin = path.join(HOST, ".lake", "build", "bin", process.platform === "win32" ? "mm-runner.exe" : "mm-runner");
console.log("NATIVE RUNNER " + path.relative(ROOT, bin).split(path.sep).join("/") + " " + contentKappa(new Uint8Array(fs.readFileSync(bin))));
