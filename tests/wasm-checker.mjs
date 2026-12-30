#!/usr/bin/env node
// Tests for the WebAssembly checker written in LexLean: Step 1, Step 2.1 (byte arrays) and Step 2.2 (bounded loops).
// The Lean proofs are about our Lean model of WebAssembly. The match with real engines is TESTED:
// the Node.js generators run each program in the Node.js WebAssembly engine, and the native Lean runners
// compare the proved checker with those results. Without the built runners, the native comparison prints NOT RUN.
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const W = path.join(ROOT, "rules", "wasm-checker");
const BIN = path.join(W, "lean", ".lake", "build", "bin");
const exe = process.platform === "win32" ? ".exe" : "";
let pass = 0, fail = 0, notrun = 0;
const ok = (name, cond, detail = "") => { if (cond) { pass++; console.log("PASS    " + name + (detail ? ": " + detail : "")); } else { fail++; console.log("FAIL    " + name + (detail ? ": " + detail : "")); } };

const dir = fs.mkdtempSync(path.join(os.tmpdir(), "uor-wasm-oracle-"));
try {
  const env = { ...process.env, WASM_ORACLE_DIR: dir };
  for (const g of ["wasm_pipeline.mjs", "wasm_v21_test.mjs", "wasm_v22_test.mjs"]) {
    const r = spawnSync(process.execPath, [path.join(W, "js", g)], { encoding: "utf8", env, timeout: 300000 });
    ok("Node.js generator " + g, r.status === 0, "exit " + r.status);
  }
  const expect = {
    "wasm-v1-runner": ["V1GEN_RANDOM_10K: total=10000 leanCheckOk=10000", "disagreements=0", "V1GEN_PROVED_CHECKER_ALL_PASS"],
    "wasm-v21-runner": ["V21_RANDOM_10K: total=10000 accepted=10000 falseRejects=0", "falseAccepts=0 falseRejects=0", "V21GEN_PROVED_CHECKER_ALL_PASS"],
    "wasm-v22-runner": ["V22_RANDOM_10K: total=10000 accepted=10000 falseRejects=0", "falseAccepts=0 falseRejects=0", "V22GEN_PROVED_CHECKER_ALL_PASS"],
    "wasm-equiv-runner": ["v22AcceptV21Reject=0 v22RejectV21Accept=0"],
  };
  for (const [name, needles] of Object.entries(expect)) {
    const b = path.join(BIN, name + exe);
    if (!fs.existsSync(b)) {
      notrun++;
      console.log("NOT RUN " + name + ": not built. Build it with Lean 4 (v4.32.2): node scripts/build-wasm-checker.mjs");
      continue;
    }
    const r = spawnSync(b, [], { encoding: "utf8", env, timeout: 300000 });
    const out = r.stdout || "";
    const good = r.status === 0 && needles.every((n) => out.includes(n)) && !/MISMATCH|errors=[1-9]|Errors=[1-9]/.test(out);
    ok(name + " agrees with Node.js WebAssembly", good, out.trim().split("\n").join(" | ").slice(0, 400));
  }
} finally {
  fs.rmSync(dir, { recursive: true, force: true });
}
console.log("WASM CHECKER: " + pass + " passed, " + fail + " failed, " + notrun + " NOT RUN");
process.exit(fail ? 1 : 0);
