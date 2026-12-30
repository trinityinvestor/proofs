#!/usr/bin/env node
// Tests for the WebAssembly checker written in LexLean: Step 1, Step 2.1 (byte arrays), Step 2.2 (bounded loops)
// and Step 2.3 (helper function calls, V23).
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

  // Step 2.3 (V23): helper function calls. The shipped files are fixed subsets of the full suites,
  // plus the compact large memory set, whose memory bytes are rebuilt from a seed by expand_large.mjs.
  const T23 = path.join(W, "tests-v23");
  const b23 = path.join(BIN, "wasm-v23-runner" + exe);
  if (!fs.existsSync(b23)) {
    notrun++;
    console.log("NOT RUN wasm-v23-runner: not built. Build it with Lean 4 (v4.32.2): node scripts/build-wasm-checker.mjs");
  } else {
    const suites = [
      ["v23_random_subset150.txt", 150], ["v23_edge_valid50.txt", 50], ["v23_edge_reject50.txt", 50],
      ["v23_security_valid75.txt", 75], ["v23_security_reject75.txt", 75],
      ["v23_mixed_subset150.txt", 150], ["v23_mixed_altered_subset150.txt", 150],
      ["v23_v22equiv_random_subset150.txt", 150], ["v23_v22equiv_oob_subset100.txt", 100],
      ["v23_v22equiv_security_valid75.txt", 75], ["v23_v22equiv_security_altered75.txt", 75],
    ];
    const num = (out, key) => { const m = out.match(new RegExp(key + "=([0-9]+)")); return m ? Number(m[1]) : NaN; };
    const runOne = (file, total, compareAnswers) => {
      const r = spawnSync(b23, [file], { encoding: "utf8", timeout: 900000 });
      const out = (r.stdout || "").trim();
      const good = r.status === 0 && num(out, "total") === total && num(out, "falseRejects") === 0 &&
        num(out, "falseAccepts") === 0 && num(out, "parseErrors") === 0 && (!compareAnswers || num(out, "evalMismatch") === 0);
      ok("wasm-v23-runner " + path.basename(file), good, "exit " + r.status + " " + out);
    };
    for (const [f, n] of suites) runOne(path.join(T23, f), n, !f.startsWith("v23_v22equiv_security"));
    const big = path.join(dir, "v23_largemem_expanded.txt");
    const ex = spawnSync(process.execPath, [path.join(T23, "expand_large.mjs"), path.join(T23, "v23_largemem_compact.txt"), big], { encoding: "utf8", timeout: 120000 });
    ok("expand_large.mjs rebuilds the large memory set from seeds", ex.status === 0, "exit " + ex.status);
    if (ex.status === 0) {
      runOne(big, 204, true);
      const nd = spawnSync(process.execPath, [path.join(T23, "node_indep.mjs"), big], { encoding: "utf8", timeout: 300000 });
      let nj = null;
      try { nj = JSON.parse((nd.stdout || "").trim().split("\n").pop()); } catch {}
      ok("Node.js WebAssembly agrees with the large memory expected answers", nd.status === 0 && nj && nj.total === 204 && nj.ok === 204 && nj.bad === 0 && nj.invalid === 0, (nd.stdout || "").trim());
    }
    // 65537 bytes is outside the theorem (memory of at most 65536 bytes). Node.js cannot fill one page
    // with 65537 bytes, so there is no Node.js answer. This only records what the runner does.
    const over = path.join(dir, "v23_largemem_65537_expanded.txt");
    const ex2 = spawnSync(process.execPath, [path.join(T23, "expand_large.mjs"), path.join(T23, "v23_largemem_65537_compact.txt"), over], { encoding: "utf8", timeout: 120000 });
    if (ex2.status === 0) {
      const r = spawnSync(b23, [over], { encoding: "utf8", timeout: 900000 });
      console.log("RECORD  65537 byte memory (outside the theorem), exit " + r.status + ": " + (r.stdout || "").trim());
    } else {
      console.log("NOT RUN 65537 byte memory: expand_large.mjs exit " + ex2.status);
    }
  }
} finally {
  fs.rmSync(dir, { recursive: true, force: true });
}
console.log("WASM CHECKER: " + pass + " passed, " + fail + " failed, " + notrun + " NOT RUN");
process.exit(fail ? 1 : 0);
