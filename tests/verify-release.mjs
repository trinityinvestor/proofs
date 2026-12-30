#!/usr/bin/env node
// End-to-end release verification: tests bin/proofs.mjs CLI (PROVEN, REFUTED, UNDECIDED,
// local saved-result reuse, CI=true no-cache mode, inline CNF, Metamath file, bad proof refused).

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");
const CLI = path.join(REPO_ROOT, "bin", "proofs.mjs");

const tmpHome = fs.mkdtempSync(path.join(os.tmpdir(), "uor-proofs-home-"));

function runCli(args, extraEnv = {}) {
  const env = { ...process.env, HOME: tmpHome, XDG_CACHE_HOME: path.join(tmpHome, ".cache"), CI: "", ...extraEnv };
  const r = spawnSync(process.execPath, [CLI, ...args, "--json"], {
    cwd: REPO_ROOT,
    env,
    encoding: "utf8",
  });
  if (r.status !== 0) {
    throw new Error(`CLI failed (exit ${r.status}): ${r.stdout} ${r.stderr}`);
  }
  return JSON.parse(r.stdout);
}

function assert(cond, msg) {
  if (!cond) throw new Error("ASSERTION FAILED: " + msg);
}

try {
  // 1. UNSAT 3-var bundle -> PROVEN (fresh), then PROVEN (reused: true)
  const u1 = runCli(["examples/unsat-3var.uor.json"]);
  assert(u1.verdict === "PROVEN", "unsat-3var first verdict PROVEN: " + JSON.stringify(u1));
  assert(u1.label === "rule proved, runner tested", "unsat-3var honest label: " + u1.label);
  assert(u1.reused === false, "unsat-3var first run not reused");
  assert(/^blake3:[0-9a-f]{64}$/.test(u1.claim_kappa), "unsat-3var claim_kappa valid");

  const u2 = runCli(["examples/unsat-3var.uor.json"]);
  assert(u2.verdict === "PROVEN" && u2.reused === true, "unsat-3var second run answered from saved result");
  assert(u2.claim_kappa === u1.claim_kappa && u2.record_kappa === u1.record_kappa, "unsat-3var kappas identical on reuse");

  // 2. CI=true disables saved results (LexLean SPEC 9.4)
  const uCi = runCli(["examples/unsat-3var.uor.json"], { CI: "true" });
  assert(uCi.verdict === "PROVEN" && uCi.reused === false, "CI=true disables reuse store");

  // 3. SAT 3-var counterexample -> REFUTED
  const s1 = runCli(["examples/sat-3var-cex.uor.json"]);
  assert(s1.verdict === "REFUTED", "sat-3var-cex verdict REFUTED: " + JSON.stringify(s1));
  assert(s1.label === "rule proved, runner tested", "sat-3var-cex honest label");

  // 4. Inline CNF claim with valid resolution proof -> PROVEN
  const in1 = runCli(["1;-1,2;-2", "--proof", "RES|0,1,1;3,2,2"]);
  assert(in1.verdict === "PROVEN", "inline CNF valid proof -> PROVEN");

  // 5. Inline CNF claim with bad proof -> UNDECIDED (never PROVEN, never REFUTED)
  const inBad = runCli(["1;-1,2;-2", "--proof", "RES|0,1,2;3,2,2"]);
  assert(inBad.verdict === "UNDECIDED", "inline CNF bad proof -> UNDECIDED");

  // 6. Inline CNF claim with no proof -> UNDECIDED
  const inNone = runCli(["1;-1,2;-2"]);
  assert(inNone.verdict === "UNDECIDED", "inline CNF no proof -> UNDECIDED");

  // 7. Metamath demo-id.mm -> PROVEN if mm-runner built, UNDECIDED otherwise (never crashes)
  const mm = runCli(["examples/demo-id.mm"]);
  assert(mm.verdict === "PROVEN" || mm.verdict === "UNDECIDED", "demo-id.mm clean verdict: " + mm.verdict);
  assert(/^blake3:[0-9a-f]{64}$/.test(mm.claim_kappa), "demo-id.mm has valid content kappa");

  // 8. Unknown inline text -> UNDECIDED (never guesses)
  const unk = runCli(["hello world not a claim"]);
  assert(unk.verdict === "UNDECIDED", "unknown claim -> UNDECIDED");

  console.log("RELEASE CLI VERIFICATION PASSED (8/8 checks, including reuse hit & CI=true no-cache).");
} finally {
  fs.rmSync(tmpHome, { recursive: true, force: true });
}
