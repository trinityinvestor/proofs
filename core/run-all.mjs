#!/usr/bin/env node
// One documented command that builds & tests lexlean-core from any clean copy,
// using ZERO paths outside this folder.
import { spawnSync } from "node:child_process";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const t0 = performance.now();
const r = spawnSync(process.execPath, [path.join(__dirname, "tests/attack-suite.mjs")], {
  cwd: __dirname,
  encoding: "utf8",
  maxBuffer: 10 * 1024 * 1024,
});
const ms = (performance.now() - t0).toFixed(1);
process.stdout.write(r.stdout || "");
process.stderr.write(r.stderr || "");
if (!(r.stdout || "").includes("ATTACK_SUITE_COMPLETE")) {
  console.error("FAILED: attack suite ended before its final report (ATTACK_SUITE_COMPLETE missing)");
  process.exit(1);
}
if (r.status !== 0) {
  console.error(`FAILED (exit ${r.status}, ${ms} ms)`);
  process.exit(r.status || 1);
}
console.log(`ALL CORE, CANONICALITY, BIJECTION, CNF-1000V, SPLIT-17MB, DELTA-1024, REUSE & 1M-LOOKUP TESTS PASSED (${ms} ms)`);
