#!/usr/bin/env node
// Planted defect gate test:
// Plants real defects in temporary copies and asserts that the release gate FAILS on every one.
// If any planted defect slips past the gate, this script exits non-zero.

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");

const tmpBase = fs.mkdtempSync(path.join(os.tmpdir(), "uor-planted-defect-"));
try {
  // Defect 1: weaken decodeObject in a temp copy of core/ to ignore trailing bytes
  const copy1 = path.join(tmpBase, "core-defect");
  fs.cpSync(path.join(REPO_ROOT, "core"), copy1, { recursive: true });
  const objPath = path.join(copy1, "lib", "object.mjs");
  const origObj = fs.readFileSync(objPath, "utf8");
  const weakened = origObj.replace(
    'if (outLen > MAX_OUTPUT_BYTES || p + outLen !== buf.length)',
    'if (outLen > MAX_OUTPUT_BYTES || p + outLen > buf.length)'
  ).replace(
    'if (reencoded.length !== buf.length) throw new Error("NON_CANONICAL_REENCODE_LEN");',
    'if (false) throw new Error("NON_CANONICAL_REENCODE_LEN");'
  ).replace(
    'for (let i = 0; i < buf.length; i++) {',
    'for (let i = 0; i < reencoded.length; i++) {'
  );
  if (weakened === origObj) throw new Error("Could not plant defect 1");
  fs.writeFileSync(objPath, weakened);

  const r1 = spawnSync(process.execPath, [path.join(copy1, "run-all.mjs")], { encoding: "utf8" });
  if (r1.status === 0) {
    console.error("PLANTED DEFECT 1 FAILED TO TRIP GATE (core accepted trailing bytes!)");
    process.exit(1);
  }
  console.log("Planted defect 1 (trailing-byte decoder bug) tripped core gate as expected (exit " + r1.status + ").");

  // Defect 2: plant sorry in a temp Lean file and assert audit-lean.mjs rejects it
  const copy2 = path.join(tmpBase, "lean-defect-sorry");
  fs.mkdirSync(copy2, { recursive: true });
  fs.writeFileSync(path.join(copy2, "Bad.lean"), "theorem bad : False := by sorry\n");
  const r2 = spawnSync(process.execPath, [path.join(REPO_ROOT, "scripts", "audit-lean.mjs"), copy2], { encoding: "utf8" });
  if (r2.status === 0) {
    console.error("PLANTED DEFECT 2 FAILED TO TRIP GATE (audit-lean accepted sorry!)");
    process.exit(1);
  }
  console.log("Planted defect 2 (sorry in Lean) tripped audit gate as expected (exit " + r2.status + ").");

  // Defect 3: plant native_decide in a temp Lean file and assert audit-lean.mjs rejects it
  const copy3 = path.join(tmpBase, "lean-defect-nd");
  fs.mkdirSync(copy3, { recursive: true });
  fs.writeFileSync(path.join(copy3, "BadND.lean"), "theorem bad_nd : 1 = 1 := by native_decide\n");
  const r3 = spawnSync(process.execPath, [path.join(REPO_ROOT, "scripts", "audit-lean.mjs"), copy3], { encoding: "utf8" });
  if (r3.status === 0) {
    console.error("PLANTED DEFECT 3 FAILED TO TRIP GATE (audit-lean accepted native_decide!)");
    process.exit(1);
  }
  console.log("Planted defect 3 (native_decide in Lean) tripped audit gate as expected (exit " + r3.status + ").");

  // Defect 4: plant custom axiom in a temp Lean file and assert audit-lean.mjs rejects it
  const copy4 = path.join(tmpBase, "lean-defect-ax");
  fs.mkdirSync(copy4, { recursive: true });
  fs.writeFileSync(path.join(copy4, "BadAx.lean"), "axiom myFakeAxiom : False\n");
  const r4 = spawnSync(process.execPath, [path.join(REPO_ROOT, "scripts", "audit-lean.mjs"), copy4], { encoding: "utf8" });
  if (r4.status === 0) {
    console.error("PLANTED DEFECT 4 FAILED TO TRIP GATE (audit-lean accepted custom axiom!)");
    process.exit(1);
  }
  console.log("Planted defect 4 (custom axiom in Lean) tripped audit gate as expected (exit " + r4.status + ").");

  console.log("ALL 4 PLANTED DEFECTS CAUGHT BY GATE.");
} finally {
  fs.rmSync(tmpBase, { recursive: true, force: true });
}
