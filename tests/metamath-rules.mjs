#!/usr/bin/env node
// Regression tests for Metamath source rules. Files in tests/metamath-rules are original.
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { checkMmFile } from "../rules/metamath/js/mm-loader.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, "..");
const DIR = path.join(HERE, "metamath-rules");
const EXPECTED_CHECKS = 22;
const cases = [
  {
    "file": "valid-base.mm",
    "verdict": "PROVEN",
    "message": null
  },
  {
    "file": "01-dollar-in-constant.mm",
    "verdict": "UNDECIDED",
    "message": "invalid math symbol a$b"
  },
  {
    "file": "02-dollar-in-variable.mm",
    "verdict": "UNDECIDED",
    "message": "invalid math symbol a$b"
  },
  {
    "file": "03-label-equals-constant.mm",
    "verdict": "UNDECIDED",
    "message": "label wff is also a math symbol"
  },
  {
    "file": "04-label-equals-variable.mm",
    "verdict": "UNDECIDED",
    "message": "label y is also a math symbol"
  },
  {
    "file": "05-label-equals-later-constant.mm",
    "verdict": "UNDECIDED",
    "message": "label later is also a math symbol"
  },
  {
    "file": "05-label-equals-later-variable.mm",
    "verdict": "UNDECIDED",
    "message": "label later is also a math symbol"
  },
  {
    "file": "06-variable-without-floating-axiom.mm",
    "verdict": "UNDECIDED",
    "message": "variable z in ax-z has no active $f statement"
  },
  {
    "file": "06-variable-without-floating-hypothesis.mm",
    "verdict": "UNDECIDED",
    "message": "variable z in hyp-z has no active $f statement"
  },
  {
    "file": "06-variable-without-floating-theorem.mm",
    "verdict": "UNDECIDED",
    "message": "variable z in th-z has no active $f statement"
  },
  {
    "file": "06-floating-expired.mm",
    "verdict": "UNDECIDED",
    "message": "variable z in ax-z has no active $f statement"
  },
  {
    "file": "06-floating-after-use.mm",
    "verdict": "UNDECIDED",
    "message": "variable z in ax-z has no active $f statement"
  },
  {
    "file": "07-variable-type-changes-disjoint-scopes.mm",
    "verdict": "UNDECIDED",
    "message": "variable u has type term in an earlier $f but type wff in u2"
  },
  {
    "file": "07-valid-same-type-disjoint-scopes.mm",
    "verdict": "PROVEN",
    "message": null
  },
  {
    "file": "labels-valid-characters.mm",
    "verdict": "PROVEN",
    "message": null
  },
  {
    "file": "labels-invalid-quote.mm",
    "verdict": "UNDECIDED",
    "message": "invalid label bad\"label"
  },
  {
    "file": "labels-invalid-slash.mm",
    "verdict": "UNDECIDED",
    "message": "invalid label bad/label"
  },
  {
    "file": "labels-invalid-greater.mm",
    "verdict": "UNDECIDED",
    "message": "invalid label bad>label"
  },
  {
    "file": "labels-invalid-floating.mm",
    "verdict": "UNDECIDED",
    "message": "invalid label f/y"
  },
  {
    "file": "labels-invalid-essential.mm",
    "verdict": "UNDECIDED",
    "message": "invalid label hy+p"
  },
  {
    "file": "labels-invalid-theorem.mm",
    "verdict": "UNDECIDED",
    "message": "invalid label th>zero"
  }
];

let passed = 0, failed = 0;
function ok(cond, name, detail = "") {
  if (cond) { passed++; console.log("PASS " + name); }
  else { failed++; console.log("FAIL " + name + " :: " + detail); }
}
const home = fs.mkdtempSync(path.join(os.tmpdir(), "uor-metamath-rules-"));
try {
  const env = { ...process.env, CI: "true", HOME: home, USERPROFILE: home };
  delete env.UOR_MM_RUNNER;
  for (const c of cases) {
    const file = path.join(DIR, c.file);
    const r = spawnSync(process.execPath, [path.join(ROOT, "bin", "proofs.mjs"), file, "--json", "--node"], { cwd: ROOT, env, encoding: "utf8" });
    let out = null;
    try { out = JSON.parse(r.stdout); } catch {}
    const loader = checkMmFile(file);
    const loaderOk = c.verdict === "PROVEN"
      ? loader.status === "ok"
      : loader.status === "load_error" && loader.message.includes(c.message);
    const reasonOk = c.verdict === "PROVEN" || (out && out.reason.includes("MM_LOAD_ERROR"));
    ok(r.status === 0 && out && out.verdict === c.verdict && loaderOk && reasonOk,
      c.file + " -> " + c.verdict, JSON.stringify({ exit: r.status, stdout: r.stdout, stderr: r.stderr, loader }));
  }
  const listed = fs.readdirSync(DIR).sort();
  const expected = cases.map(c => c.file).sort();
  ok(JSON.stringify(listed) === JSON.stringify(expected), "every Metamath regression file is tested", JSON.stringify(listed));
} finally {
  fs.rmSync(home, { recursive: true, force: true });
}
const ran = passed + failed;
console.log("METAMATH RULES: " + passed + " passed, " + failed + " failed, " + ran + " checks ran (expected " + EXPECTED_CHECKS + ")");
if (failed > 0 || ran !== EXPECTED_CHECKS) process.exit(1);
