#!/usr/bin/env node
// Writes the example outputs in README.md from real runs of bin/proofs.mjs.
//   node scripts/readme-examples.mjs          replace the marked blocks in README.md
//   node scripts/readme-examples.mjs --check  exit 1 if README.md differs from a real run
// Each run uses a fresh empty HOME, so the first run is never answered from saved results.

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, "..");
const README = path.join(ROOT, "README.md");

const EXAMPLES = [
  { id: "unsat_first", args: ["examples/unsat-3var.uor.json"], repeat: 1 },
  { id: "unsat_second", args: ["examples/unsat-3var.uor.json"], repeat: 2 },
  { id: "sat_cex", args: ["examples/sat-3var-cex.uor.json"], repeat: 1 },
  { id: "mm_demo", args: ["examples/demo-id.mm", "--node"], repeat: 1 },
  { id: "prop_proven", args: ["p -> p"], repeat: 1 },
  { id: "prop_refuted", args: ["p -> q"], repeat: 1 },
  { id: "prop_undecided", args: ["Nat.avg_comm"], repeat: 1 },
  { id: "prop_proof", args: ["rules/propositional-prism/examples/proven.uor.json"], repeat: 1 },
];

function runExample(ex) {
  const home = fs.mkdtempSync(path.join(os.tmpdir(), "uor-readme-"));
  try {
    const env = { ...process.env, HOME: home, USERPROFILE: home };
    delete env.CI;
    delete env.XDG_CACHE_HOME;
    delete env.UOR_PROOFS_CACHE_DIR;
    let out = "";
    for (let i = 0; i < ex.repeat; i++) {
      const r = spawnSync(process.execPath, [path.join("bin", "proofs.mjs"), ...ex.args], { cwd: ROOT, env, encoding: "utf8" });
      if (r.status !== 0) throw new Error("run failed for " + ex.id + ": " + r.stderr);
      out = r.stdout;
    }
    return out.replace(/\r\n/g, "\n").replace(/\n+$/, "");
  } finally {
    fs.rmSync(home, { recursive: true, force: true });
  }
}

const check = process.argv.includes("--check");
let readme = fs.readFileSync(README, "utf8").replace(/\r\n/g, "\n");
let mismatches = 0;
for (const ex of EXAMPLES) {
  const real = runExample(ex);
  const start = "<!-- EXAMPLE " + ex.id + " START -->\n```text\n";
  const end = "\n```\n<!-- EXAMPLE " + ex.id + " END -->";
  const a = readme.indexOf(start);
  const b = a >= 0 ? readme.indexOf(end, a) : -1;
  if (a < 0 || b < 0) {
    console.error("README EXAMPLE MISSING: " + ex.id);
    mismatches++;
    continue;
  }
  const shown = readme.slice(a + start.length, b);
  if (check) {
    if (shown !== real) {
      console.error("README EXAMPLE DIFFERS FROM REAL RUN: " + ex.id);
      console.error("README:\n" + shown + "\nREAL RUN:\n" + real);
      mismatches++;
    } else {
      console.log("README EXAMPLE MATCHES REAL RUN: " + ex.id);
    }
  } else {
    readme = readme.slice(0, a + start.length) + real + readme.slice(b);
  }
}
if (!check) {
  fs.writeFileSync(README, readme);
  console.log("README EXAMPLES WRITTEN FROM REAL RUNS: " + EXAMPLES.length);
}
process.exit(mismatches ? 1 : 0);
