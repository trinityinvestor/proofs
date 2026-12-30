#!/usr/bin/env node
// Produces and checks proof records.
//   node scripts/proof-record.mjs produce   run Lean on each recorded source and write the record
//   node scripts/proof-record.mjs check     check each record against its Lean source; rerun Lean if installed
// A record is the only basis for the label "rule proved". Without Lean installed, check
// verifies the record fields and the source kappa, and says that the Lean rerun was not run.

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { contentKappa } from "../core/lib/object.mjs";
import { verifyProofRecord, ALLOWED_AXIOMS, PROOF_RECORD_SPEC } from "../core/lib/proof-record.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const RELEASE_ROOT = path.resolve(HERE, "..");
// The core folder is core/ in the release and the root itself in the standalone core.
const CORE_ROOT = fs.existsSync(path.join(RELEASE_ROOT, "core", "lib")) ? path.join(RELEASE_ROOT, "core") : RELEASE_ROOT;

const RECORDS = [
  {
    record: path.join(CORE_ROOT, "lean-proofs", "cnf-cert.proof-record.json"),
    lean_source: "lean-proofs/UniversalObject.lean",
    namespace: "UniversalLink",
    statements: ["checkResProof_sound", "checkCounterexample_sound"],
    about: "Lean functions checkResProof and checkCounterexample in lean-proofs/UniversalObject.lean",
    runner_gap: "The Lean proof is about the Lean function. The JavaScript that runs is a tested equivalent of that function, not a proved one.",
  },
];

function findLean() {
  if (process.env.LEAN_BIN && fs.existsSync(process.env.LEAN_BIN)) return process.env.LEAN_BIN;
  const r = spawnSync("lean", ["--version"], { encoding: "utf8" });
  if (r.status === 0) return "lean";
  return null;
}

function leanVersion(lean) {
  const r = spawnSync(lean, ["--version"], { encoding: "utf8" });
  const m = /version ([0-9]+\.[0-9]+\.[0-9]+[^,]*)/.exec((r.stdout || "") + (r.stderr || ""));
  return m ? m[1].trim() : null;
}

// Runs Lean on the source plus #print axioms lines appended inside the file's namespace.
function runLean(lean, spec) {
  const srcPath = path.join(CORE_ROOT, spec.lean_source);
  const src = fs.readFileSync(srcPath, "utf8");
  const prints = spec.statements.map(s => "#print axioms " + s).join("\n") + "\n";
  const endMarker = "\nend " + spec.namespace + "\n";
  const idx = src.lastIndexOf(endMarker);
  const text = idx >= 0 ? src.slice(0, idx) + "\n" + prints + src.slice(idx) : src + "\n" + prints;
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "uor-proof-record-"));
  try {
    const f = path.join(dir, path.basename(srcPath));
    fs.writeFileSync(f, text);
    const r = spawnSync(lean, [f], { encoding: "utf8", cwd: dir, maxBuffer: 64 * 1024 * 1024 });
    const out = (r.stdout || "") + (r.stderr || "");
    const axioms = {};
    for (const s of spec.statements) {
      const full = spec.namespace + "." + s;
      const dep = new RegExp("^'" + full.replace(/\./g, "\\.") + "' depends on axioms: \\[([^\\]]*)\\]$", "m").exec(out);
      const none = new RegExp("^'" + full.replace(/\./g, "\\.") + "' does not depend on any axioms$", "m").exec(out);
      if (dep) axioms[s] = dep[1].split(",").map(x => x.trim()).filter(Boolean).sort();
      else if (none) axioms[s] = [];
    }
    return { exit: r.status, out, axioms };
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function checkAxioms(axioms, statements) {
  const bad = [];
  for (const s of statements) {
    if (!Array.isArray(axioms[s])) { bad.push("no axiom line for " + s); continue; }
    for (const a of axioms[s]) if (!ALLOWED_AXIOMS.includes(a)) bad.push(s + " uses " + a);
  }
  return bad;
}

const mode = process.argv[2] || "check";
let failures = 0;

if (mode === "produce") {
  const lean = findLean();
  if (!lean) {
    console.error("PROOF RECORD NOT PRODUCED: Lean is not installed (set LEAN_BIN or put lean on PATH).");
    process.exit(1);
  }
  const version = leanVersion(lean);
  for (const spec of RECORDS) {
    const r = runLean(lean, spec);
    const bad = checkAxioms(r.axioms, spec.statements);
    if (r.exit !== 0 || bad.length) {
      console.error("PROOF RECORD NOT PRODUCED for " + spec.lean_source + ": Lean exit " + r.exit + " " + bad.join("; "));
      console.error(r.out);
      failures++;
      continue;
    }
    const rec = {
      spec: PROOF_RECORD_SPEC,
      lean_source: spec.lean_source,
      lean_source_kappa: contentKappa(fs.readFileSync(path.join(CORE_ROOT, spec.lean_source))),
      statements: spec.statements,
      lean_version: version,
      exit_code: r.exit,
      axioms: r.axioms,
      about: spec.about,
      runner_gap: spec.runner_gap,
    };
    fs.writeFileSync(spec.record, JSON.stringify(rec, null, 2) + "\n");
    console.log("PROOF RECORD WRITTEN " + path.relative(RELEASE_ROOT, spec.record).split(path.sep).join("/") + " kappa " + contentKappa(fs.readFileSync(spec.record)));
  }
  process.exit(failures ? 1 : 0);
} else if (mode === "check") {
  const lean = findLean();
  for (const spec of RECORDS) {
    const v = verifyProofRecord(spec.record, CORE_ROOT);
    const rel = path.relative(RELEASE_ROOT, spec.record).split(path.sep).join("/");
    if (!v.proved) {
      console.error("PROOF RECORD CHECK FAILED " + rel + ": " + v.reason);
      failures++;
      continue;
    }
    for (const s of spec.statements) {
      if (!v.record.statements.includes(s)) {
        console.error("PROOF RECORD CHECK FAILED " + rel + ": missing statement " + s);
        failures++;
      }
    }
    if (!lean) {
      console.log("PROOF RECORD CHECK PASSED " + rel + " (fields and source kappa). Lean rerun NOT RUN: Lean is not installed.");
      continue;
    }
    const r = runLean(lean, spec);
    const bad = checkAxioms(r.axioms, spec.statements);
    if (r.exit !== 0 || bad.length) {
      console.error("PROOF RECORD CHECK FAILED " + rel + ": Lean rerun exit " + r.exit + " " + bad.join("; "));
      failures++;
      continue;
    }
    for (const s of spec.statements) {
      const a = JSON.stringify([...(v.record.axioms[s] || [])].sort());
      const b = JSON.stringify(r.axioms[s]);
      if (a !== b) {
        console.error("PROOF RECORD CHECK FAILED " + rel + ": axioms for " + s + " recorded " + a + " rerun " + b);
        failures++;
      }
    }
    const ver = leanVersion(lean);
    if (ver !== v.record.lean_version) {
      console.log("NOTE: record made with Lean " + v.record.lean_version + ", rerun with Lean " + ver);
    }
    console.log("PROOF RECORD CHECK PASSED " + rel + " kappa " + v.recordKappa + " (Lean rerun exit " + r.exit + ")");
  }
  process.exit(failures ? 1 : 0);
} else {
  console.error("Usage: node scripts/proof-record.mjs produce|check");
  process.exit(2);
}
