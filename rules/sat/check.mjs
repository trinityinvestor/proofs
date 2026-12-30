// Standalone command for the same DIMACS extension used by bin/proofs.mjs.
import fs from "node:fs";
import { checkDimacsFile, satPublic } from "./cli.mjs";

const args = process.argv.slice(2);
let target = null, proof = null, model = null, json = false, error = null;
for (let i = 0; i < args.length; i++) {
  const a = args[i];
  if (a === "--json") json = true;
  else if (a === "--no-cache") continue;
  else if ((a === "--proof" || a === "--model") && i + 1 < args.length && !args[i + 1].startsWith("--")) {
    if (a === "--proof") {
      if (proof !== null) error = "Give only one proof.";
      proof = args[++i];
    } else {
      if (model !== null) error = "Give only one model.";
      model = args[++i];
    }
  } else if (!a.startsWith("--") && target === null) target = a;
  else error = "Unknown or incomplete argument.";
}
let out;
if (error) out = satPublic({ verdict: "UNDECIDED", reason: "SAT_RESULT: " + error });
else if (target === null || (proof === null && model === null)) {
  // Still answer UNDECIDED when a claim is present but evidence is absent.
  if (target !== null && fs.existsSync(target)) out = satPublic(checkDimacsFile({ target }));
  else {
    console.error("Usage: node rules/sat/check.mjs <claim.cnf> --proof <proof.lrat> [--json]");
    console.error("       node rules/sat/check.mjs <claim.cnf> --model <model.txt> [--json]");
    process.exit(2);
  }
} else out = satPublic(checkDimacsFile({ target, proof, model }));

if (json) {
  console.log(JSON.stringify({
    verdict: out.verdict, label: out.label, reason: out.reason,
    claim_kappa: out.claimKappa, record_kappa: out.recordKappa,
    evidence_kappa: out.evidenceKappa, checker_kappa: out.checkerKappa, reused: out.reused,
  }, null, 2));
} else {
  console.log("Verdict:  " + out.verdict);
  console.log("Label:    " + out.label);
  console.log("Reason:   " + out.reason);
  if (out.claimKappa) console.log("Claim k:  " + out.claimKappa);
  if (out.evidenceKappa) console.log("Evidence k: " + out.evidenceKappa);
  if (out.checkerKappa) console.log("Checker k: " + out.checkerKappa);
  if (out.recordKappa) console.log("Record k: " + out.recordKappa);
  console.log("Reused:   " + (out.reused ? "yes (local saved result)" : "no (fresh check)"));
}
