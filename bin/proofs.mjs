#!/usr/bin/env node
// One command for a person: give it a claim or a file and get
// PROVEN, REFUTED, or UNDECIDED, a plain reason, and the kappa.
// Repeat runs answer from the local device-bound reuse store (disabled when CI=true or --no-cache).

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

import { KIND, contentKappa, makeObject } from "../core/lib/object.mjs";
import { ObjectStore, RuleRegistry, ReuseStore, check, VERDICT, LABEL } from "../core/lib/core.mjs";
import {
  RULE_NAME as CNF_RULE, registerCnfCert, encodeCnf, makeResEvidence, makeCexEvidence,
} from "../core/examples/cnf-cert-rule.mjs";
import { MM_RULE, registerMetamathRule, findMmRunner } from "../rules/metamath/adapter.mjs";
import { PRISM_RULE, registerPrismSlot, findPrismHolo } from "../rules/propositional-prism/adapter.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");

// Saved results live in this user's cache folder, next to a random 32 byte secret that
// never leaves this machine. A saved entry is reused only if its MAC verifies under that
// secret. On POSIX systems the secret and the folder must be private to this user (0600
// and 0700); otherwise saved results are switched off and every check runs fresh.
function getCacheDir() {
  if (process.env.UOR_PROOFS_CACHE_DIR) return path.resolve(process.env.UOR_PROOFS_CACHE_DIR);
  if (process.env.XDG_CACHE_HOME) return path.join(process.env.XDG_CACHE_HOME, "uor-proofs");
  const home = os.homedir();
  if (process.platform === "win32") {
    const local = process.env.LOCALAPPDATA || path.join(home, "AppData", "Local");
    return path.join(local, "uor-proofs");
  }
  return path.join(home, ".cache", "uor-proofs");
}

function privateEnough(p, wantMode) {
  if (process.platform === "win32") return true; // POSIX mode bits do not apply
  const st = fs.statSync(p);
  if (typeof process.getuid === "function" && st.uid !== process.getuid()) return false;
  return (st.mode & 0o077) === 0 && (st.mode & 0o777 & wantMode) !== 0 || (st.mode & 0o077) === 0;
}

function loadPersistentReuseStore(noCache) {
  if (noCache || process.env.CI === "true" || process.env.CI === "1") {
    return { reuseStore: null, save: () => {}, note: null };
  }
  const dir = getCacheDir();
  const keyFile = path.join(dir, "device-secret.bin");
  const dataFile = path.join(dir, "reuse-v1.json");
  let secret;
  try {
    if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true, mode: 0o700 });
    if (!privateEnough(dir, 0o700)) {
      return { reuseStore: null, save: () => {}, note: "saved results off: cache folder is not private to this user" };
    }
    if (fs.existsSync(keyFile)) {
      if (!privateEnough(keyFile, 0o600)) {
        return { reuseStore: null, save: () => {}, note: "saved results off: device secret file is readable by others" };
      }
      const b = fs.readFileSync(keyFile);
      if (b.length !== 32) {
        return { reuseStore: null, save: () => {}, note: "saved results off: device secret file is damaged" };
      }
      secret = new Uint8Array(b);
    } else {
      // No secret: create one. Anything saved under an earlier secret can no longer verify.
      secret = new Uint8Array(crypto.randomBytes(32));
      fs.writeFileSync(keyFile, secret, { mode: 0o600, flag: "wx" });
    }
  } catch {
    return { reuseStore: null, save: () => {}, note: "saved results off: cache folder not usable" };
  }
  const rs = new ReuseStore(secret);
  try {
    if (fs.existsSync(dataFile)) {
      const parsed = JSON.parse(fs.readFileSync(dataFile, "utf8"));
      if (parsed && typeof parsed === "object" && parsed.entries) rs.loadOwn(parsed.entries);
    }
  } catch {
    // Damaged cache file is ignored; verdicts are never affected.
  }
  const save = () => {
    try {
      const tmp = dataFile + "." + process.pid + ".tmp";
      fs.writeFileSync(tmp, JSON.stringify({ version: 1, entries: rs.exportOwn() }, null, 2) + "\n", { mode: 0o600 });
      fs.renameSync(tmp, dataFile);
    } catch {
      // Non-fatal: cache write failure never affects verdict.
    }
  };
  return { reuseStore: rs, save, note: null };
}

function mapPublicVerdict(coreVerdict) {
  if (coreVerdict === VERDICT.ACCEPTED) return "PROVEN";
  if (coreVerdict === VERDICT.REFUTED) return "REFUTED";
  return "UNDECIDED";
}

function plainReason(res) {
  if (res.reused) return "Answered from local verified saved result matching the exact claim, rule, checker, and evidence kappas.";
  switch (res.reason) {
    case "RESOLUTION_DERIVED_EMPTY_CLAUSE":
      return "Binary resolution certificate derived the empty clause, proving the CNF formula unsatisfiable.";
    case "CHECKED_SATISFYING_COUNTEREXAMPLE":
      return "Counterexample assignment satisfies every clause, refuting the unsatisfiability claim.";
    case "MM_RUNNER_OK":
      return "Metamath checker verified every theorem proof in the database.";
    case "MM_INCLUDE_NOT_SUPPORTED":
      return "Metamath file uses the include command $[ , which the command line tool does not support.";
    case "MM_RUNNER_NOT_BUILT":
      return "Metamath native runner is not built yet. Install Lean 4 and run lake build inside rules/metamath/lean-host.";
    case "PRISM_SLOT_EMPTY":
      return "Propositional proof tool slot is empty in this preview.";
    case "MISSING_EVIDENCE":
      return "No proof or counterexample certificate was supplied for this claim.";
    case "REPLAYED_OR_UNBOUND_EVIDENCE":
      return "Certificate does not match this claim kappa and was refused.";
    case "INVALID_COUNTEREXAMPLE":
      return "Supplied counterexample does not satisfy the formula and was refused.";
    case "PROOF_DID_NOT_DERIVE_EMPTY_CLAUSE":
      return "Resolution steps did not derive the empty clause and were refused.";
    case "INVALID_RESOLUTION_PIVOT":
      return "A resolution step named a missing pivot literal and was refused.";
    default:
      return "Check did not establish the claim (" + res.reason + ").";
  }
}

function printResult({ verdict, label, reason, claimKappa, recordKappa, evidenceKappa, reused, jsonMode }) {
  const out = {
    verdict,
    label,
    reason,
    claim_kappa: claimKappa,
    record_kappa: recordKappa,
    evidence_kappa: evidenceKappa,
    reused,
  };
  if (jsonMode) {
    console.log(JSON.stringify(out, null, 2));
  } else {
    console.log(`Verdict:  ${verdict}`);
    console.log(`Label:    ${label}`);
    console.log(`Reason:   ${reason}`);
    console.log(`Claim k:  ${claimKappa}`);
    if (recordKappa) console.log(`Record k: ${recordKappa}`);
    console.log(`Reused:   ${reused ? "yes (local saved result)" : "no (fresh check)"}`);
  }
}

function usage() {
  console.log(`Usage:
  node bin/proofs.mjs <file.uor.json | file.mm | claim> [--proof <file-or-string>] [--no-cache] [--json] [--node]

Examples:
  node bin/proofs.mjs examples/unsat-3var.uor.json
  node bin/proofs.mjs examples/sat-3var-cex.uor.json
  node bin/proofs.mjs examples/demo-id.mm
  node bin/proofs.mjs "1;-1,2;-2" --proof "RES|0,1,1;3,2,2"`);
}

function main() {
  const args = process.argv.slice(2);
  if (args.length === 0 || args.includes("-h") || args.includes("--help")) {
    usage();
    process.exit(args.length === 0 ? 2 : 0);
  }

  let target = null;
  let proofArg = null;
  let noCache = false;
  let jsonMode = false;
  let forceNode = false;

  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (a === "--no-cache") noCache = true;
    else if (a === "--json") jsonMode = true;
    else if (a === "--node") forceNode = true;
    else if (a === "--proof" && i + 1 < args.length) proofArg = args[++i];
    else if (!a.startsWith("--") && target === null) target = a;
  }

  if (!target) {
    usage();
    process.exit(2);
  }

  const store = new ObjectStore();
  const registry = new RuleRegistry();
  registerCnfCert(registry, { proved: true });
  registerMetamathRule(registry, { mmRunnerPath: findMmRunner(REPO_ROOT, { forceNode }) });
  registerPrismSlot(registry, { holoPath: findPrismHolo(REPO_ROOT) });

  const { reuseStore, save } = loadPersistentReuseStore(noCache);

  // Case 1: File path exists
  if (fs.existsSync(target) && fs.statSync(target).isFile()) {
    const ext = path.extname(target).toLowerCase();
    const rawBytes = fs.readFileSync(target);

    if (target.endsWith(".uor.json") || ext === ".json") {
      let bundle;
      try {
        bundle = JSON.parse(rawBytes.toString("utf8"));
      } catch {
        printResult({
          verdict: "UNDECIDED", label: LABEL.TESTED,
          reason: "Could not parse JSON bundle file.",
          claimKappa: contentKappa(rawBytes), recordKappa: null, evidenceKappa: null,
          reused: false, jsonMode,
        });
        process.exit(0);
      }
      if (bundle.kind === "cnf-unsat" && Array.isArray(bundle.clauses)) {
        const cnfBytes = encodeCnf(bundle.clauses);
        const claimK = store.putContent(cnfBytes);
        const rec = makeObject(CNF_RULE, [claimK], "UNSAT");
        let ev = null;
        if (Array.isArray(bundle.resolution_steps)) {
          ev = makeResEvidence(claimK, bundle.resolution_steps);
        } else if (bundle.counterexample && typeof bundle.counterexample === "object") {
          const env = new Map();
          for (const [k, v] of Object.entries(bundle.counterexample)) env.set(Number(k), Boolean(v));
          ev = makeCexEvidence(claimK, env);
        }
        const res = check({ registry, store, reuseStore, record: rec, evidence: ev });
        save();
        printResult({
          verdict: mapPublicVerdict(res.verdict),
          label: res.label,
          reason: plainReason(res),
          claimKappa: claimK,
          recordKappa: res.recordKappa,
          evidenceKappa: res.evidenceKappa,
          reused: res.reused,
          jsonMode,
        });
        process.exit(0);
      }
      printResult({
        verdict: "UNDECIDED", label: LABEL.ASSUMED,
        reason: "Unsupported JSON bundle format.",
        claimKappa: contentKappa(rawBytes), recordKappa: null, evidenceKappa: null,
        reused: false, jsonMode,
      });
      process.exit(0);
    }

    if (ext === ".mm") {
      const claimK = store.putContent(rawBytes);
      const rec = makeObject(MM_RULE, [claimK], "VALID_MM");
      const ev = makeObject("uor/obj/evidence/1", [claimK], rawBytes);
      const res = check({ registry, store, reuseStore, record: rec, evidence: ev });
      save();
      printResult({
        verdict: mapPublicVerdict(res.verdict),
        label: res.label,
        reason: plainReason(res),
        claimKappa: claimK,
        recordKappa: res.recordKappa,
        evidenceKappa: res.evidenceKappa,
        reused: res.reused,
        jsonMode,
      });
      process.exit(0);
    }

    // Unknown file extension -> UNDECIDED with content kappa
    printResult({
      verdict: "UNDECIDED", label: LABEL.ASSUMED,
      reason: "Unsupported file format. Provide a .uor.json bundle, a .mm Metamath file, or an inline CNF claim.",
      claimKappa: contentKappa(rawBytes), recordKappa: null, evidenceKappa: null,
      reused: false, jsonMode,
    });
    process.exit(0);
  }

  // Case 2: Inline CNF claim (e.g. "1;-1,2;-2")
  const claimBytes = new TextEncoder().encode(target);
  const claimK = store.putContent(claimBytes);
  if (/^-?[1-9][0-9]*(?:,-?[1-9][0-9]*)*(?:;-?[1-9][0-9]*(?:,-?[1-9][0-9]*)*)*$/.test(target)) {
    const rec = makeObject(CNF_RULE, [claimK], "UNSAT");
    let ev = null;
    if (proofArg) {
      const pText = fs.existsSync(proofArg) ? fs.readFileSync(proofArg, "utf8") : proofArg;
      ev = makeObject("uor/obj/evidence/1", [claimK], pText);
    }
    const res = check({ registry, store, reuseStore, record: rec, evidence: ev });
    save();
    printResult({
      verdict: mapPublicVerdict(res.verdict),
      label: res.label,
      reason: plainReason(res),
      claimKappa: claimK,
      recordKappa: res.recordKappa,
      evidenceKappa: res.evidenceKappa,
      reused: res.reused,
      jsonMode,
    });
    process.exit(0);
  }

  // Fallback: unknown inline claim -> UNDECIDED (never guess!)
  printResult({
    verdict: "UNDECIDED", label: LABEL.ASSUMED,
    reason: "Could not identify claim language. Supply a .uor.json file, a .mm file, or a CNF claim with --proof.",
    claimKappa: claimK, recordKappa: null, evidenceKappa: null,
    reused: false, jsonMode,
  });
}

main();
