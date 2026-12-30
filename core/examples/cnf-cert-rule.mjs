// Complete example rule: uor/rule/cnf_cert/1 (plain content claims + record evidence)
// Demonstrates "Limits turned around": the core NEVER searches; it only replays certificates.
// - No variable limit (works at 10, 100, 1,000+ variables in milliseconds).
// - ACCEPTED ("rule proved, runner tested" in JS; "proved" when executed by Lean-compiled runner):
//   valid binary resolution certificate deriving the empty clause [].
// - REFUTED: one checked satisfying assignment (counterexample to UNSAT).
// - REFUSED: malformed, wrong, or replayed certificate (never REFUTED!).

import path from "node:path";
import { fileURLToPath } from "node:url";
import { KIND, makeObject } from "../lib/object.mjs";
import { LABEL } from "../lib/core.mjs";
import { moduleClosureBytes } from "../lib/checker-id.mjs";
import { verifyProofRecord } from "../lib/proof-record.mjs";

export const RULE_NAME = "uor/rule/cnf_cert/1";

export const RELATION_TEXT =
  "relation cnf_unsat(cnf: List (List Int)) := forall env: Nat -> Bool, not (evalCnf env cnf)";

// Canonical text serialization for CNF: clauses separated by ';', literals separated by ',' (e.g. "1,-2;-1;2")
export function encodeCnf(clauses) {
  return new TextEncoder().encode(clauses.map(c => c.join(",")).join(";"));
}

export function decodeCnf(bytes) {
  const s = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  if (s.length === 0) return [];
  return s.split(";").map(cl => {
    if (cl === "") return [];
    const lits = cl.split(",").map(tok => {
      if (!/^-?[1-9][0-9]*$/.test(tok)) throw new Error("BAD_LITERAL:" + tok);
      return Number(tok);
    });
    return lits;
  });
}

// Resolution proof record: binds exact CNF content kappa in inputs[0].
export function makeResEvidence(cnfKappa, steps) {
  const body = "RES|" + steps.map(([i, j, p]) => `${i},${j},${p}`).join(";");
  return makeObject("uor/obj/evidence/1", [cnfKappa], body);
}

// Counterexample record: binds exact CNF content kappa in inputs[0].
export function makeCexEvidence(cnfKappa, assignmentMap) {
  const keys = [...assignmentMap.keys()].sort((a, b) => a - b);
  const body = "CEX|" + keys.map(v => `${v}=${assignmentMap.get(v) ? 1 : 0}`).join(",");
  return makeObject("uor/obj/evidence/1", [cnfKappa], body);
}

function evalClause(clause, env) {
  for (const lit of clause) {
    const v = Math.abs(lit);
    const val = env.get(v);
    if (val === undefined) return false;
    if (lit > 0 ? val : !val) return true;
  }
  return false;
}

function resolveClauses(c1, c2, pivot) {
  if (!c1.includes(pivot) || !c2.includes(-pivot)) return null;
  const out = new Set();
  for (const l of c1) if (l !== pivot) out.add(l);
  for (const l of c2) if (l !== -pivot) out.add(l);
  return [...out];
}

// RES|<i>,<j>,<p>;...   CEX|<v>=<0|1>,...   numbers are 0|[1-9][0-9]* (indices) or [1-9][0-9]* (variables)
export function isCanonicalEvidenceText(t) {
  if (t.startsWith("RES|")) {
    const rest = t.slice(4);
    if (rest === "") return true;
    return rest.split(";").every(step => {
      const n = step.split(",");
      return n.length === 3 && /^(?:0|[1-9][0-9]*)$/.test(n[0]) && /^(?:0|[1-9][0-9]*)$/.test(n[1]) && /^[1-9][0-9]*$/.test(n[2]);
    });
  }
  if (t.startsWith("CEX|")) {
    const rest = t.slice(4);
    if (rest === "") return true;
    return rest.split(",").every(pair => /^[1-9][0-9]*=[01]$/.test(pair));
  }
  return true; // unknown kinds are refused below
}

export function cnfCertChecker(resolvedInputs, outputBytes, evResolved) {
  if (resolvedInputs.length !== 1) return { accepted: false, reason: "EXPECTED_ONE_CNF_INPUT" };
  const cnfInput = resolvedInputs[0];
  if (cnfInput.kind !== KIND.CONTENT) return { accepted: false, reason: "EXPECTED_CONTENT_CNF_INPUT" };
  const claimTag = new TextDecoder().decode(outputBytes);
  if (claimTag !== "UNSAT") return { accepted: false, reason: "EXPECTED_UNSAT_CLAIM_OUTPUT" };

  if (evResolved.kind !== KIND.RECORD) return { accepted: false, reason: "EXPECTED_RECORD_EVIDENCE" };
  const evObj = evResolved.obj;
  if (evObj.rule !== "uor/obj/evidence/1" || evObj.inputs.length !== 1 || evObj.inputs[0] !== cnfInput.kappa) {
    return { accepted: false, reason: "REPLAYED_OR_UNBOUND_EVIDENCE" };
  }

  let clauses;
  try {
    clauses = decodeCnf(cnfInput.bytes);
  } catch {
    return { accepted: false, reason: "MALFORMED_CNF" };
  }

  let evStr;
  try {
    evStr = new TextDecoder("utf-8", { fatal: true }).decode(evObj.output);
  } catch {
    return { accepted: false, reason: "EVIDENCE_NOT_UTF8" };
  }
  // Canonical bytes only: one proof text, one kappa. Spaces, tabs, newlines,
  // leading zeros, plus signs and hex forms are refused, never normalized.
  if (!isCanonicalEvidenceText(evStr)) {
    return { accepted: false, reason: "NON_CANONICAL_EVIDENCE_TEXT" };
  }

  if (evStr.startsWith("RES|")) {
    const rest = evStr.slice(4);
    const db = clauses.map(c => [...c]);
    if (rest.length > 0) {
      for (const part of rest.split(";")) {
        const nums = part.split(",");
        if (nums.length !== 3) return { accepted: false, reason: "MALFORMED_RES_STEP" };
        const i = Number(nums[0]), j = Number(nums[1]), pivot = Number(nums[2]);
        if (!Number.isInteger(i) || !Number.isInteger(j) || !Number.isInteger(pivot) || pivot <= 0) {
          return { accepted: false, reason: "INVALID_RES_INDICES" };
        }
        if (i < 0 || i >= db.length || j < 0 || j >= db.length) {
          return { accepted: false, reason: "RES_INDEX_OUT_OF_RANGE" };
        }
        const resolvent = resolveClauses(db[i], db[j], pivot);
        if (resolvent === null) return { accepted: false, reason: "INVALID_RESOLUTION_PIVOT" };
        db.push(resolvent);
      }
    }
    if (db.length > 0 && db[db.length - 1].length === 0) {
      return { accepted: true, reason: "RESOLUTION_DERIVED_EMPTY_CLAUSE" };
    }
    return { accepted: false, reason: "PROOF_DID_NOT_DERIVE_EMPTY_CLAUSE" };
  }

  if (evStr.startsWith("CEX|")) {
    const rest = evStr.slice(4);
    const env = new Map();
    if (rest.length > 0) {
      for (const pair of rest.split(",")) {
        const m = /^([1-9][0-9]*)=([01])$/.exec(pair);
        if (!m) return { accepted: false, reason: "MALFORMED_CEX_ASSIGNMENT" };
        env.set(Number(m[1]), m[2] === "1");
      }
    }
    for (const cl of clauses) {
      if (!evalClause(cl, env)) {
        return { accepted: false, reason: "INVALID_COUNTEREXAMPLE" };
      }
    }
    return { accepted: false, refuted: true, reason: "CHECKED_SATISFYING_COUNTEREXAMPLE" };
  }

  return { accepted: false, reason: "UNKNOWN_EVIDENCE_KIND" };
}

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const PROOF_RECORD_PATH = path.join(HERE, "..", "lean-proofs", "cnf-cert.proof-record.json");
const CORE_ROOT = path.resolve(HERE, "..");

// checkerBytes: the exact bytes of this module and every module it imports, read once.
export function cnfCheckerBytes() {
  return moduleClosureBytes(import.meta.url);
}

// The proof record is checked against the Lean source on disk. Without a valid record the
// label stays "tested". A caller cannot pass a sentence to make the rule "proved".
export function cnfProofRecordStatus() {
  return verifyProofRecord(PROOF_RECORD_PATH, CORE_ROOT);
}

export function registerCnfCert(registry, opts = {}) {
  // proved: false forces the label "tested". Nothing a caller passes can grant "rule proved":
  // that needs a valid proof record of a Lean run.
  const forcedTested = !!(opts && opts.proved === false);
  const pr = cnfProofRecordStatus();
  return registry.register({
    name: RULE_NAME,
    relationBytes: new TextEncoder().encode(RELATION_TEXT),
    checkerBytes: cnfCheckerBytes(),
    soundnessTheoremBytes: pr.proved && !forcedTested ? pr.recordBytes : null,
    unprovedLabel: LABEL.TESTED,
    inputKinds: [KIND.CONTENT],
    evidenceKind: KIND.RECORD,
    checkFn: cnfCertChecker,
  });
}

// Deterministic n-variable UNSAT implication chain:
// Clauses: [1], [-1, 2], [-2, 3], ..., [-(n-1), n], [-n]
// Resolution steps: resolve([1], [-1, 2], 1)->[2], ..., resolve([n], [-n], n)->[]
export function buildUnsatChain(nVars) {
  const clauses = [[1]];
  for (let v = 1; v < nVars; v++) clauses.push([-v, v + 1]);
  clauses.push([-nVars]);
  const steps = [];
  let curIdx = 0;
  for (let v = 1; v < nVars; v++) {
    steps.push([curIdx, v, v]);
    curIdx = clauses.length + steps.length - 1;
  }
  steps.push([curIdx, nVars, nVars]);
  return { clauses, steps };
}

// Deterministic n-variable SAT implication chain (same without [-n], satisfied by all true).
export function buildSatChain(nVars) {
  const clauses = [[1]];
  for (let v = 1; v < nVars; v++) clauses.push([-v, v + 1]);
  const env = new Map();
  for (let v = 1; v <= nVars; v++) env.set(v, true);
  return { clauses, env };
}
