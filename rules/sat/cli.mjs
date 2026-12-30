import { ObjectStore, RuleRegistry, LABEL } from "../../core/lib/core.mjs";
import { registerSatRule, checkSat, readInput, plain } from "./adapter.mjs";

export function checkDimacsFile({ target, proof = null, model = null, store = new ObjectStore(), registry = new RuleRegistry(), reuseStore = null }) {
  const fail = reason => ({ verdict: "UNDECIDED", label: LABEL.TESTED, reason: "SAT_RESULT: " + plain(reason), claimKappa: null, recordKappa: null, evidenceKappa: null, reused: false });
  try {
    if (proof !== null && model !== null) return fail("Give either a proof or a model, not both.");
    const evidencePath = model !== null ? model : proof;
    const mode = model !== null ? "model" : "auto";
    let claimBytes, evidenceBytes = null;
    try { claimBytes = readInput(target); }
    catch (e) { return fail(e.message.startsWith("input limit:") ? "Claim " + e.message + "." : "Could not read the DIMACS claim file."); }
    if (evidencePath !== null) {
      try { evidenceBytes = readInput(evidencePath); }
      catch (e) { return fail(e.message.startsWith("input limit:") ? "Evidence " + e.message + "." : "Could not read the proof or model file."); }
    }
    registerSatRule(registry, { mode });
    const result = checkSat({
      registry, store, reuseStore, claimBytes, evidenceBytes,
      reread: () => ({ claim: readInput(target), evidence: evidencePath === null ? null : readInput(evidencePath) }),
    });
    if (result.reused) {
      const reason = result.verdict === "ACCEPTED"
        ? "Saved answer for the same claim, proof and checker: the DIMACS formula is unsatisfiable."
        : result.verdict === "REFUTED"
          ? "Saved answer for the same claim, model and checker: the DIMACS formula is satisfiable."
          : "Saved answer for the same claim, evidence and checker: unsatisfiability was not established.";
      return { ...result, reason: "SAT_RESULT: " + plain(reason) };
    }
    return result;
  } catch {
    return fail("The DIMACS check could not be completed.");
  }
}

export function satPublic(res) {
  let reason;
  if (typeof res.reason === "string" && res.reason.startsWith("SAT_RESULT: ")) reason = res.reason.slice(12);
  else if (res.reason === "MISSING_EVIDENCE") reason = "No LRAT proof or model was supplied.";
  else reason = "The check did not establish whether the formula is unsatisfiable. " + (res.reason || "");
  return {
    verdict: res.verdict === "ACCEPTED" ? "PROVEN" : res.verdict === "REFUTED" ? "REFUTED" : "UNDECIDED",
    label: LABEL.TESTED,
    reason: plain(reason),
    claimKappa: res.claimKappa ?? null,
    recordKappa: res.recordKappa ?? null,
    evidenceKappa: res.evidenceKappa ?? null,
    checkerKappa: res.checkerKappa ?? null,
    reused: !!res.reused,
  };
}
