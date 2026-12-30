// Proof records: "rule proved" rests on a record of a real Lean run, never on a sentence.
// A record names the exact Lean source by kappa, the statements proved, the Lean version,
// the exit code and the axioms each statement depends on.
//
// Gap, stated exactly: the Lean proof is about the Lean function. The JavaScript that runs
// is a tested equivalent of that function, not a proved one.

import fs from "node:fs";
import path from "node:path";
import { contentKappa } from "./object.mjs";

export const PROOF_RECORD_SPEC = "uor/proof-record/1";
export const ALLOWED_AXIOMS = Object.freeze(["Classical.choice", "Quot.sound", "propext"]);

const cache = new Map();

// Returns { proved: boolean, reason, recordKappa, record }.
// proved is true only if every field checks out against the Lean source on disk.
export function verifyProofRecord(recordPath, repoRoot) {
  const key = recordPath + "|" + repoRoot;
  if (cache.has(key)) return cache.get(key);
  const res = verifyUncached(recordPath, repoRoot);
  cache.set(key, res);
  return res;
}

function fail(reason, recordKappa = null) {
  return { proved: false, reason, recordKappa, record: null };
}

function verifyUncached(recordPath, repoRoot) {
  let bytes;
  try {
    bytes = new Uint8Array(fs.readFileSync(recordPath));
  } catch {
    return fail("PROOF_RECORD_MISSING");
  }
  const recordKappa = contentKappa(bytes);
  const recordBytes = bytes;
  let rec;
  try {
    rec = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(bytes));
  } catch {
    return fail("PROOF_RECORD_NOT_JSON", recordKappa);
  }
  if (!rec || typeof rec !== "object" || Array.isArray(rec)) return fail("PROOF_RECORD_NOT_OBJECT", recordKappa);
  if (rec.spec !== PROOF_RECORD_SPEC) return fail("PROOF_RECORD_WRONG_SPEC", recordKappa);
  if (typeof rec.lean_source !== "string" || !rec.lean_source.endsWith(".lean")) return fail("PROOF_RECORD_NO_SOURCE", recordKappa);
  if (path.isAbsolute(rec.lean_source) || rec.lean_source.split(/[\\/]/).includes("..")) return fail("PROOF_RECORD_SOURCE_PATH", recordKappa);
  if (typeof rec.lean_source_kappa !== "string") return fail("PROOF_RECORD_NO_SOURCE_KAPPA", recordKappa);
  if (!Array.isArray(rec.statements) || rec.statements.length === 0 || !rec.statements.every(s => typeof s === "string")) {
    return fail("PROOF_RECORD_NO_STATEMENTS", recordKappa);
  }
  if (typeof rec.lean_version !== "string" || !/^\d+\.\d+\.\d+/.test(rec.lean_version)) return fail("PROOF_RECORD_NO_LEAN_VERSION", recordKappa);
  if (rec.exit_code !== 0) return fail("PROOF_RECORD_EXIT_NOT_ZERO", recordKappa);
  if (!rec.axioms || typeof rec.axioms !== "object") return fail("PROOF_RECORD_NO_AXIOMS", recordKappa);

  let src;
  try {
    src = fs.readFileSync(path.join(repoRoot, rec.lean_source), "utf8");
  } catch {
    return fail("PROOF_RECORD_SOURCE_MISSING", recordKappa);
  }
  if (contentKappa(src) !== rec.lean_source_kappa) return fail("PROOF_RECORD_SOURCE_KAPPA_MISMATCH", recordKappa);
  const code = src.replace(/\/-[\s\S]*?-\//g, "").replace(/--[^\n]*/g, "");
  if (/\bsorry\b|\bsorryAx\b|\bnative_decide\b/.test(code)) return fail("PROOF_RECORD_SOURCE_HAS_SORRY_OR_NATIVE_DECIDE", recordKappa);
  if (/^\s*(?:private\s+|protected\s+)?axiom\b/m.test(code)) return fail("PROOF_RECORD_SOURCE_DECLARES_AXIOM", recordKappa);

  for (const st of rec.statements) {
    const esc = st.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    if (!new RegExp("^(?:public\\s+|private\\s+|protected\\s+)?(?:theorem|lemma)\\s+" + esc + "\\b", "m").test(code)) {
      return fail("PROOF_RECORD_STATEMENT_NOT_IN_SOURCE:" + st, recordKappa);
    }
    const axs = rec.axioms[st];
    if (!Array.isArray(axs)) return fail("PROOF_RECORD_AXIOMS_NOT_RECORDED:" + st, recordKappa);
    for (const a of axs) {
      if (!ALLOWED_AXIOMS.includes(a)) return fail("PROOF_RECORD_DISALLOWED_AXIOM:" + a, recordKappa);
    }
  }
  return { proved: true, reason: "PROOF_RECORD_OK", recordKappa, recordBytes, record: rec };
}
