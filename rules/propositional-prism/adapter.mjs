// Propositional proof tool slot (uor/rule/prism_prop/1).
// Returns UNDECIDED until the proof-tool-prism.holo build is added.

import fs from "node:fs";
import path from "node:path";
import { KIND } from "../../core/lib/object.mjs";
import { LABEL, RUNNER_KIND } from "../../core/lib/core.mjs";
import { moduleClosureBytes, binaryBytes, combineCodeBytes } from "../../core/lib/checker-id.mjs";

export const PRISM_RULE = "uor/rule/prism_prop/1";

export function findPrismHolo(repoRoot) {
  const candidates = [
    process.env.UOR_PRISM_HOLO,
    path.join(repoRoot, "rules", "propositional-prism", "proof-tool-prism.holo"),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  return null;
}

export function registerPrismSlot(registry, { holoPath = null } = {}) {
  return registry.register({
    name: PRISM_RULE,
    relationBytes: new TextEncoder().encode("relation prop_classical(claim, proof) := forall env, evalWff env claim = true"),
    // Checker identity: the adapter module and everything it imports, plus the exact bytes
    // of the proof tool artifact when one is present. Never a description string.
    checkerBytes: holoPath && fs.existsSync(holoPath)
      ? combineCodeBytes([
        { name: "adapter-closure", bytes: moduleClosureBytes(import.meta.url) },
        { name: "proof-tool-artifact", bytes: binaryBytes(holoPath) },
      ])
      : moduleClosureBytes(import.meta.url),
    soundnessTheoremBytes: null,
    runnerKind: RUNNER_KIND.JS_TESTED,
    unprovedLabel: LABEL.ASSUMED,
    inputKinds: [KIND.CONTENT],
    evidenceKind: KIND.RECORD,
    checkFn() {
      return { accepted: false, undecided: true, reason: "PRISM_SLOT_EMPTY" };
    },
  });
}
