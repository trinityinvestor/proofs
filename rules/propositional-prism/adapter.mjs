// Propositional proof tool slot (uor/rule/prism_prop/1).
// SPDX-License-Identifier: Apache-2.0 OR MIT
import fs from "node:fs";
import path from "node:path";
import { KIND, contentKappa, kappaOfBytes } from "../../core/lib/object.mjs";
import { LABEL, RUNNER_KIND } from "../../core/lib/core.mjs";
import { moduleClosureBytes, combineCodeBytes } from "../../core/lib/checker-id.mjs";
import { readHolo, checkerObject, compileGuest } from "./holo-reader.mjs";

export const PRISM_RULE = "uor/rule/prism_prop/1";
const classicalRules = fs.existsSync(new URL("./rules-prop-classical.txt", import.meta.url))
  ? fs.readFileSync(new URL("./rules-prop-classical.txt", import.meta.url)) : null;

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

const undecided = (reason) => ({ accepted: false, undecided: true, reason });
const decoder = () => new TextDecoder("utf-8", { fatal: true });

export function registerPrismSlot(registry, { holoPath = null } = {}) {
  // Read the artifact once. Identity, checker record and execution use these same bytes.
  const artifact = holoPath && fs.existsSync(holoPath) ? new Uint8Array(fs.readFileSync(holoPath)) : null;
  let loaded = null;
  function load() {
    if (loaded) return loaded;
    const holo = readHolo(artifact, kappaOfBytes);
    loaded = { run: compileGuest(holo.guest), checker: checkerObject(holo.sources, holo.guest, kappaOfBytes) };
    return loaded;
  }
  return registry.register({
    name: PRISM_RULE,
    relationBytes: new TextEncoder().encode("relation prop_classical(claim, proof) := forall env, evalWff env claim = true"),
    checkerBytes: artifact
      ? combineCodeBytes([
        { name: "adapter-closure", bytes: moduleClosureBytes(import.meta.url) },
        { name: "proof-tool-artifact", bytes: artifact },
        { name: "classical-rules", bytes: classicalRules ?? new Uint8Array() },
      ])
      : moduleClosureBytes(import.meta.url),
    soundnessTheoremBytes: null,
    runnerKind: RUNNER_KIND.JS_TESTED,
    unprovedLabel: artifact ? LABEL.TESTED : LABEL.ASSUMED,
    inputKinds: [KIND.CONTENT],
    evidenceKind: KIND.RECORD,
    checkFn(resolvedInputs, outputBytes, evResolved) {
      if (!artifact) return undecided("PRISM_SLOT_EMPTY");
      if (resolvedInputs.length !== 1 || resolvedInputs[0].kind !== KIND.CONTENT) return undecided("PRISM_EXPECTED_ONE_CONTENT_INPUT");
      const input = resolvedInputs[0];
      if (contentKappa(input.bytes) !== input.kappa) return undecided("PRISM_CLAIM_KAPPA_MISMATCH");
      if (!evResolved || evResolved.kind !== KIND.RECORD || evResolved.obj.inputs.length !== 1 || evResolved.obj.inputs[0] !== input.kappa) {
        return undecided("PRISM_UNBOUND_EVIDENCE");
      }
      if (decoder().decode(outputBytes) !== "VALID") return undecided("PRISM_UNEXPECTED_OUTPUT");
      let claim, ev;
      try {
        claim = decoder().decode(input.bytes);
        ev = JSON.parse(decoder().decode(evResolved.obj.output));
      } catch {
        return undecided("PRISM_INVALID_INPUT");
      }
      if (!ev || typeof ev !== "object" || Array.isArray(ev)) return undecided("PRISM_INVALID_EVIDENCE");
      let loadedChecker;
      try { loadedChecker = load(); }
      catch (e) { return undecided("PRISM_LOAD_ERROR: " + e.message); }
      const { run, checker } = loadedChecker;
      try {
        let answer;
        if (ev.mode === "truth-table") {
          answer = run("plugin-truth " + claim);
        } else if (ev.mode === "derivation" && typeof ev.proof === "string") {
          const len = Buffer.byteLength(claim, "utf8");
          if (len > 99999) return undecided("PRISM_REQUEST_TOO_LARGE");
          answer = run("plugin-proof " + String(len).padStart(5, "0") + " " + claim + ev.proof);
        } else if (ev.mode === "wrapper" && typeof ev.proof === "string" && typeof ev.wrapper === "string" &&
                   typeof ev.claimKappa === "string" && typeof ev.proofKappa === "string") {
          if (!classicalRules) return undecided("PRISM_RULES_MISSING");
          const request = "ask --details --verifiable " + ev.wrapper + " --claim-kappa " + ev.claimKappa +
            " --proof-kappa " + ev.proofKappa + " --proof " + ev.proof + " --claim " + claim;
          if (run("is-wrapper " + request) !== "WRAPPER") return undecided("PRISM_INVALID_WRAPPER");
          const initial = run(request);
          const match = /\nClaim object: ([0-9a-f]*)\nProof input: derivation ([0-9a-f]*)\n/.exec(initial);
          const missing = "_".repeat(71);
          const fields = [
            match ? contentKappa(Buffer.from(match[1], "hex")) : missing,
            match ? contentKappa(Buffer.from(match[2], "hex")) : missing,
            checker.kappa,
            contentKappa(classicalRules),
          ];
          answer = run("finish-wrapper " + fields.join(" ") + " " + request);
          // Bind the wrapper result to the public claim as well.
          if (answer.startsWith("PROVEN\n")) {
            const publicClaim = run("plugin-truth " + claim);
            const a = /\nClaim object: ([0-9a-f]*)\n/.exec(answer);
            const b = /\nClaim object: ([0-9a-f]*)\n/.exec(publicClaim);
            if (!a || !b || contentKappa(Buffer.from(a[1], "hex")) !== contentKappa(Buffer.from(b[1], "hex"))) {
              return undecided("PRISM_WRAPPER_CLAIM_MISMATCH");
            }
          }
        } else {
          return undecided("PRISM_INVALID_EVIDENCE");
        }
        const lines = answer.split("\n");
        const verdict = lines[0];
        const explanation = lines.slice(1, lines.indexOf("Details") >= 0 ? lines.indexOf("Details") : lines.length).join(" ").trim();
        if (verdict === "PROVEN") return { accepted: true, reason: "PRISM_PROVEN: " + explanation };
        if (verdict === "REFUTED") return { accepted: false, refuted: true, reason: "PRISM_REFUTED: " + explanation };
        const detail = lines.filter((l) => l.startsWith("Refused: ")).join(" ");
        return undecided("PRISM_UNDECIDED: " + (explanation || "The checker did not settle this claim.") + (detail ? " " + detail : ""));
      } catch (e) {
        return undecided("PRISM_CHECK_ERROR: " + e.message);
      }
    },
  });
}

// Helper used by bin/proofs.mjs for inline text and JSON bundles.
export function prismEvidence(claimKappa, bundle, makeObject) {
  let ev;
  if (bundle.wrapper !== undefined) {
    ev = {
      mode: "wrapper",
      proof: bundle.proof,
      wrapper: typeof bundle.wrapper === "string" ? bundle.wrapper : JSON.stringify(bundle.wrapper),
      claimKappa: bundle.claimKappa,
      proofKappa: bundle.proofKappa,
    };
  } else if (bundle.proof !== undefined && bundle.proof !== null) {
    ev = { mode: "derivation", proof: bundle.proof };
  } else {
    ev = { mode: "truth-table" };
  }
  return makeObject("uor/obj/evidence/1", [claimKappa], JSON.stringify(ev));
}
