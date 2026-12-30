// Metamath rule adapter (plain content claims, record evidence).
// Checks .mm files with Node.js only: js/mm-loader.mjs turns the text into statements and
// calls js/mm-kernel.generated.js, which the LexLean compiler printed from the LexLean model.
// If UOR_MM_RUNNER names a native Lean runner, that binary is used instead.
//
// Checker identity: the kappa of the exact code that runs. For the Node.js path, the bytes of
// the adapter, the loader, the generated checker and every module they import. For the native
// path, the exact bytes of the binary.
//
// Label: "tested". The Lean proof checkDatabase_sound is about the Lean function over a list of
// statements. Turning the text file into that list is tested, not proved, and the generated
// JavaScript is a tested equivalent, so this rule does not claim "rule proved".

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { KIND } from "../../core/lib/object.mjs";
import { LABEL, RUNNER_KIND } from "../../core/lib/core.mjs";
import { moduleClosureBytes, binaryBytes, combineCodeBytes } from "../../core/lib/checker-id.mjs";
import { checkMmFile } from "./js/mm-loader.mjs";

export const MM_RULE = "uor/rule/metamath_mm/1";

export function findMmRunner(_repoRoot) {
  const p = process.env.UOR_MM_RUNNER;
  if (p && fs.existsSync(p)) return p;
  return null;
}

export function metamathCheckerBytes(mmRunnerPath = null) {
  if (mmRunnerPath && fs.existsSync(mmRunnerPath)) {
    return combineCodeBytes([
      { name: "adapter-closure", bytes: moduleClosureBytes(import.meta.url) },
      { name: "native-runner-binary", bytes: binaryBytes(mmRunnerPath) },
    ]);
  }
  return moduleClosureBytes(import.meta.url);
}

function withTempMm(bytes, fn) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "uor-mm-"));
  try {
    const mmPath = path.join(tmpDir, "check.mm");
    fs.writeFileSync(mmPath, bytes);
    return fn(mmPath);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function registerMetamathRule(registry, { mmRunnerPath = null } = {}) {
  const relBytes = new TextEncoder().encode(
    "relation metamath_valid_db(mm_bytes) := every $p theorem in mm_bytes has a valid Metamath derivation"
  );
  const native = !!(mmRunnerPath && fs.existsSync(mmRunnerPath));
  return registry.register({
    name: MM_RULE,
    relationBytes: relBytes,
    checkerBytes: metamathCheckerBytes(native ? mmRunnerPath : null),
    soundnessTheoremBytes: null,
    runnerKind: native ? RUNNER_KIND.NATIVE_TESTED : RUNNER_KIND.JS_TESTED,
    unprovedLabel: LABEL.TESTED,
    inputKinds: [KIND.CONTENT],
    evidenceKind: KIND.RECORD,
    checkFn(resolvedInputs, _outputBytes, evResolved) {
      if (resolvedInputs.length !== 1 || resolvedInputs[0].kind !== KIND.CONTENT) {
        return { accepted: false, reason: "EXPECTED_ONE_MM_CONTENT_INPUT" };
      }
      if (evResolved.kind !== KIND.RECORD || evResolved.obj.inputs.length !== 1 || evResolved.obj.inputs[0] !== resolvedInputs[0].kappa) {
        return { accepted: false, reason: "UNBOUND_MM_EVIDENCE" };
      }
      const bytes = evResolved.obj.output;
      // The evidence must be the same bytes as the claim.
      const claim = resolvedInputs[0].bytes;
      if (bytes.length !== claim.length) return { accepted: false, reason: "MM_EVIDENCE_DIFFERS_FROM_CLAIM" };
      for (let i = 0; i < bytes.length; i++) if (bytes[i] !== claim[i]) return { accepted: false, reason: "MM_EVIDENCE_DIFFERS_FROM_CLAIM" };

      if (native) {
        return withTempMm(bytes, (mmPath) => {
          try {
            const out = execFileSync(mmRunnerPath, ["--check-db", mmPath], { encoding: "utf8" }).trim();
            if (out.startsWith("OK\t")) return { accepted: true, reason: "MM_RUNNER_OK" };
            if (out.startsWith("VALID_NO_THEOREMS")) return { accepted: false, undecided: true, reason: "MM_NO_THEOREMS" };
            return { accepted: false, reason: "MM_RUNNER_REJECTED" };
          } catch {
            return { accepted: false, reason: "MM_RUNNER_REJECTED" };
          }
        });
      }
      return withTempMm(bytes, (mmPath) => {
        const r = checkMmFile(mmPath);
        if (r.status === "ok" && r.theorems > 0) return { accepted: true, reason: "MM_RUNNER_OK" };
        if (r.status === "ok") return { accepted: false, undecided: true, reason: "MM_NO_THEOREMS" };
        if (r.status === "rejected") return { accepted: false, reason: "MM_RUNNER_REJECTED" };
        return { accepted: false, undecided: true, reason: "MM_LOAD_ERROR" };
      });
    },
  });
}
