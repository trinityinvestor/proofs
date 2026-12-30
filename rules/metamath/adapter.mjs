// Metamath rule adapter (plain content claims, record evidence).
// Checks .mm files with Node.js: js/mm-loader.mjs turns the text into statements and
// calls js/mm-kernel.generated.js, which the LexLean compiler printed from the LexLean model.
// If the optional native Lean runner has been built, that binary is used instead.
//
// Checker identity: the kappa of the exact code that runs. For the Node.js path, the bytes of
// the adapter, the loader, the generated checker and every module they import. For the native
// path, the exact bytes of the binary.
//
// Label: "rule proved, runner tested" only with a valid proof record of a Lean run.
// The Lean proof checkDatabase_sound is about the Lean function over a list of statements.
// Reading the text and computing hashes are tested, not proved.

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { KIND, contentKappa } from "../../core/lib/object.mjs";
import { verifyProofRecord } from "../../core/lib/proof-record.mjs";
import { LABEL, RUNNER_KIND } from "../../core/lib/core.mjs";
import { moduleClosureBytes, binaryBytes } from "../../core/lib/checker-id.mjs";
import { checkMmFile } from "./js/mm-loader.mjs";

export const MM_RULE = "uor/rule/metamath_mm/1";
const RELEASE_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..", "..");
export const MM_PROOF_RECORD_PATH = path.join(RELEASE_ROOT, "rules", "metamath", "lean-host", "metamath.proof-record.json");
export const MM_PROOF_SOURCE = "rules/metamath/lean-host/MmSoundness.lean";
export const MM_PROOF_STATEMENTS = [
  "checkDatabase_sound",
  "checkTheorem_sound",
  "question_mark_normal_never_ok",
  "question_mark_compressed_never_ok",
  "varsHaveActiveFloat_sound",
  "stepStmt_essDecl_requires_active_float",
  "stepStmt_axiomDecl_requires_active_float",
  "stepStmt_provableDecl_requires_active_float",
];
export const MM_PROOF_DEPENDENCIES = [
  "rules/metamath/lean-host/UniversalKernel/MmKernel.lean",
  "rules/metamath/lean-host/LexLeanRuntime/Portable.lean",
  "rules/metamath/lean-host/Main.lean",
  "rules/metamath/lean-host/lakefile.toml",
  "rules/metamath/lean-host/lean-toolchain",
  "rules/metamath/mm-lexlean/src/MmKernel.lex.tex",
  "rules/metamath/js/mm-kernel.generated.js",
];

function isFile(p) {
  try { return fs.statSync(p).isFile(); } catch { return false; }
}

export function findMmRunner(repoRoot = RELEASE_ROOT, { forceNode = false } = {}) {
  if (forceNode) return null;
  const p = process.env.UOR_MM_RUNNER;
  if (p && isFile(p)) return path.resolve(p);
  const built = path.join(repoRoot || RELEASE_ROOT, "rules", "metamath", "lean-host", ".lake", "build", "bin",
    process.platform === "win32" ? "mm-runner.exe" : "mm-runner");
  return isFile(built) ? built : null;
}

export function metamathCheckerBytes(mmRunnerPath = null) {
  if (mmRunnerPath && fs.existsSync(mmRunnerPath)) return binaryBytes(mmRunnerPath);
  return moduleClosureBytes(import.meta.url);
}

export function metamathProofRecordStatus() {
  const pr = verifyProofRecord(MM_PROOF_RECORD_PATH, RELEASE_ROOT);
  const no = (reason) => ({ proved: false, reason, recordKappa: pr.recordKappa, record: null });
  if (!pr.proved) return no(pr.reason);
  const rec = pr.record;
  if (rec.lean_source !== MM_PROOF_SOURCE) return no("PROOF_RECORD_WRONG_SOURCE");
  for (const st of MM_PROOF_STATEMENTS) {
    if (!rec.statements.includes(st)) return no("PROOF_RECORD_STATEMENT_MISSING:" + st);
  }
  if (!rec.dependencies || typeof rec.dependencies !== "object" || Array.isArray(rec.dependencies)) {
    return no("PROOF_RECORD_NO_DEPENDENCIES");
  }
  for (const dep of MM_PROOF_DEPENDENCIES) {
    let bytes;
    try { bytes = new Uint8Array(fs.readFileSync(path.join(RELEASE_ROOT, dep))); }
    catch { return no("PROOF_RECORD_DEPENDENCY_MISSING:" + dep); }
    if (rec.dependencies[dep] !== contentKappa(bytes)) return no("PROOF_RECORD_DEPENDENCY_KAPPA_MISMATCH:" + dep);
  }
  return pr;
}

// The adapter checks one file. Refuse every include command outside comments, so that
// the verdict depends only on the bytes of the claim.
function hasInclude(bytes) {
  const buf = Buffer.isBuffer(bytes) ? bytes : Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (buf.indexOf("$[") < 0) return false;
  const ws = (c) => c === 9 || c === 10 || c === 12 || c === 13 || c === 32;
  let inComment = false;
  let i = 0;
  while (i < buf.length) {
    while (i < buf.length && ws(buf[i])) i++;
    const start = i;
    while (i < buf.length && !ws(buf[i])) i++;
    if (i - start !== 2 || buf[start] !== 36) continue;
    const c = buf[start + 1];
    if (inComment) {
      if (c === 41) inComment = false;
    } else if (c === 40) inComment = true;
    else if (c === 91) return true;
  }
  return false;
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
  const pr = metamathProofRecordStatus();
  const checkerBytes = metamathCheckerBytes(native ? mmRunnerPath : null);
  const nativeKappa = native ? contentKappa(checkerBytes) : null;
  return registry.register({
    name: MM_RULE,
    relationBytes: relBytes,
    checkerBytes,
    soundnessTheoremBytes: pr.proved ? pr.recordBytes : null,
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

      if (hasInclude(bytes)) return { accepted: false, undecided: true, reason: "MM_INCLUDE_NOT_SUPPORTED" };

      if (native) {
        return withTempMm(bytes, (mmPath) => {
          try {
            const current = contentKappa(new Uint8Array(fs.readFileSync(mmRunnerPath)));
            if (current !== nativeKappa) return { accepted: false, undecided: true, reason: "MM_RUNNER_CHANGED" };
            const expected = contentKappa(bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes));
            const out = execFileSync(mmRunnerPath, ["--check-db", mmPath, "--expect-kappa", expected], { encoding: "utf8" }).trim();
            const lines = out.split("\n");
            const f = lines[0].split("\t");
            if (lines.length !== 1) return { accepted: false, reason: "MM_RUNNER_REJECTED" };
            if (f[0] === "OK" && /^[1-9][0-9]*$/.test(f[1] || "") && f[5] === expected) return { accepted: true, reason: "MM_RUNNER_OK" };
            if (f[0] === "VALID_NO_THEOREMS" && f[5] === expected) return { accepted: false, undecided: true, reason: "MM_NO_THEOREMS" };
            return { accepted: false, reason: "MM_RUNNER_REJECTED" };
          } catch (e) {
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
