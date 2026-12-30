// DIMACS and LRAT extension of the existing CNF unsatisfiability rule.
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { KIND, contentKappa, makeObject } from "../../core/lib/object.mjs";
import { LABEL, RUNNER_KIND, check } from "../../core/lib/core.mjs";
import { moduleClosureList, combineCodeBytes } from "../../core/lib/checker-id.mjs";
import { LEAN_DIR, RUNNER, BUILD_RECORD, leanStatus, runLimited } from "./toolchain.mjs";

export const SAT_RULE = "uor/rule/cnf_cert/1";
export const MAX_FILE_BYTES = 16 * 1024 * 1024;
export const MAX_DIGITS = 20;
const RELATION = "relation cnf_unsat(dimacs_bytes) := the DIMACS CNF text in dimacs_bytes denotes an unsatisfiable formula";

export function plain(text) {
  return String(text).replace(/[-\u2010-\u2015\u2212]+/g, " ").replace(/\s+/g, " ").trim().slice(0, 600);
}

function undecided(reason) {
  return { accepted: false, undecided: true, reason: "SAT_RESULT: " + plain(reason) };
}

export function readInput(file) {
  const fd = fs.openSync(file, fs.constants.O_RDONLY | (fs.constants.O_NONBLOCK || 0));
  try {
    if (!fs.statSync(file).isFile() || !fs.fstatSync(fd).isFile()) throw new Error("not a regular file");
    const size = fs.fstatSync(fd).size;
    if (size > MAX_FILE_BYTES) throw new Error("input limit: file is larger than 16 MiB");
    const chunks = [];
    let total = 0;
    for (;;) {
      const buf = Buffer.allocUnsafe(Math.min(65536, MAX_FILE_BYTES + 1 - total));
      if (buf.length === 0) break;
      const n = fs.readSync(fd, buf, 0, buf.length, null);
      if (n === 0) break;
      chunks.push(Buffer.from(buf.subarray(0, n)));
      total += n;
    }
    if (total > MAX_FILE_BYTES) throw new Error("input limit: file is larger than 16 MiB");
    return new Uint8Array(Buffer.concat(chunks, total));
  } finally {
    fs.closeSync(fd);
  }
}

export function evidenceMode(ev, requested = "auto") {
  if (requested === "model") return "sat";
  if (requested === "proof") return "unsat";
  let i = 0;
  while (i < ev.length && [32, 10, 13, 9].includes(ev[i])) i++;
  return [115, 118, 45].includes(ev[i]) ? "sat" : "unsat";
}

export function inputLimit(bytes, proof = false) {
  if (bytes.length > MAX_FILE_BYTES) return "input limit: file is larger than 16 MiB";
  const binary = proof && bytes.length > 0 && (bytes[0] === 97 || bytes[0] === 100);
  let count = 0;
  for (let i = 0; i < bytes.length; i++) {
    const b = bytes[i];
    if (binary) {
      if ((b & 128) !== 0) {
        if (++count >= 5) return "input limit: binary LRAT number is longer than five bytes";
      } else count = 0;
    } else if (b >= 48 && b <= 57) {
      if (++count > MAX_DIGITS) return "input limit: a number has more than 20 digits";
    } else count = 0;
  }
  return null;
}

function capture() {
  const parts = [];
  const entry = fileURLToPath(import.meta.url);
  for (const rel of moduleClosureList(import.meta.url)) {
    parts.push({ name: "javascript/" + rel, bytes: new Uint8Array(fs.readFileSync(path.resolve(path.dirname(entry), rel))) });
  }
  let binary = null, source = null, buildRecord = null, problem = null;
  try {
    binary = new Uint8Array(fs.readFileSync(RUNNER));
    parts.push({ name: "native-runner-binary", bytes: binary });
    source = new Uint8Array(fs.readFileSync(path.join(LEAN_DIR, "LratRunner.lean")));
    buildRecord = new Uint8Array(fs.readFileSync(BUILD_RECORD));
    const build = JSON.parse(Buffer.from(buildRecord).toString("utf8"));
    if (build.lean !== "4.32.2" || build.source !== contentKappa(source) || build.binary !== contentKappa(binary)) {
      problem = "The SAT runner does not match its source or its build record. Run node rules/sat/build.mjs again.";
    }
  } catch {
    problem = "The SAT runner is not built or cannot be read. Run node rules/sat/build.mjs with Lean v4.32.2.";
  }
  const bytes = combineCodeBytes(parts);
  return { bytes, parts, binary, source, buildRecord, problem, kappa: contentKappa(bytes) };
}

function same(a, b) {
  return !!a && !!b && Buffer.from(a.buffer, a.byteOffset, a.byteLength).equals(Buffer.from(b.buffer, b.byteOffset, b.byteLength));
}

const sessions = new WeakMap();
const guardedRegistries = new WeakSet();

export function registerSatRule(registry, { mode = "auto" } = {}) {
  const initial = capture();
  let snapshotDir = null;
  let snapshot = null;

  function availability() {
    const lean = leanStatus();
    if (!lean.ok) return lean.reason;
    if (initial.problem) return initial.problem;
    try {
      // Exact byte comparison with the bytes hashed at registration.
      const currentParts = new Map(initial.parts.map(part => [part.name, part.bytes]));
      const entryPath = fileURLToPath(import.meta.url);
      const names = moduleClosureList(import.meta.url);
      let changed = names.length + 1 !== currentParts.size;
      for (const rel of names) {
        const bytes = new Uint8Array(fs.readFileSync(path.resolve(path.dirname(entryPath), rel)));
        if (!same(bytes, currentParts.get('javascript/' + rel))) changed = true;
      }
      if (!same(new Uint8Array(fs.readFileSync(RUNNER)), initial.binary)) changed = true;
      if (!same(new Uint8Array(fs.readFileSync(path.join(LEAN_DIR, 'LratRunner.lean'))), initial.source)) changed = true;
      if (!same(new Uint8Array(fs.readFileSync(BUILD_RECORD)), initial.buildRecord)) changed = true;
      if (changed) return 'The SAT checker code changed after it was loaded. Run the command again.';
    } catch {
      return 'The SAT checker code cannot be read.';
    }
    return null;
  }

  function runnerPath() {
    if (!snapshot) {
      snapshotDir = fs.mkdtempSync(path.join(os.tmpdir(), "uor-sat-runner-"));
      snapshot = path.join(snapshotDir, process.platform === "win32" ? "lrat-runner.exe" : "lrat-runner");
      fs.writeFileSync(snapshot, initial.binary, { mode: 0o700 });
      const dir = snapshotDir;
      process.once("exit", () => fs.rmSync(dir, { recursive: true, force: true }));
    }
    return snapshot;
  }

  const entry = registry.register({
    name: SAT_RULE,
    relationBytes: new TextEncoder().encode(RELATION),
    checkerBytes: initial.bytes,
    soundnessTheoremBytes: null,
    runnerKind: RUNNER_KIND.NATIVE_TESTED,
    unprovedLabel: LABEL.TESTED,
    inputKinds: [KIND.CONTENT],
    evidenceKind: KIND.CONTENT,
    checkFn(inputs, output, evidence) {
      if (inputs.length !== 1 || inputs[0].kind !== KIND.CONTENT) return undecided("Expected one DIMACS claim.");
      if (!evidence || evidence.kind !== KIND.CONTENT) return undecided("Expected an LRAT proof or a model as plain content.");
      if (new TextDecoder().decode(output) !== "UNSAT") return undecided("Expected a claim that the formula is unsatisfiable.");
      const claim = new Uint8Array(inputs[0].bytes);
      const ev = new Uint8Array(evidence.bytes);
      if (contentKappa(claim) !== inputs[0].kappa || contentKappa(ev) !== evidence.kappa) {
        return undecided("The claim or proof bytes changed and no longer match their addresses.");
      }
      const selected = evidenceMode(ev, mode);
      const claimLimit = inputLimit(claim);
      if (claimLimit) return undecided("Claim " + claimLimit + ".");
      const evLimit = inputLimit(ev, selected === "unsat");
      if (evLimit) return undecided((selected === "sat" ? "Model " : "Proof ") + evLimit + ".");
      const unavailable = availability();
      if (unavailable) return undecided(unavailable);

      let dir;
      try {
        const runner = runnerPath();
        if (!same(new Uint8Array(fs.readFileSync(runner)), initial.binary)) {
          return undecided("The running SAT checker does not match its registered address.");
        }
        dir = fs.mkdtempSync(path.join(os.tmpdir(), "uor-sat-input-"));
        const c = path.join(dir, "claim.cnf");
        const e = path.join(dir, "evidence");
        fs.writeFileSync(c, claim, { mode: 0o600 });
        fs.writeFileSync(e, ev, { mode: 0o600 });
        const r = runLimited(runner, [selected, c, e], { timeout: 60000 });
        if (r.error) {
          return undecided(r.error.code === "ETIMEDOUT" ? "The SAT checker exceeded its time limit." : r.error.code === "EMEMLIMIT" ? "The SAT checker exceeded its resident memory limit." : "The SAT checker could not run.");
        }
        if (r.status !== 0) return undecided("The SAT checker stopped without an answer.");
        const line = (r.stdout || "").trim();
        if (selected === "unsat" && line === "PROVEN") {
          return { accepted: true, reason: "SAT_RESULT: The DIMACS formula is unsatisfiable. Lean accepted the LRAT proof." };
        }
        if (selected === "sat" && line === "REFUTED") {
          return { accepted: false, refuted: true, reason: "SAT_RESULT: The model satisfies every clause, so the DIMACS formula is satisfiable." };
        }
        if (line.startsWith("UNDECIDED ")) return undecided(line.slice("UNDECIDED ".length));
        return undecided("The SAT checker returned an unexpected answer.");
      } catch {
        return undecided("The SAT checker could not read or prepare its input.");
      } finally {
        if (dir) fs.rmSync(dir, { recursive: true, force: true });
      }
    },
  });
  sessions.set(entry, { availability, initial });
  // Also protect callers that invoke the core directly with saved results.
  if (!guardedRegistries.has(registry)) {
    const original = registry.recheckRuleBytes;
    registry.recheckRuleBytes = function (reg) {
      if (!original.call(this, reg)) return false;
      const session = sessions.get(reg);
      return !session || session.availability() === null;
    };
    guardedRegistries.add(registry);
  }
  return entry;
}

function localFailure(reason, claimKappa = null) {
  return {
    verdict: "UNDECIDED", label: LABEL.TESTED, reason: "SAT_RESULT: " + plain(reason),
    claimKappa, recordKappa: null, evidenceKappa: null, reused: false,
  };
}

function readProblem(e) {
  if (e && typeof e.message === "string" && e.message.startsWith("input limit:")) return e.message;
  return null;
}

// Rehash the current claim and evidence before consulting the core or its saved answers.
export function checkSat({ registry, store, reuseStore = null, claimBytes, evidenceBytes, reread = null }) {
  const entry = registry.get(SAT_RULE);
  const session = entry && sessions.get(entry);
  if (!session) return localFailure("The SAT rule is not registered.");
  if (!(claimBytes instanceof Uint8Array)) return localFailure("The claim must be bytes.");
  let claim = new Uint8Array(claimBytes);
  let ev = evidenceBytes == null ? null : new Uint8Array(evidenceBytes);
  const claimK = contentKappa(claim);
  const evK = ev ? contentKappa(ev) : null;
  if (reread) {
    try {
      const current = reread();
      if (contentKappa(current.claim) !== claimK || (current.evidence == null ? null : contentKappa(current.evidence)) !== evK) {
        return localFailure("The claim or proof file changed while it was being checked.", claimK);
      }
      claim = current.claim;
      ev = current.evidence;
    } catch (e) {
      return localFailure(readProblem(e) || "Could not read the claim or proof file again.", claimK);
    }
  }
  const cl = inputLimit(claim);
  if (cl) return localFailure("Claim " + cl + ".", claimK);
  try {
    store.putContent(claim);
    if (ev) store.putContent(ev);
  } catch {
    return localFailure("Stored claim or proof bytes do not match their addresses.", claimK);
  }
  const record = makeObject(SAT_RULE, [claimK], "UNSAT");
  const unavailable = session.availability();
  if (unavailable) return localFailure(unavailable, claimK);
  if (!ev) return localFailure("No LRAT proof or model was supplied.", claimK);

  // The core checks every stored input on each read. Also verify current runner identity
  // before the core can return a saved answer.
  const guarded = {
    get: name => registry.get(name),
    kappa: () => registry.kappa(),
    recheckRuleBytes: reg => registry.recheckRuleBytes(reg) && session.availability() === null,
  };
  const evidence = ev ? { kind: KIND.CONTENT, kappa: evK } : null;
  const res = check({ registry: guarded, store, reuseStore, record, evidence });
  return { ...res, claimKappa: claimK };
}
