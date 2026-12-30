// One small checker core: check(rule, inputs, output, evidence) -> ACCEPTED | REFUSED | UNDECIDED | REFUTED
// Zero external dependencies. Byte format: one address rule:
//   - Content (claims, proofs, files, chunks, rule/checker/theorem sources) is addressed by plain BLAKE3(bytes).
//   - Records { rule, inputs, output } name content/records by kappa; record kappa = BLAKE3(encodeObject(record)).
//   - Readers ALWAYS state expected kind (KIND.CONTENT or KIND.RECORD). Bytes are never treated as a record
//     just because they happen to parse as one.

import { blake3Hex } from "./blake3.mjs";
import {
  KIND, assertExpectedKind, contentKappa,
  makeObject, encodeObject, decodeObject, kappaOf, kappaOfBytes, parseKappaStrict,
} from "./object.mjs";

export { KIND };

export const VERDICT = Object.freeze({
  ACCEPTED: "ACCEPTED",
  REFUSED: "REFUSED",
  UNDECIDED: "UNDECIDED",
  REFUTED: "REFUTED",
});

export const LABEL = Object.freeze({
  PROVED: "proved",
  RULE_PROVED_RUNNER_TESTED: "rule proved, runner tested",
  TESTED: "tested",
  ASSUMED: "assumed",
});

export const RUNNER_KIND = Object.freeze({
  JS_TESTED: "js_tested",
  NATIVE_TESTED: "native_tested",
  PROVED_ARTIFACT: "proved_artifact",
});

// Write-once content-addressed store with strict KIND separation.
// - contentByKappa stores plain content bytes (never decoded as a record).
// - recordByKappa stores canonical uor/obj/1 records (verified by decodeObject + reencode).
// - getVerified(k, expect) REQUIRES expect === KIND.CONTENT or KIND.RECORD.
//   A record stored via putRecord is NEVER returned for expect === KIND.CONTENT.
//   Content stored via putContent is NEVER returned for expect === KIND.RECORD,
//   even if those content bytes start with "UOR\x01" and parse as a valid record.
export class ObjectStore {
  constructor() {
    this.contentByKappa = new Map();
    this.recordByKappa = new Map();
  }

  _putWriteOnce(map, k, bytes) {
    const existing = map.get(k);
    if (existing !== undefined) {
      if (existing.length !== bytes.length) throw new Error("WRITE_ONCE_CONFLICT");
      for (let i = 0; i < bytes.length; i++) {
        if (existing[i] !== bytes[i]) throw new Error("WRITE_ONCE_CONFLICT");
      }
      return k;
    }
    map.set(k, new Uint8Array(bytes));
    return k;
  }

  putContent(bytes) {
    const u8 = bytes instanceof Uint8Array ? bytes : new TextEncoder().encode(String(bytes));
    const k = kappaOfBytes(u8);
    return this._putWriteOnce(this.contentByKappa, k, u8);
  }

  putRecord(obj) {
    const bytes = encodeObject(obj);
    const k = kappaOfBytes(bytes);
    return this._putWriteOnce(this.recordByKappa, k, bytes);
  }

  putRecordBytes(bytes) {
    if (!(bytes instanceof Uint8Array)) throw new Error("EXPECTED_UINT8ARRAY");
    decodeObject(bytes); // refuse any non-canonical encoding + decode-then-reencode check
    const k = kappaOfBytes(bytes);
    return this._putWriteOnce(this.recordByKappa, k, bytes);
  }

  getVerified(k, expect) {
    assertExpectedKind(expect);
    parseKappaStrict(k);
    if (expect === KIND.CONTENT) {
      const bytes = this.contentByKappa.get(k);
      if (!bytes) return null;
      if (kappaOfBytes(bytes) !== k) return null; // tampered bytes refused
      return { kind: KIND.CONTENT, kappa: k, bytes };
    }
    // expect === KIND.RECORD
    const bytes = this.recordByKappa.get(k);
    if (!bytes) return null;
    if (kappaOfBytes(bytes) !== k) return null; // tampered bytes refused
    try {
      const obj = decodeObject(bytes);
      return { kind: KIND.RECORD, kappa: k, bytes, obj };
    } catch {
      return null;
    }
  }
}

// Explicit caller-chosen rule registry.
// Under the one address rule, relation, checker, soundness theorem, and runner proof bytes are addressed
// by their plain contentKappa(bytes). The rule record itself is a uor/obj/rule/1 record naming them.
export class RuleRegistry {
  constructor() {
    this.rules = new Map();
    this._registryKappa = null;
  }
  register({
    name,
    relationBytes,
    checkerBytes,
    soundnessTheoremBytes = null,
    runnerKind = RUNNER_KIND.JS_TESTED,
    runnerProofBytes = null,
    unprovedLabel = LABEL.TESTED,
    inputKinds = null,
    defaultInputKind = KIND.CONTENT,
    evidenceKind = KIND.CONTENT,
    checkFn,
  }) {
    if (typeof name !== "string" || !/^[a-z0-9/._]{1,256}$/.test(name)) {
      throw new Error("INVALID_RULE_NAME");
    }
    if (typeof checkFn !== "function") throw new Error("INVALID_CHECK_FN");
    assertExpectedKind(defaultInputKind);
    assertExpectedKind(evidenceKind);
    if (inputKinds !== null) {
      if (!Array.isArray(inputKinds)) throw new Error("INVALID_INPUT_KINDS");
      for (const ik of inputKinds) assertExpectedKind(ik);
    }

    const relationKappa = contentKappa(relationBytes);
    const checkerKappa = contentKappa(checkerBytes);
    let soundnessTheoremKappa = null;
    if (soundnessTheoremBytes !== null && soundnessTheoremBytes !== undefined) {
      soundnessTheoremKappa = contentKappa(soundnessTheoremBytes);
    }
    if (unprovedLabel !== LABEL.TESTED && unprovedLabel !== LABEL.ASSUMED) {
      throw new Error("INVALID_UNPROVED_LABEL");
    }
    if (
      runnerKind !== RUNNER_KIND.JS_TESTED &&
      runnerKind !== RUNNER_KIND.NATIVE_TESTED &&
      runnerKind !== RUNNER_KIND.PROVED_ARTIFACT
    ) {
      throw new Error("INVALID_RUNNER_KIND");
    }
    let runnerProofKappa = null;
    if (runnerKind === RUNNER_KIND.PROVED_ARTIFACT) {
      if (runnerProofBytes === null || runnerProofBytes === undefined) {
        throw new Error("MISSING_RUNNER_PROOF_KAPPA");
      }
      runnerProofKappa = contentKappa(runnerProofBytes);
    }
    // Rule record binds plain content kappas of relation + checker + optional soundness theorem + optional runner proof.
    const ruleContentInputs = [relationKappa, checkerKappa];
    if (soundnessTheoremKappa) ruleContentInputs.push(soundnessTheoremKappa);
    if (runnerProofKappa) ruleContentInputs.push(runnerProofKappa);
    const ruleContentKappa = kappaOf(makeObject("uor/obj/rule/1", ruleContentInputs, name));

    const asBytes = (b) => (b instanceof Uint8Array ? new Uint8Array(b) : new TextEncoder().encode(String(b)));
    this.rules.set(name, {
      name,
      _bytes: {
        relation: asBytes(relationBytes),
        checker: asBytes(checkerBytes),
        soundness: soundnessTheoremKappa ? asBytes(soundnessTheoremBytes) : null,
      },
      ruleContentKappa,
      relationKappa,
      checkerKappa,
      soundnessTheoremKappa,
      runnerKind,
      runnerProofKappa,
      unprovedLabel,
      inputKinds,
      defaultInputKind,
      evidenceKind,
      checkFn,
    });
    this._registryKappa = null;
    return this.rules.get(name);
  }
  get(name) {
    return this.rules.get(name) ?? null;
  }
  // Rehash the rule, checker and soundness record bytes kept at registration.
  recheckRuleBytes(entry) {
    const b = entry._bytes;
    if (!b) return false;
    if (contentKappa(b.relation) !== entry.relationKappa) return false;
    if (contentKappa(b.checker) !== entry.checkerKappa) return false;
    if (entry.soundnessTheoremKappa && contentKappa(b.soundness) !== entry.soundnessTheoremKappa) return false;
    return true;
  }
  kappa() {
    if (this._registryKappa) return this._registryKappa;
    const names = [...this.rules.keys()].sort();
    const parts = [];
    const inputs = [];
    for (const n of names) {
      const r = this.rules.get(n);
      inputs.push(r.ruleContentKappa);
      parts.push(n + ":" + (r.soundnessTheoremKappa ? "proved" : r.unprovedLabel));
    }
    this._registryKappa = kappaOf(makeObject("uor/obj/registry/1", inputs, parts.join("\n")));
    return this._registryKappa;
  }
}

// Local device-bound reuse store.
// Protected by a per-device random secret MAC (keyed BLAKE3) so planted, damaged, or foreign entries never hit.
export class ReuseStore {
  constructor(deviceSecretBytes = null) {
    if (deviceSecretBytes) {
      this.secret = new Uint8Array(deviceSecretBytes);
    } else {
      this.secret = new Uint8Array(32);
      crypto.getRandomValues(this.secret);
    }
    this.map = new Map();
    this.enabled = true;
    // Entries this instance saved itself. Entries loaded from a file are never in this set
    // unless they carry a valid MAC under this machine's secret (see loadOwn).
    this.own = new Set();
    // Exact bytes behind each saved answer, kept so they can be rehashed before reuse.
    this.bound = new Map();
  }

  static computeKey(recordKappa, ruleContentKappa, checkerKappa, registryKappa) {
    return kappaOf(makeObject("uor/reuse/key/1", [recordKappa, ruleContentKappa, checkerKappa, registryKappa], new Uint8Array(0)));
  }

  _mac(reuseKey, verdict, label, evidenceKappa) {
    const payload = new TextEncoder().encode(reuseKey + "|" + verdict + "|" + label + "|" + evidenceKappa);
    const combined = new Uint8Array(this.secret.length + payload.length);
    combined.set(this.secret, 0);
    combined.set(payload, this.secret.length);
    return "blake3:" + blake3Hex(combined);
  }

  put(reuseKey, verdict, label, evidenceKappa, boundBytes = null) {
    if (!this.enabled) return;
    const mac = this._mac(reuseKey, verdict, label, evidenceKappa);
    this.map.set(reuseKey, { reuseKey, verdict, label, evidenceKappa, mac });
    this.own.add(reuseKey);
    if (boundBytes) this.bound.set(reuseKey, boundBytes);
  }

  // Load entries saved earlier by this machine. An entry is accepted only if its MAC
  // verifies under this machine's secret. Anything else is a hint and is dropped.
  loadOwn(entries) {
    let loaded = 0, dropped = 0;
    if (!entries || typeof entries !== "object") return { loaded, dropped };
    for (const [k, v] of Object.entries(entries)) {
      if (!v || typeof v !== "object" || v.reuseKey !== k) { dropped++; continue; }
      const mac = this._mac(k, v.verdict, v.label, v.evidenceKappa);
      if (v.mac !== mac) { dropped++; continue; }
      this.map.set(k, { reuseKey: k, verdict: v.verdict, label: v.label, evidenceKappa: v.evidenceKappa, mac });
      this.own.add(k);
      loaded++;
    }
    return { loaded, dropped };
  }

  // Entries to persist. Only entries this machine vouches for.
  exportOwn() {
    const out = {};
    for (const [k, v] of this.map.entries()) if (this.own.has(k)) out[k] = v;
    return out;
  }

  get(reuseKey) {
    if (!this.enabled) return null;
    const entry = this.map.get(reuseKey);
    if (!entry || typeof entry !== "object") return null;
    if (!this.own.has(reuseKey)) return null; // planted or foreign entry: a hint only
    if (entry.reuseKey !== reuseKey) return null;
    if (
      entry.verdict !== VERDICT.ACCEPTED &&
      entry.verdict !== VERDICT.REFUSED &&
      entry.verdict !== VERDICT.UNDECIDED &&
      entry.verdict !== VERDICT.REFUTED
    ) return null;
    if (
      entry.label !== LABEL.PROVED &&
      entry.label !== LABEL.RULE_PROVED_RUNNER_TESTED &&
      entry.label !== LABEL.TESTED &&
      entry.label !== LABEL.ASSUMED
    ) return null;
    if (typeof entry.evidenceKappa !== "string" || !/^blake3:[0-9a-f]{64}$/.test(entry.evidenceKappa)) {
      return null;
    }
    if (entry.mac !== this._mac(reuseKey, entry.verdict, entry.label, entry.evidenceKappa)) {
      return null; // planted, damaged, or foreign entry rejected
    }
    return entry;
  }
}

// Helper to detect a plain { rule, inputs, output } record object.
function isRecordObjectShape(x) {
  if (!x || typeof x !== "object" || Array.isArray(x) || x instanceof Uint8Array) return false;
  const keys = Object.keys(x);
  return keys.length === 3 && keys[0] === "rule" && keys[1] === "inputs" && keys[2] === "output";
}

function bytesEqual(a, b) {
  if (!(a instanceof Uint8Array) || !(b instanceof Uint8Array) || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// Before a saved answer is reused: rehash the record, every claim input, the evidence,
// and the rule, checker and relation bytes. Any mismatch means the saved answer is not used.
function savedBytesStillMatch(reuseStore, reuseKey, recordBytes, resolvedInputs, evResolved, registry, regEntry) {
  try {
    if (kappaOfBytes(recordBytes) === null) return false;
    decodeObject(recordBytes);
    for (const x of resolvedInputs) {
      if (kappaOfBytes(x.bytes) !== x.kappa) return false;
    }
    if (!evResolved || kappaOfBytes(evResolved.bytes) !== evResolved.kappa) return false;
    if (typeof registry.recheckRuleBytes === "function" && !registry.recheckRuleBytes(regEntry)) return false;
    const b = reuseStore.bound && reuseStore.bound.get(reuseKey);
    if (b) {
      if (!bytesEqual(b.record, recordBytes)) return false;
      if (b.inputs.length !== resolvedInputs.length) return false;
      for (let i = 0; i < b.inputs.length; i++) {
        if (b.inputs[i].kappa !== resolvedInputs[i].kappa || !bytesEqual(b.inputs[i].bytes, resolvedInputs[i].bytes)) return false;
      }
      if (b.evidence.kappa !== evResolved.kappa || !bytesEqual(b.evidence.bytes, evResolved.bytes)) return false;
    }
    return true;
  } catch {
    return false;
  }
}

// THE ONE OPERATION: check(rule, inputs, output, evidence)
// Enforces strict KIND separation on record, inputs, and evidence.
export function check({
  registry, store, reuseStore = null, record, evidence,
  inputKinds = null, evidenceKind = null,
}) {
  // 1. Record MUST be a record (refuse content offered as a record).
  let recordObj, recordBytes, recordKappa;
  try {
    if (record && typeof record === "object" && !(record instanceof Uint8Array) && "kind" in record) {
      if (record.kind !== KIND.RECORD) {
        return {
          verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
          reason: "WRONG_EXPECTED_KIND:CONTENT_OFFERED_AS_RECORD",
          recordKappa: null, evidenceKappa: null, ruleContentKappa: null,
        };
      }
      if (record.bytes instanceof Uint8Array) {
        recordObj = decodeObject(record.bytes);
        recordBytes = record.bytes;
      } else if (record.obj) {
        recordBytes = encodeObject(record.obj);
        recordObj = decodeObject(recordBytes);
      } else {
        throw new Error("EMPTY_RECORD_WRAPPER");
      }
      recordKappa = kappaOfBytes(recordBytes);
    } else if (record instanceof Uint8Array) {
      recordObj = decodeObject(record);
      recordBytes = record;
      recordKappa = kappaOfBytes(recordBytes);
    } else {
      recordBytes = encodeObject(record);
      recordObj = decodeObject(recordBytes);
      recordKappa = kappaOfBytes(recordBytes);
    }
  } catch (e) {
    return {
      verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
      reason: "NON_CANONICAL_RECORD:" + e.message,
      recordKappa: null, evidenceKappa: null, ruleContentKappa: null,
    };
  }

  const regEntry = registry.get(recordObj.rule);
  if (!regEntry) {
    return {
      verdict: VERDICT.UNDECIDED, label: LABEL.ASSUMED, reused: false,
      reason: "UNKNOWN_RULE",
      recordKappa, evidenceKappa: null, ruleContentKappa: null,
    };
  }

  // 2. Resolve evidence strictly according to expected evidenceKind.
  const evExpectedKind = evidenceKind ?? regEntry.evidenceKind ?? KIND.CONTENT;
  try {
    assertExpectedKind(evExpectedKind);
  } catch {
    return {
      verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
      reason: "INVALID_EXPECTED_EVIDENCE_KIND",
      recordKappa, evidenceKappa: null, ruleContentKappa: regEntry.ruleContentKappa,
    };
  }

  let evResolved = null;
  let evKappa = null;
  if (evidence !== null && evidence !== undefined) {
    try {
      if (evidence && typeof evidence === "object" && !(evidence instanceof Uint8Array) && "kind" in evidence) {
        if (evidence.kind !== evExpectedKind) {
          return {
            verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
            reason: "WRONG_EXPECTED_KIND:EVIDENCE_" + evidence.kind + "_EXPECTED_" + evExpectedKind,
            recordKappa, evidenceKappa: null, ruleContentKappa: regEntry.ruleContentKappa,
          };
        }
        if (evExpectedKind === KIND.CONTENT) {
          if (evidence.kappa && !evidence.bytes) {
            const found = store.getVerified(evidence.kappa, KIND.CONTENT);
            if (!found) throw new Error("MISSING_OR_WRONG_KIND_EVIDENCE");
            evResolved = found;
            evKappa = found.kappa;
          } else {
            const u8 = evidence.bytes instanceof Uint8Array
              ? evidence.bytes
              : new TextEncoder().encode(String(evidence.bytes));
            evKappa = kappaOfBytes(u8);
            evResolved = { kind: KIND.CONTENT, kappa: evKappa, bytes: u8 };
          }
        } else {
          // KIND.RECORD
          if (evidence.kappa && !evidence.bytes && !evidence.obj) {
            const found = store.getVerified(evidence.kappa, KIND.RECORD);
            if (!found) throw new Error("MISSING_OR_WRONG_KIND_EVIDENCE");
            evResolved = found;
            evKappa = found.kappa;
          } else if (evidence.bytes instanceof Uint8Array) {
            const obj = decodeObject(evidence.bytes);
            evKappa = kappaOfBytes(evidence.bytes);
            evResolved = { kind: KIND.RECORD, kappa: evKappa, bytes: evidence.bytes, obj };
          } else {
            const eb = encodeObject(evidence.obj);
            const obj = decodeObject(eb);
            evKappa = kappaOfBytes(eb);
            evResolved = { kind: KIND.RECORD, kappa: evKappa, bytes: eb, obj };
          }
        }
      } else if (evExpectedKind === KIND.CONTENT) {
        // Record object offered where content is expected -> REFUSED!
        if (isRecordObjectShape(evidence)) {
          return {
            verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
            reason: "WRONG_EXPECTED_KIND:RECORD_OFFERED_AS_CONTENT",
            recordKappa, evidenceKappa: null, ruleContentKappa: regEntry.ruleContentKappa,
          };
        }
        if (!(evidence instanceof Uint8Array)) {
          throw new Error("EXPECTED_CONTENT_BYTES");
        }
        // Plain content bytes: NEVER parsed as a record even if they start with UOR\x01.
        evKappa = kappaOfBytes(evidence);
        evResolved = { kind: KIND.CONTENT, kappa: evKappa, bytes: evidence };
      } else {
        // evExpectedKind === KIND.RECORD
        if (evidence instanceof Uint8Array) {
          const obj = decodeObject(evidence);
          evKappa = kappaOfBytes(evidence);
          evResolved = { kind: KIND.RECORD, kappa: evKappa, bytes: evidence, obj };
        } else if (isRecordObjectShape(evidence)) {
          const eb = encodeObject(evidence);
          const obj = decodeObject(eb);
          evKappa = kappaOfBytes(eb);
          evResolved = { kind: KIND.RECORD, kappa: evKappa, bytes: eb, obj };
        } else {
          throw new Error("EXPECTED_RECORD_EVIDENCE");
        }
      }
    } catch (e) {
      return {
        verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
        reason: "NON_CANONICAL_EVIDENCE:" + e.message,
        recordKappa, evidenceKappa: null, ruleContentKappa: regEntry.ruleContentKappa,
      };
    }
  }

  // 3. Resolve every input with its explicit expected kind.
  const resolvedInputs = [];
  for (let i = 0; i < recordObj.inputs.length; i++) {
    const inpK = recordObj.inputs[i];
    const expKind = (inputKinds && inputKinds[i])
      || (regEntry.inputKinds && regEntry.inputKinds[i])
      || regEntry.defaultInputKind
      || KIND.CONTENT;
    try {
      assertExpectedKind(expKind);
    } catch {
      return {
        verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
        reason: "INVALID_EXPECTED_INPUT_KIND",
        recordKappa, evidenceKappa: evKappa, ruleContentKappa: regEntry.ruleContentKappa,
      };
    }
    const found = store.getVerified(inpK, expKind);
    if (!found) {
      return {
        verdict: VERDICT.REFUSED, label: LABEL.TESTED, reused: false,
        reason: "MISSING_OR_WRONG_KIND_INPUT",
        recordKappa, evidenceKappa: evKappa, ruleContentKappa: regEntry.ruleContentKappa,
      };
    }
    resolvedInputs.push(found);
  }

  const regKappa = registry.kappa();
  const reuseKey = ReuseStore.computeKey(recordKappa, regEntry.ruleContentKappa, regEntry.checkerKappa, regKappa);
  const ruleProved = regEntry.soundnessTheoremKappa !== null;
  const runnerProved = regEntry.runnerKind === RUNNER_KIND.PROVED_ARTIFACT && regEntry.runnerProofKappa !== null;
  if (reuseStore && evKappa) {
    const hit = reuseStore.get(reuseKey);
    if (hit && hit.evidenceKappa === evKappa && savedBytesStillMatch(reuseStore, reuseKey, recordBytes, resolvedInputs, evResolved, registry, regEntry)) {
      return {
        verdict: hit.verdict, label: hit.label, reused: true, reuseKey,
        ruleProved, runnerProved, runnerKind: regEntry.runnerKind,
        reason: "REUSED_LOCAL_VERDICT",
        recordKappa, evidenceKappa: hit.evidenceKappa,
        ruleContentKappa: regEntry.ruleContentKappa,
        checkerKappa: regEntry.checkerKappa,
        relationKappa: regEntry.relationKappa,
        soundnessTheoremKappa: regEntry.soundnessTheoremKappa,
        runnerProofKappa: regEntry.runnerProofKappa,
        registryKappa: regKappa,
      };
    }
  }

  if (!evResolved) {
    return {
      verdict: VERDICT.UNDECIDED, label: LABEL.ASSUMED, reused: false, reuseKey,
      reason: "MISSING_EVIDENCE",
      recordKappa, evidenceKappa: null,
      ruleContentKappa: regEntry.ruleContentKappa,
      checkerKappa: regEntry.checkerKappa,
      relationKappa: regEntry.relationKappa,
      soundnessTheoremKappa: regEntry.soundnessTheoremKappa,
      registryKappa: regKappa,
    };
  }

  let res;
  try {
    res = regEntry.checkFn(resolvedInputs, recordObj.output, evResolved, {
      recordKappa, evidenceKappa: evKappa, ruleName: regEntry.name,
    });
  } catch (e) {
    return {
      verdict: VERDICT.UNDECIDED, label: LABEL.ASSUMED, reused: false, reuseKey,
      reason: "CHECKER_ERROR:" + e.message,
      recordKappa, evidenceKappa: evKappa,
      ruleContentKappa: regEntry.ruleContentKappa,
      checkerKappa: regEntry.checkerKappa,
      relationKappa: regEntry.relationKappa,
      soundnessTheoremKappa: regEntry.soundnessTheoremKappa,
      registryKappa: regKappa,
    };
  }

  // Honesty rule: plain "proved" ONLY when BOTH the rule theorem AND the executing runner are proved.
  const positiveLabel = (ruleProved && runnerProved)
    ? LABEL.PROVED
    : (ruleProved ? LABEL.RULE_PROVED_RUNNER_TESTED : regEntry.unprovedLabel);
  let verdict, label;
  if (res && res.accepted === true) {
    verdict = VERDICT.ACCEPTED;
    label = positiveLabel;
  } else if (res && res.refuted === true) {
    verdict = VERDICT.REFUTED;
    label = positiveLabel;
  } else {
    verdict = res && res.undecided === true ? VERDICT.UNDECIDED : VERDICT.REFUSED;
    label = LABEL.TESTED;
  }

  if (reuseStore && evKappa) {
    reuseStore.put(reuseKey, verdict, label, evKappa, {
      record: new Uint8Array(recordBytes),
      inputs: resolvedInputs.map(x => ({ kappa: x.kappa, kind: x.kind, bytes: new Uint8Array(x.bytes) })),
      evidence: { kappa: evKappa, bytes: new Uint8Array(evResolved.bytes) },
    });
  }

  const verdictObj = makeObject(
    "uor/obj/verdict/1",
    [recordKappa, regEntry.ruleContentKappa, regEntry.checkerKappa, regKappa, evKappa],
    verdict + "|" + label
  );

  return {
    verdict, label, reused: false, reuseKey,
    ruleProved, runnerProved, runnerKind: regEntry.runnerKind,
    reason: (res && res.reason) || verdict,
    verdictKappa: kappaOf(verdictObj),
    recordKappa, evidenceKappa: evKappa,
    ruleContentKappa: regEntry.ruleContentKappa,
    checkerKappa: regEntry.checkerKappa,
    relationKappa: regEntry.relationKappa,
    soundnessTheoremKappa: regEntry.soundnessTheoremKappa,
    runnerProofKappa: regEntry.runnerProofKappa,
    registryKappa: regKappa,
  };
}

// Delta dependency-graph runner:
// Reruns only changed steps and their dependents. Outputs are stored as plain content.
export function runDeltaGraph({ steps, registry, store, reuseStore }) {
  let stepsExecuted = 0;
  let stepsReused = 0;
  const outputKappas = new Map();
  const verdicts = new Map();

  for (const step of steps) {
    const depKappas = step.deps.map(d => outputKappas.get(d));
    const built = step.build(depKappas);
    const allInputs = [...depKappas, ...(built.extraInputs || [])];
    const rec = makeObject(step.rule, allInputs, built.output);
    store.putRecord(rec);
    if (built.evidence && built.evidence.kind === KIND.RECORD && built.evidence.obj) {
      store.putRecord(built.evidence.obj);
    } else if (built.evidence instanceof Uint8Array) {
      store.putContent(built.evidence);
    }

    const out = check({ registry, store, reuseStore, record: rec, evidence: built.evidence });
    verdicts.set(step.id, out);
    const outK = store.putContent(built.output);
    outputKappas.set(step.id, outK);

    if (out.reused) stepsReused++;
    else stepsExecuted++;
  }

  return { stepsExecuted, stepsReused, outputKappas, verdicts };
}
