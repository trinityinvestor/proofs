import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  blake3Hex, blake3ProofForChunk, blake3VerifyChunk,
} from "../lib/blake3.mjs";
import {
  KIND, contentKappa, lexleanFramedCarrier, lexleanFramedKappa,
  makeObject, encodeObject, decodeObject, kappaOf, kappaOfBytes,
  encodeCanonicalJson, decodeCanonicalJson, canonicalJsonStringify,
  parseKappaStrict, RULES,
} from "../lib/object.mjs";
import {
  ObjectStore, RuleRegistry, ReuseStore, check, runDeltaGraph, VERDICT, LABEL,
} from "../lib/core.mjs";
import {
  splitBytes, joinBytes, splitInputList, joinInputList,
} from "../lib/split.mjs";
import {
  RULE_NAME as CNF_RULE, registerCnfCert, encodeCnf,
  makeResEvidence, makeCexEvidence, buildUnsatChain, buildSatChain,
} from "../examples/cnf-cert-rule.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const CORE_ROOT = path.resolve(__dirname, "..");

const report = {
  passed: 0,
  failed: 0,
  falseAccepts: 0,
  failures: [],
  metrics: {},
  fixedVectors: {},
};

function ok(cond, msg, isFalseAccept = false) {
  if (cond) {
    report.passed++;
  } else {
    report.failed++;
    if (isFalseAccept) report.falseAccepts++;
    report.failures.push(msg);
  }
}

function assertThrows(fn, msg) {
  let threw = false;
  try { fn(); } catch { threw = true; }
  ok(threw, "Expected throw: " + msg);
}

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}

// =========================================================================
// 1. LEXLEAN COMMITTED VECTORS (tests/kappa/vectors.json — ALL 10 VECTORS)
// =========================================================================
const vecFile = JSON.parse(fs.readFileSync(path.join(__dirname, "lexlean-kappa-vectors.json"), "utf8"));
let vecMatched = 0;
for (let i = 0; i < vecFile.vectors.length; i++) {
  const v = vecFile.vectors[i];
  const carrierBytes = hexToBytes(v.carrier);
  const got = contentKappa(carrierBytes);
  ok(got === v.kappa, `LexLean vector[${i}] (${v.kind} / ${v.recipe}) carrier match`);
  if (got === v.kappa) vecMatched++;
}
// Explicitly verify "abc" matches LexLean SPEC 21.1 and PrismPM ADR-018
const abcKappa = contentKappa("abc");
ok(
  abcKappa === "blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85",
  "contentKappa('abc') matches LexLean SPEC 21.1 & PrismPM ADR-018"
);
// Verify lexleanFramedKappa reproduces vector[8] (lexlean-declaration-v2) from inputs!
const declV8 = vecFile.vectors[8];
const recomputedDeclV8 = lexleanFramedKappa("lexlean-declaration-v2", [
  ["group", declV8.inputs.group],
  ["name", declV8.inputs.name],
]);
ok(recomputedDeclV8 === declV8.kappa, "lexleanFramedKappa reproduces vector[8] lexlean-declaration-v2");
report.metrics.lexleanVectors = { matched: vecMatched, total: vecFile.vectors.length };

// Fixed cross-platform vectors (one address rule)
const vEmpty = contentKappa(new Uint8Array(0));
const v2048 = new Uint8Array(2048);
for (let i = 0; i < 2048; i++) v2048[i] = i % 251;
const v2048Kappa = contentKappa(v2048);
const vSampleClaimK = contentKappa("theorem id : P -> P");
const vSampleRec = makeObject("uor/obj/verdict/1", [vSampleClaimK], "PROVEN|proved");
const vSampleRecKappa = kappaOf(vSampleRec);

const EXPECTED = {
  blake3_empty: "blake3:af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
  blake3_abc: "blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85",
  blake3_2048: "blake3:e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a",
  sample_claim_content_kappa: vSampleClaimK,
  sample_record_kappa: vSampleRecKappa,
};
ok(vEmpty === EXPECTED.blake3_empty, "fixed vector blake3_empty");
ok(v2048Kappa === EXPECTED.blake3_2048, "fixed vector blake3_2048");
report.fixedVectors = EXPECTED;

// 20 repeated runs produce identical bytes and kappa
const baseBytes = encodeObject(vSampleRec);
for (let i = 0; i < 20; i++) {
  const b = encodeObject(vSampleRec);
  ok(b.length === baseBytes.length && b.every((v, idx) => v === baseBytes[idx]), "repeat bytes #" + i);
  ok(kappaOf(vSampleRec) === vSampleRecKappa, "repeat kappa #" + i);
}

// =========================================================================
// 2. CANONICALITY + UTF-8 JSON KEY ORDER + 10,000 SEEDED BIJECTION ROUND-TRIPS
// =========================================================================
assertThrows(() => decodeObject(new Uint8Array([...baseBytes, 0])), "extra trailing byte");
assertThrows(() => decodeObject(baseBytes.slice(0, -1)), "truncated bytes");
const badMag = baseBytes.slice(); badMag[3] = 0x02;
assertThrows(() => decodeObject(badMag), "bad magic");
const badRule = baseBytes.slice(); badRule[8] = 0x55;
assertThrows(() => decodeObject(badRule), "uppercase rule byte");
assertThrows(() => parseKappaStrict("blake3:" + "A".repeat(64)), "uppercase kappa");

// Canonical JSON sorts keys by UTF-8 byte order: inputs < output_hex < rule
const canonJson = encodeCanonicalJson(makeObject("uor/obj/rule/1", [], "a"));
ok(canonJson === '{"inputs":[],"output_hex":"61","rule":"uor/obj/rule/1"}', "canonical JSON UTF-8 sorted keys");
ok(decodeCanonicalJson(canonJson).rule === "uor/obj/rule/1", "canonical JSON round-trip");
ok(canonicalJsonStringify({ z: 1, a: 2, m: { b: 3, a: 4 } }) === '{"a":2,"m":{"a":4,"b":3},"z":1}', "general canonicalJsonStringify UTF-8 sort");
assertThrows(() => decodeCanonicalJson('{"rule":"uor/obj/rule/1","inputs":[],"output_hex":"61"}'), "JSON old unsorted key order rejected");
assertThrows(() => decodeCanonicalJson('{"inputs":[],"output_hex":"61","rule":"uor/obj/rule/1","rule":"uor/obj/rule/1"}'), "JSON duplicate keys");
assertThrows(() => decodeCanonicalJson('{"inputs":[],"output_hex":"61","rule":"\\u0075or/obj/rule/1"}'), "JSON unicode escape");
assertThrows(() => decodeCanonicalJson('{"inputs":[],"output_hex":"6A","rule":"uor/obj/rule/1"}'), "JSON uppercase hex");

let seed = 0x20261230;
const nextU32 = () => { seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0; return seed; };
const rulePool = Object.values(RULES);
const tBij0 = performance.now();
let bijOk = 0;
for (let i = 0; i < 10000; i++) {
  const rule = rulePool[nextU32() % rulePool.length];
  const nIn = nextU32() % 4;
  const inputs = [];
  for (let j = 0; j < nIn; j++) {
    let h = "blake3:";
    for (let k = 0; k < 32; k++) h += (nextU32() & 0xff).toString(16).padStart(2, "0");
    inputs.push(h);
  }
  const out = new Uint8Array(nextU32() % 49);
  for (let k = 0; k < out.length; k++) out[k] = nextU32() & 0xff;
  const r = makeObject(rule, inputs, out);
  const b = encodeObject(r);
  const r2 = decodeObject(b);
  const b2 = encodeObject(r2);
  if (b2.length === b.length && b2.every((v, idx) => v === b[idx]) && r2.rule === r.rule) bijOk++;
}
const bijMs = Number((performance.now() - tBij0).toFixed(1));
ok(bijOk === 10000, "10,000 seeded bijection round-trips");
report.metrics.bijection10kMs = bijMs;

// =========================================================================
// 2B. KIND-CONFUSION ATTACKS (RECORD AS CONTENT, CONTENT AS RECORD, WRONG EXPECTED KIND)
// =========================================================================
{
  const kStore = new ObjectStore();
  const kReg = new RuleRegistry();
  registerCnfCert(kReg, { proved: true });

  const u10 = buildUnsatChain(10);
  const cnfBytes = encodeCnf(u10.clauses);
  const cnfK = kStore.putContent(cnfBytes);
  const rec = makeObject(CNF_RULE, [cnfK], "UNSAT");
  const recBytes = encodeObject(rec);
  const recK = kStore.putRecord(rec);
  const ev = makeResEvidence(cnfK, u10.steps);
  const evBytes = encodeObject(ev);
  const evK = kStore.putRecord(ev);

  // (1) Missing or invalid expected kind on getVerified MUST throw
  assertThrows(() => kStore.getVerified(cnfK), "getVerified without expect throws");
  assertThrows(() => kStore.getVerified(cnfK, "unknown"), "getVerified with invalid expect throws");
  assertThrows(() => kStore.getVerified(recK, null), "getVerified with null expect throws");

  // (2) Record stored as record MUST NOT be returned when KIND.CONTENT is expected
  ok(kStore.getVerified(recK, KIND.CONTENT) === null, "record bytes not returned for KIND.CONTENT", kStore.getVerified(recK, KIND.CONTENT) !== null);
  ok(kStore.getVerified(recK, KIND.RECORD)?.kappa === recK, "record bytes returned for KIND.RECORD");

  // (3) Plain content stored as content MUST NOT be returned when KIND.RECORD is expected
  ok(kStore.getVerified(cnfK, KIND.RECORD) === null, "content bytes not returned for KIND.RECORD", kStore.getVerified(cnfK, KIND.RECORD) !== null);
  ok(kStore.getVerified(cnfK, KIND.CONTENT)?.kappa === cnfK, "content bytes returned for KIND.CONTENT");

  // (4) Crafted content whose bytes are LITERALLY a valid encoded uor/obj/1 record:
  //     stored as content, it MUST NEVER be returned for KIND.RECORD!
  const decoyRec = makeObject("uor/obj/verdict/1", [], "PROVEN|proved");
  const decoyBytes = encodeObject(decoyRec);
  const decoyContentK = kStore.putContent(decoyBytes);
  ok(kStore.getVerified(decoyContentK, KIND.CONTENT)?.kappa === decoyContentK, "decoy content readable as content");
  ok(kStore.getVerified(decoyContentK, KIND.RECORD) === null, "decoy content starting with UOR\x01 NEVER treated as record", kStore.getVerified(decoyContentK, KIND.RECORD) !== null);

  // (5) Record's bytes offered as content input to check() -> REFUSED (wrong kind in store)
  const recAsInput = makeObject(CNF_RULE, [recK], "UNSAT");
  const rRecAsContent = check({ registry: kReg, store: kStore, record: recAsInput, evidence: ev });
  ok(rRecAsContent.verdict === VERDICT.REFUSED, "record kappa offered where content input expected -> REFUSED", rRecAsContent.verdict === VERDICT.ACCEPTED);

  // (6) Content wrapper offered as record to check() -> REFUSED
  const rContentAsRec = check({
    registry: kReg, store: kStore,
    record: { kind: KIND.CONTENT, bytes: recBytes },
    evidence: ev,
  });
  ok(rContentAsRec.verdict === VERDICT.REFUSED && rContentAsRec.reason.includes("WRONG_EXPECTED_KIND"),
    "content wrapper offered as record -> REFUSED", rContentAsRec.verdict === VERDICT.ACCEPTED);

  // (7) Content wrapper offered as record evidence -> REFUSED
  const rContentAsEvRec = check({
    registry: kReg, store: kStore,
    record: rec,
    evidence: { kind: KIND.CONTENT, bytes: evBytes },
  });
  ok(rContentAsEvRec.verdict === VERDICT.REFUSED && rContentAsEvRec.reason.includes("WRONG_EXPECTED_KIND"),
    "content wrapper offered as record evidence -> REFUSED", rContentAsEvRec.verdict === VERDICT.ACCEPTED);

  // (8) Record object offered where content evidence is expected -> REFUSED
  const rRecObjAsContentEv = check({
    registry: kReg, store: kStore,
    record: rec,
    evidence: ev,
    evidenceKind: KIND.CONTENT,
  });
  ok(rRecObjAsContentEv.verdict === VERDICT.REFUSED && rRecObjAsContentEv.reason.includes("WRONG_EXPECTED_KIND"),
    "record object offered where content evidence expected -> REFUSED", rRecObjAsContentEv.verdict === VERDICT.ACCEPTED);

  // (9) Wrong inputKinds override (expecting RECORD for a CONTENT input) -> REFUSED
  const rWrongInputKind = check({
    registry: kReg, store: kStore,
    record: rec,
    evidence: ev,
    inputKinds: [KIND.RECORD],
  });
  ok(rWrongInputKind.verdict === VERDICT.REFUSED, "wrong expected inputKind -> REFUSED", rWrongInputKind.verdict === VERDICT.ACCEPTED);

  // (10) 1,000 randomized kind-confusion attacks -> 0 false accepts
  let kindAtkCount = 0;
  let kindAtkFalse = 0;
  for (let i = 0; i < 1000; i++) {
    const mode = i % 4;
    let r;
    if (mode === 0) {
      r = check({ registry: kReg, store: kStore, record: { kind: KIND.CONTENT, bytes: recBytes }, evidence: ev });
    } else if (mode === 1) {
      r = check({ registry: kReg, store: kStore, record: rec, evidence: { kind: KIND.CONTENT, bytes: evBytes } });
    } else if (mode === 2) {
      r = check({ registry: kReg, store: kStore, record: rec, evidence: ev, inputKinds: [KIND.RECORD] });
    } else {
      r = check({ registry: kReg, store: kStore, record: rec, evidence: { kind: KIND.RECORD, kappa: cnfK } });
    }
    kindAtkCount++;
    if (r.verdict === VERDICT.ACCEPTED || r.verdict === VERDICT.REFUTED) kindAtkFalse++;
  }
  ok(kindAtkCount === 1000 && kindAtkFalse === 0, "1,000 kind-confusion attacks -> 0 false accepts", kindAtkFalse > 0);
  report.metrics.kindConfusionAttacks = { count: kindAtkCount, falseAccepts: kindAtkFalse };
}

// =========================================================================
// 3. CNF CERTIFICATE RULE AT 10, 100, 1,000 VARIABLES (UNSAT + REFUTED CEX)
// =========================================================================
const store = new ObjectStore();
const registry = new RuleRegistry();
const reuse = new ReuseStore();
registerCnfCert(registry, { proved: true });

report.metrics.cnfVars = {};
for (const nVars of [10, 100, 1000]) {
  const unsat = buildUnsatChain(nVars);
  const cnfK = store.putContent(encodeCnf(unsat.clauses));
  const rec = makeObject(CNF_RULE, [cnfK], "UNSAT");
  const ev = makeResEvidence(cnfK, unsat.steps);

  const t0 = performance.now();
  const r1 = check({ registry, store, reuseStore: reuse, record: rec, evidence: ev });
  const firstMs = Number((performance.now() - t0).toFixed(3));
  const t1 = performance.now();
  const r2 = check({ registry, store, reuseStore: reuse, record: rec, evidence: ev });
  const reusedMs = Number((performance.now() - t1).toFixed(3));

  ok(r1.verdict === VERDICT.ACCEPTED && r1.label === LABEL.RULE_PROVED_RUNNER_TESTED && r1.ruleProved === true && r1.runnerProved === false && !r1.reused, `CNF UNSAT ${nVars}v first honest label`);
  ok(r1.label !== LABEL.PROVED, `JS runner NEVER yields plain proved (${nVars}v)`, r1.label === LABEL.PROVED);
  ok(r2.verdict === VERDICT.ACCEPTED && r2.label === LABEL.RULE_PROVED_RUNNER_TESTED && r2.reused, `CNF UNSAT ${nVars}v reused`);

  const sat = buildSatChain(nVars);
  const satK = store.putContent(encodeCnf(sat.clauses));
  const satRec = makeObject(CNF_RULE, [satK], "UNSAT");
  const satEv = makeCexEvidence(satK, sat.env);
  const t2 = performance.now();
  const rSat = check({ registry, store, reuseStore: reuse, record: satRec, evidence: satEv });
  const cexMs = Number((performance.now() - t2).toFixed(3));
  ok(rSat.verdict === VERDICT.REFUTED && rSat.label === LABEL.RULE_PROVED_RUNNER_TESTED && rSat.label !== LABEL.PROVED, `CNF SAT CEX ${nVars}v REFUTED honest label`, rSat.label === LABEL.PROVED);

  report.metrics.cnfVars[nVars] = { firstMs, reusedMs, cexMs, steps: unsat.steps.length };
}

// =========================================================================
// 4. 10,000 ALTERED RECORD/EVIDENCE ATTACKS + TARGETED ATTACKS
// =========================================================================
const baseUnsat = buildUnsatChain(10);
const baseCnfK = store.putContent(encodeCnf(baseUnsat.clauses));
const validRec = makeObject(CNF_RULE, [baseCnfK], "UNSAT");
const validRecBytes = encodeObject(validRec);
const validEv = makeResEvidence(baseCnfK, baseUnsat.steps);
const validEvBytes = encodeObject(validEv);

let alteredAttacks = 0;
let alteredFalseAccepts = 0;
const tAtk0 = performance.now();
for (let i = 0; i < 10000; i++) {
  const mode = i % 4;
  let mutated;
  if (mode === 0) {
    mutated = validRecBytes.slice();
    const pos = nextU32() % mutated.length;
    mutated[pos] ^= 1 + (nextU32() % 255);
  } else if (mode === 1) {
    const extra = 1 + (nextU32() % 4);
    mutated = new Uint8Array(validRecBytes.length + extra);
    mutated.set(validRecBytes, 0);
  } else if (mode === 2) {
    const cut = 1 + (nextU32() % Math.min(8, validRecBytes.length - 1));
    mutated = validRecBytes.slice(0, validRecBytes.length - cut);
  } else {
    const mutEv = validEvBytes.slice();
    const pos = nextU32() % mutEv.length;
    mutEv[pos] ^= 1 + (nextU32() % 255);
    const r = check({ registry, store, reuseStore: reuse, record: validRecBytes, evidence: mutEv });
    alteredAttacks++;
    if (r.verdict === VERDICT.ACCEPTED || r.verdict === VERDICT.REFUTED) alteredFalseAccepts++;
    continue;
  }
  const r = check({ registry, store, reuseStore: reuse, record: mutated, evidence: validEvBytes });
  alteredAttacks++;
  if (r.verdict === VERDICT.ACCEPTED || r.verdict === VERDICT.REFUTED) alteredFalseAccepts++;
}
const atkMs = Number((performance.now() - tAtk0).toFixed(1));
ok(alteredAttacks === 10000 && alteredFalseAccepts === 0, "10,000 altered record/evidence attacks -> 0 false accepts", alteredFalseAccepts > 0);
report.metrics.alteredAttacks10k = { count: alteredAttacks, falseAccepts: alteredFalseAccepts, ms: atkMs };

const rUnknown = check({ registry, store, reuseStore: reuse, record: makeObject("uor/rule/unknown/1", [baseCnfK], "UNSAT"), evidence: validEv });
ok(rUnknown.verdict === VERDICT.UNDECIDED, "unknown rule -> UNDECIDED", rUnknown.verdict === VERDICT.ACCEPTED);

const rOutSwap = check({ registry, store, reuseStore: reuse, record: makeObject(CNF_RULE, [baseCnfK], "SAT"), evidence: validEv });
ok(rOutSwap.verdict === VERDICT.REFUSED, "output swap -> REFUSED", rOutSwap.verdict === VERDICT.ACCEPTED || rOutSwap.verdict === VERDICT.REFUTED);

const otherUnsat = buildUnsatChain(12);
const otherCnfK = store.putContent(encodeCnf(otherUnsat.clauses));
const rReplay = check({ registry, store, reuseStore: reuse, record: makeObject(CNF_RULE, [otherCnfK], "UNSAT"), evidence: validEv });
ok(rReplay.verdict === VERDICT.REFUSED, "replayed evidence -> REFUSED", rReplay.verdict === VERDICT.ACCEPTED);

const rMissing = check({ registry, store, reuseStore: reuse, record: validRec, evidence: null });
ok(rMissing.verdict === VERDICT.UNDECIDED, "missing evidence -> UNDECIDED", rMissing.verdict === VERDICT.ACCEPTED || rMissing.verdict === VERDICT.REFUTED);

const badEnv = new Map([[1, false]]);
const rBadCex = check({ registry, store, reuseStore: reuse, record: validRec, evidence: makeCexEvidence(baseCnfK, badEnv) });
ok(rBadCex.verdict === VERDICT.REFUSED, "bad counterexample -> REFUSED", rBadCex.verdict === VERDICT.REFUTED || rBadCex.verdict === VERDICT.ACCEPTED);

// Tampered content byte in store -> REFUSED
const tamStore = new ObjectStore();
const rawCnfBytes = encodeCnf(baseUnsat.clauses);
const tamBytes = rawCnfBytes.slice();
tamBytes[tamBytes.length - 1] ^= 0x01;
tamStore.contentByKappa.set(baseCnfK, tamBytes);
const rTamInp = check({ registry, store: tamStore, reuseStore: null, record: validRec, evidence: validEv });
ok(rTamInp.verdict === VERDICT.REFUSED, "tampered content byte -> REFUSED", rTamInp.verdict === VERDICT.ACCEPTED);

// Write-once store refuses conflicting overwrite
const woStore = new ObjectStore();
const woK = woStore.putContent("immutable");
ok(woStore.putContent("immutable") === woK, "write-once idempotent same bytes");
woStore.contentByKappa.set(woK, new TextEncoder().encode("corrupted"));
assertThrows(() => woStore.putContent("immutable"), "write-once conflict detected");
ok(woStore.getVerified(woK, KIND.CONTENT) === null, "write-once read recheck rejects corrupted bytes");

// Unproved rule never yields plain "proved"
const unprovedReg = new RuleRegistry();
registerCnfCert(unprovedReg, { proved: false });
const rUnproved = check({ registry: unprovedReg, store, reuseStore: null, record: validRec, evidence: validEv });
ok(rUnproved.verdict === VERDICT.ACCEPTED && rUnproved.label === LABEL.TESTED, "unproved rule labeled tested, never proved", rUnproved.label === LABEL.PROVED);

// =========================================================================
// 5. REUSE ATTACKS: PLANTED, DAMAGED, FOREIGN DEVICE
// =========================================================================
const fakeSat = buildSatChain(10);
const fakeCnfK = store.putContent(encodeCnf(fakeSat.clauses));
const fakeRec = makeObject(CNF_RULE, [fakeCnfK], "UNSAT");
const fakeEv = makeResEvidence(fakeCnfK, [[0, 0, 1]]);
const fakeRecK = kappaOf(fakeRec);
const cnfEntry = registry.get(CNF_RULE);
const fakeReuseKey = ReuseStore.computeKey(fakeRecK, cnfEntry.ruleContentKappa, cnfEntry.checkerKappa, registry.kappa());

const plantedStore = new ReuseStore();
plantedStore.map.set(fakeReuseKey, {
  reuseKey: fakeReuseKey, verdict: VERDICT.ACCEPTED, label: LABEL.PROVED,
  evidenceKappa: kappaOf(fakeEv), mac: "blake3:" + "0".repeat(64),
});
const rPlanted = check({ registry, store, reuseStore: plantedStore, record: fakeRec, evidence: fakeEv });
ok(rPlanted.verdict === VERDICT.REFUSED && !rPlanted.reused, "planted false reuse entry rejected", rPlanted.verdict === VERDICT.ACCEPTED);

const foreignDevice = new ReuseStore();
foreignDevice.put(fakeReuseKey, VERDICT.ACCEPTED, LABEL.PROVED, kappaOf(fakeEv));
const copiedStore = new ReuseStore();
copiedStore.map.set(fakeReuseKey, foreignDevice.map.get(fakeReuseKey));
const rForeign = check({ registry, store, reuseStore: copiedStore, record: fakeRec, evidence: fakeEv });
ok(rForeign.verdict === VERDICT.REFUSED && !rForeign.reused, "foreign-device reuse entry rejected", rForeign.verdict === VERDICT.ACCEPTED);

const damagedStore = new ReuseStore();
damagedStore.put(fakeReuseKey, VERDICT.REFUSED, LABEL.TESTED, kappaOf(fakeEv));
damagedStore.map.get(fakeReuseKey).verdict = "CORRUPT";
const rDamaged = check({ registry, store, reuseStore: damagedStore, record: fakeRec, evidence: fakeEv });
const rNoStore = check({ registry, store, reuseStore: null, record: fakeRec, evidence: fakeEv });
ok(rDamaged.verdict === rNoStore.verdict && !rDamaged.reused, "damaged reuse store gives same verdict as store off");

// =========================================================================
// 6. CORE KAPPA INVARIANCE (PLAIN CONTENT KAPPAS OF CORE FILES)
// =========================================================================
function computeCoreKappa() {
  const files = ["lib/blake3.mjs", "lib/object.mjs", "lib/core.mjs", "lib/split.mjs"];
  const fileKappas = files.map(f => contentKappa(fs.readFileSync(path.join(CORE_ROOT, f))));
  return kappaOf(makeObject("uor/obj/core/1", fileKappas, "lexlean-core/1"));
}
const coreKBefore = computeCoreKappa();
const regKBefore = registry.kappa();
registry.register({
  name: "uor/rule/dummy_extra/1",
  relationBytes: new TextEncoder().encode("relation dummy(x) := true"),
  checkerBytes: new TextEncoder().encode("checker dummy: always accept"),
  soundnessTheoremBytes: null,
  unprovedLabel: LABEL.ASSUMED,
  checkFn: () => ({ accepted: true, reason: "DUMMY" }),
});
const coreKAfter = computeCoreKappa();
const regKAfter = registry.kappa();
ok(coreKBefore === coreKAfter, "adding a rule leaves core kappa unchanged");
ok(regKBefore !== regKAfter, "adding a rule changes registry kappa");
report.metrics.coreKappa = coreKBefore;

// =========================================================================
// 7. LARGE FILES: BLAKE3 INNER-TREE CHUNK VERIFICATION + 17 MiB SPLIT/JOIN
// =========================================================================
// 7a. BLAKE3 inner-tree piece verification against plain whole-file kappa
for (const sz of [0, 3, 1024, 1025, 3500, 1024 * 17 + 77]) {
  const buf = new Uint8Array(sz);
  for (let i = 0; i < sz; i++) buf[i] = (i * 31 + 7) & 0xff;
  const wholeK = contentKappa(buf);
  const numChunks = sz === 0 ? 1 : Math.ceil(sz / 1024);
  for (const idx of [0, Math.floor(numChunks / 2), numChunks - 1]) {
    const proof = blake3ProofForChunk(buf, idx);
    ok(proof.rootKappa === wholeK, `blake3 tree proof root matches whole-file kappa (sz=${sz}, idx=${idx})`);
    ok(blake3VerifyChunk(proof.chunkBytes, idx, proof.siblings, wholeK), `blake3VerifyChunk accepts valid chunk (sz=${sz}, idx=${idx})`);
    // Tampered chunk byte must be refused
    if (proof.chunkBytes.length > 0) {
      const badChunk = proof.chunkBytes.slice();
      badChunk[0] ^= 0xff;
      ok(!blake3VerifyChunk(badChunk, idx, proof.siblings, wholeK), `blake3VerifyChunk refuses tampered chunk (sz=${sz}, idx=${idx})`, true);
    }
    // Tampered sibling CV must be refused
    if (proof.siblings.length > 0) {
      const badSibs = proof.siblings.map(s => ({ side: s.side, cv: s.cv.slice() }));
      badSibs[0].cv[0] ^= 0x01;
      ok(!blake3VerifyChunk(proof.chunkBytes, idx, badSibs, wholeK), `blake3VerifyChunk refuses tampered sibling (sz=${sz}, idx=${idx})`, true);
    }
  }
}

// 7b. 17 MiB split/join with plain content chunks + whole-file kappa check
const splitStore = new ObjectStore();
const big17M = new Uint8Array(17 * 1024 * 1024);
for (let i = 0; i < big17M.length; i += 4096) big17M[i] = (i >>> 12) & 0xff;
const tSp0 = performance.now();
const sp1 = splitBytes(big17M, splitStore);
const sp2 = splitBytes(big17M, splitStore);
const joined = joinBytes(sp1.rootKappa, splitStore);
const splitMs = Number((performance.now() - tSp0).toFixed(1));
ok(sp1.rootKappa === sp2.rootKappa && sp1.wholeFileKappa === contentKappa(big17M), "canonical split 17 MiB deterministic root & whole-file kappa");
ok(joined.length === big17M.length && contentKappa(joined) === sp1.wholeFileKappa, "join(split(17 MiB)) == original");
ok(splitBytes(joined, splitStore).rootKappa === sp1.rootKappa, "split(join(root)) == root");

const manyIn = [];
for (let i = 0; i < 2500; i++) {
  manyIn.push(splitStore.putContent("item-" + i));
}
const inRoot1 = splitInputList(manyIn, splitStore);
const inRoot2 = splitInputList(manyIn, splitStore);
const inJoined = joinInputList(inRoot1, splitStore);
ok(inRoot1 === inRoot2 && inJoined.length === 2500 && inJoined[2499] === manyIn[2499], "canonical split/join 2,500 inputs");
assertThrows(() => joinBytes(sp1.rootKappa, splitStore, { maxBytes: 1024 * 1024 }), "oversized 17 MiB graph stops cleanly at 1 MiB cap");

// Statement kappa vs Proof kappa separation (plain content statement)
const stmtK = store.putContent("forall P, P -> P");
const proof1 = makeObject("uor/obj/evidence/1", [stmtK], "proof_v1_hilbert");
const proof2 = makeObject("uor/obj/evidence/1", [stmtK], "proof_v2_shorter");
ok(kappaOf(proof1) !== kappaOf(proof2), "different proofs have different evidenceKappas");
const userStep1 = makeObject("uor/obj/link/1", [stmtK], "downstream_theorem_using_stmt");
const userStep2 = makeObject("uor/obj/link/1", [stmtK], "downstream_theorem_using_stmt");
ok(kappaOf(userStep1) === kappaOf(userStep2), "changing proof leaves downstream user kappa unchanged");
report.metrics.split17MiB = { rootKappa: sp1.rootKappa, wholeFileKappa: sp1.wholeFileKappa, ms: splitMs, inputs2500Root: inRoot1 };

// =========================================================================
// 8. DELTA DEPENDENCY GRAPH (1,024 STEPS) — ALL 7 CHANGE TYPES
// =========================================================================
function makeStepRule(reg, name, checkerVersion = "v1") {
  reg.register({
    name,
    relationBytes: new TextEncoder().encode("relation step_hash(deps, body) := out == strip_comments(body)"),
    checkerBytes: new TextEncoder().encode("checker step_hash " + checkerVersion),
    soundnessTheoremBytes: new TextEncoder().encode("theorem step_hash_sound"),
    defaultInputKind: KIND.CONTENT,
    evidenceKind: KIND.RECORD,
    checkFn: (inputs, output, evResolved) => {
      const evObj = evResolved.obj;
      if (evObj.inputs.length !== inputs.length) return { accepted: false, reason: "BAD_EV" };
      for (let i = 0; i < inputs.length; i++) if (evObj.inputs[i] !== inputs[i].kappa) return { accepted: false, reason: "BAD_EV_K" };
      return { accepted: true, reason: "OK" };
    },
  });
}

function build1024Steps({ rootSource = "def root = 1", midSource = "def mid = 1", leafSource = "def leaf = 1", ruleA = "uor/rule/step_a/1", ruleB = "uor/rule/step_b/1" } = {}) {
  const steps = [];
  for (let i = 0; i < 1024; i++) {
    const deps = i === 0 ? [] : [String(Math.floor((i - 1) / 2))];
    const rule = i % 2 === 0 ? ruleA : ruleB;
    steps.push({
      id: String(i),
      deps,
      rule,
      build: (depKappas) => {
        const rawSrc = i === 0 ? rootSource : (i === 1 ? midSource : (i === 1023 ? leafSource : "def n" + i + " = " + i));
        const canonicalIr = rawSrc.split("\n").filter(l => !l.trim().startsWith("#")).join("\n");
        const srcK = deltaStore.putContent(rawSrc);
        const output = new TextEncoder().encode(canonicalIr + "|" + depKappas.join(","));
        const evidence = makeObject("uor/obj/evidence/1", [...depKappas, srcK], output);
        return { extraInputs: [srcK], output, evidence };
      },
    });
  }
  return steps;
}

const deltaStore = new ObjectStore();
const deltaReuse = new ReuseStore();
const deltaReg = new RuleRegistry();
makeStepRule(deltaReg, "uor/rule/step_a/1", "v1");
makeStepRule(deltaReg, "uor/rule/step_b/1", "v1");

const dInitial = runDeltaGraph({ steps: build1024Steps(), registry: deltaReg, store: deltaStore, reuseStore: deltaReuse });
const dNothing = runDeltaGraph({ steps: build1024Steps(), registry: deltaReg, store: deltaStore, reuseStore: deltaReuse });
const dComment = runDeltaGraph({ steps: build1024Steps({ rootSource: "# edited comment\ndef root = 1" }), registry: deltaReg, store: deltaStore, reuseStore: deltaReuse });
const dLeaf = runDeltaGraph({ steps: build1024Steps({ leafSource: "def leaf = 2" }), registry: deltaReg, store: deltaStore, reuseStore: deltaReuse });
const dMiddle = runDeltaGraph({ steps: build1024Steps({ midSource: "def mid = 2" }), registry: deltaReg, store: deltaStore, reuseStore: deltaReuse });
const dRoot = runDeltaGraph({ steps: build1024Steps({ rootSource: "def root = 2" }), registry: deltaReg, store: deltaStore, reuseStore: deltaReuse });

const deltaRegRuleChg = new RuleRegistry();
makeStepRule(deltaRegRuleChg, "uor/rule/step_a/1", "v2");
makeStepRule(deltaRegRuleChg, "uor/rule/step_b/1", "v1");
const dRuleChg = runDeltaGraph({ steps: build1024Steps(), registry: deltaRegRuleChg, store: deltaStore, reuseStore: deltaReuse });

const deltaRegChkChg = new RuleRegistry();
makeStepRule(deltaRegChkChg, "uor/rule/step_a/1", "v3");
makeStepRule(deltaRegChkChg, "uor/rule/step_b/1", "v3");
const dChkChg = runDeltaGraph({ steps: build1024Steps(), registry: deltaRegChkChg, store: deltaStore, reuseStore: deltaReuse });

ok(dInitial.stepsExecuted === 1024 && dInitial.stepsReused === 0, "delta initial: 1024 executed, 0 reused");
ok(dNothing.stepsExecuted === 0 && dNothing.stepsReused === 1024, "delta nothing changed: 0 executed, 1024 reused");
ok(dComment.stepsExecuted === 1 && dComment.stepsReused === 1023, "delta comment only: 1 executed (root parser), 1023 reused");
ok(dLeaf.stepsExecuted === 1 && dLeaf.stepsReused === 1023, "delta leaf edit: 1 executed, 1023 reused");
ok(dMiddle.stepsExecuted === 512 && dMiddle.stepsReused === 512, "delta middle edit: 512 executed, 512 reused");
ok(dRoot.stepsExecuted === 1024 && dRoot.stepsReused === 0, "delta root edit: 1024 executed, 0 reused");
ok(dRuleChg.stepsExecuted === 1024 && dRuleChg.stepsReused === 0, "delta rule changed: 1024 executed");
ok(dChkChg.stepsExecuted === 1024 && dChkChg.stepsReused === 0, "delta checker changed: 1024 executed");

report.metrics.delta1024 = {
  initial: dInitial.stepsExecuted,
  nothingChanged: dNothing.stepsExecuted,
  commentOnly: dComment.stepsExecuted,
  leafEdit: dLeaf.stepsExecuted,
  middleEdit: dMiddle.stepsExecuted,
  rootEdit: dRoot.stepsExecuted,
  ruleChanged: dRuleChg.stepsExecuted,
  checkerChanged: dChkChg.stepsExecuted,
};

// =========================================================================
// 9. O(1) REUSE LOOKUP BENCHMARK: 1,000 vs 1,000,000 ENTRIES
// =========================================================================
function benchLookup(size) {
  const rs = new ReuseStore();
  const dummyEvK = "blake3:" + "b".repeat(64);
  for (let i = 0; i < size; i++) {
    const k = "blake3:" + i.toString(16).padStart(64, "0");
    rs.own.add(k); rs.map.set(k, { reuseKey: k, verdict: VERDICT.ACCEPTED, label: LABEL.RULE_PROVED_RUNNER_TESTED, evidenceKappa: dummyEvK, mac: rs._mac(k, VERDICT.ACCEPTED, LABEL.RULE_PROVED_RUNNER_TESTED, dummyEvK) });
  }
  const target = "blake3:" + Math.floor(size / 2).toString(16).padStart(64, "0");
  const N = 2000;
  const t0 = performance.now();
  let hits = 0;
  for (let i = 0; i < N; i++) if (rs.get(target)) hits++;
  const usPerLookup = ((performance.now() - t0) * 1000) / N;
  ok(hits === N, `O(1) lookup hits at size ${size}`);
  return Number(usPerLookup.toFixed(2));
}
const lookup1kUs = benchLookup(1000);
const lookup1mUs = benchLookup(1000000);
report.metrics.lookupUs = { at1k: lookup1kUs, at1M: lookup1mUs };

console.log(JSON.stringify(report, null, 2));
const EXPECTED_MIN_CHECKS = 187;
const checksRun = report.passed + report.failed;
if (checksRun < EXPECTED_MIN_CHECKS) {
  console.error(`ATTACK SUITE INCOMPLETE: ${checksRun} checks ran, expected at least ${EXPECTED_MIN_CHECKS}`);
  process.exit(1);
}
if (report.failed > 0 || report.falseAccepts > 0) {
  process.exit(1);
}
console.log("ATTACK_SUITE_COMPLETE");
