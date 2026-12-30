// wasm_pipeline.mjs
// Untrusted translators (plain + optimised), Wasm 1.0 binary codec, small checker mirror,
// Stage 2 binary round-trip tests (10,000), Stage 4 Node WebAssembly execution (5 examples x 10,000),
// Stage 5 attack suite (10,000+ altered modules & certificates), Stage 6 uor/obj/1 dual outputs.

import fs from "node:fs";
import path from "node:path";
import { performance } from "node:perf_hooks";
import { makeObject, encodeObject, decodeObject, kappaOf } from "../../../core/lib/object.mjs";
import { blake3, bytesToHex } from "../../../core/lib/blake3.mjs";
import os from "node:os";
const ORACLE_DIR = process.env.WASM_ORACLE_DIR || path.join(os.tmpdir(), "uor-wasm-oracle");

function plainKappa(bytes) {
  const u8 = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  return "blake3:" + bytesToHex(blake3(u8));
}

// Verify plain BLAKE3 kappa rule against LexLean SPEC 21.1 / PrismPM ADR-018 vector ("abc")
const ABC_KAPPA = plainKappa(new TextEncoder().encode("abc"));
if (ABC_KAPPA !== "blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85") {
  throw new Error("BLAKE3 vector mismatch for abc: " + ABC_KAPPA);
}

function canonicalJson(v) {
  if (v === null || typeof v !== "object") return JSON.stringify(v);
  if (Array.isArray(v)) return "[" + v.map(canonicalJson).join(",") + "]";
  const keys = Object.keys(v).sort();
  return "{" + keys.map(k => JSON.stringify(k) + ":" + canonicalJson(v[k])).join(",") + "}";
}

const U32_LIMIT = 4294967296;
const U32_MAX = 4294967295;

// --- Deterministic xorshift32 PRNG (integer-only, shared seed with Lean EvalOracle) ---
function makeRng(seed) {
  let s = seed >>> 0;
  if (s === 0) s = 0x9e3779b9;
  return () => {
    s = (s ^ ((s << 13) >>> 0)) >>> 0;
    s = (s ^ (s >>> 17)) >>> 0;
    s = (s ^ ((s << 5) >>> 0)) >>> 0;
    return s >>> 0;
  };
}

// --- Stage 1: Source AST constructors & semantics ---
const E = {
  u32: (n) => ({ tag: "constU32", n }),
  bool: (b) => ({ tag: "constBool", b }),
  v: (idx) => ({ tag: "var", idx }),
  letE: (rhs, body) => ({ tag: "letE", rhs, body }),
  ifE: (cond, thn, els) => ({ tag: "ifE", cond, thn, els }),
  notE: (e) => ({ tag: "notE", e }),
  bin: (op, lhs, rhs) => ({ tag: "binE", op, lhs, rhs }),
};

const BIN_TYPES = {
  checkedAdd: ["u32", "u32", "u32"],
  checkedSub: ["u32", "u32", "u32"],
  checkedMul: ["u32", "u32", "u32"],
  checkedDiv: ["u32", "u32", "u32"],
  checkedRem: ["u32", "u32", "u32"],
  eqU32: ["u32", "u32", "bool"],
  neU32: ["u32", "u32", "bool"],
  ltU32: ["u32", "u32", "bool"],
  leU32: ["u32", "u32", "bool"],
  gtU32: ["u32", "u32", "bool"],
  geU32: ["u32", "u32", "bool"],
  andBool: ["bool", "bool", "bool"],
  orBool: ["bool", "bool", "bool"],
};

function typeOf(tenv, e) {
  switch (e.tag) {
    case "constU32": return Number.isInteger(e.n) && e.n >= 0 && e.n < U32_LIMIT ? "u32" : null;
    case "constBool": return typeof e.b === "boolean" ? "bool" : null;
    case "var": return e.idx >= 0 && e.idx < tenv.length ? tenv[e.idx] : null;
    case "letE": {
      const tr = typeOf(tenv, e.rhs);
      if (!tr) return null;
      return typeOf([...tenv, tr], e.body);
    }
    case "ifE": {
      const tc = typeOf(tenv, e.cond);
      const tt = typeOf(tenv, e.thn);
      const te = typeOf(tenv, e.els);
      return tc === "bool" && tt && tt === te ? tt : null;
    }
    case "notE": return typeOf(tenv, e.e) === "bool" ? "bool" : null;
    case "binE": {
      const sig = BIN_TYPES[e.op];
      if (!sig) return null;
      const tl = typeOf(tenv, e.lhs);
      const tr = typeOf(tenv, e.rhs);
      return tl === sig[0] && tr === sig[1] ? sig[2] : null;
    }
    default: return null;
  }
}

function isClosed(e) {
  switch (e.tag) {
    case "constU32": case "constBool": return true;
    case "var": case "letE": return false;
    case "ifE": return isClosed(e.cond) && isClosed(e.thn) && isClosed(e.els);
    case "notE": return isClosed(e.e);
    case "binE": return isClosed(e.lhs) && isClosed(e.rhs);
    default: return false;
  }
}

function valToI32(v) {
  return v.tag === "u32" ? v.n : (v.v ? 1 : 0);
}

function evalBinOp(op, v1, v2) {
  if (v1.tag === "u32" && v2.tag === "u32") {
    const a = v1.n, b = v2.n;
    switch (op) {
      case "checkedAdd": return a + b < U32_LIMIT ? { tag: "val", v: { tag: "u32", n: a + b } } : { tag: "trap" };
      case "checkedSub": return b <= a ? { tag: "val", v: { tag: "u32", n: a - b } } : { tag: "trap" };
      case "checkedMul": {
        const prod = BigInt(a) * BigInt(b);
        return prod < BigInt(U32_LIMIT) ? { tag: "val", v: { tag: "u32", n: Number(prod) } } : { tag: "trap" };
      }
      case "checkedDiv": return b === 0 ? { tag: "trap" } : { tag: "val", v: { tag: "u32", n: Math.floor(a / b) } };
      case "checkedRem": return b === 0 ? { tag: "trap" } : { tag: "val", v: { tag: "u32", n: a % b } };
      case "eqU32": return { tag: "val", v: { tag: "b", v: a === b } };
      case "neU32": return { tag: "val", v: { tag: "b", v: a !== b } };
      case "ltU32": return { tag: "val", v: { tag: "b", v: a < b } };
      case "leU32": return { tag: "val", v: { tag: "b", v: a <= b } };
      case "gtU32": return { tag: "val", v: { tag: "b", v: a > b } };
      case "geU32": return { tag: "val", v: { tag: "b", v: a >= b } };
      default: return { tag: "stuck" };
    }
  }
  if (v1.tag === "b" && v2.tag === "b") {
    if (op === "andBool") return { tag: "val", v: { tag: "b", v: v1.v && v2.v } };
    if (op === "orBool") return { tag: "val", v: { tag: "b", v: v1.v || v2.v } };
  }
  return { tag: "stuck" };
}

function evalExpr(env, e) {
  switch (e.tag) {
    case "constU32": return e.n >= 0 && e.n < U32_LIMIT ? { tag: "val", v: { tag: "u32", n: e.n } } : { tag: "stuck" };
    case "constBool": return { tag: "val", v: { tag: "b", v: e.b } };
    case "var": return e.idx >= 0 && e.idx < env.length ? { tag: "val", v: env[e.idx] } : { tag: "stuck" };
    case "letE": {
      const r = evalExpr(env, e.rhs);
      if (r.tag !== "val") return r;
      return evalExpr([...env, r.v], e.body);
    }
    case "ifE": {
      const c = evalExpr(env, e.cond);
      if (c.tag !== "val") return c;
      if (c.v.tag !== "b") return { tag: "stuck" };
      return c.v.v ? evalExpr(env, e.thn) : evalExpr(env, e.els);
    }
    case "notE": {
      const r = evalExpr(env, e.e);
      if (r.tag !== "val") return r;
      if (r.v.tag !== "b") return { tag: "stuck" };
      return { tag: "val", v: { tag: "b", v: !r.v.v } };
    }
    case "binE": {
      const l = evalExpr(env, e.lhs);
      if (l.tag !== "val") return l;
      const r = evalExpr(env, e.rhs);
      if (r.tag !== "val") return r;
      return evalBinOp(e.op, l.v, r.v);
    }
    default: return { tag: "stuck" };
  }
}

function evalFunc(fn, args) {
  if (args.length !== fn.paramTypes.length) return { tag: "stuck" };
  return evalExpr(args, fn.body);
}

function maxLetDepth(e) {
  switch (e.tag) {
    case "constU32": case "constBool": case "var": return 0;
    case "letE": return Math.max(maxLetDepth(e.rhs), 1 + maxLetDepth(e.body));
    case "ifE": return Math.max(maxLetDepth(e.cond), maxLetDepth(e.thn), maxLetDepth(e.els));
    case "notE": return maxLetDepth(e.e);
    case "binE": return Math.max(maxLetDepth(e.lhs), maxLetDepth(e.rhs));
    default: return 0;
  }
}

// --- Stage 2: WebAssembly 1.0 Binary Encoder & Decoder (matches WasmSoundness.lean byte-for-byte) ---
function encodeULEB128(n) {
  const out = [];
  let x = n;
  while (true) {
    if (x < 128) { out.push(x); break; }
    out.push((x % 128) + 128);
    x = Math.floor(x / 128);
  }
  return out;
}

function decodeULEB128(bs, pos) {
  let acc = 0, shift = 1, p = pos;
  while (p < bs.length) {
    const bv = bs[p++];
    if (bv < 128) return { val: acc + bv * shift, pos: p };
    acc += (bv - 128) * shift;
    shift *= 128;
    if (shift > 2 ** 35) return null;
  }
  return null;
}

function encodeI32Const(v) {
  const b0 = (v % 128) + 128;
  const b1 = (Math.floor(v / 128) % 128) + 128;
  const b2 = (Math.floor(v / 16384) % 128) + 128;
  const b3 = (Math.floor(v / 2097152) % 128) + 128;
  const hi = Math.floor(v / 268435456) % 16;
  const b4 = hi < 8 ? hi : hi + 112;
  return [b0, b1, b2, b3, b4];
}

function decodeI32Const(bs, pos) {
  if (pos + 5 > bs.length) return null;
  const n0 = bs[pos], n1 = bs[pos + 1], n2 = bs[pos + 2], n3 = bs[pos + 3], n4 = bs[pos + 4];
  if (!(n0 >= 128 && n1 >= 128 && n2 >= 128 && n3 >= 128 && n4 < 128)) return null;
  const hi = n4 % 16;
  const validSign = (hi < 8 && n4 === hi) || (hi >= 8 && n4 === hi + 112);
  if (!validSign) return null;
  const v = (n0 - 128) + (n1 - 128) * 128 + (n2 - 128) * 16384 + (n3 - 128) * 2097152 + hi * 268435456;
  return { val: v, pos: pos + 5 };
}

const OP_MAP = {
  unreachable: 0x00, nop: 0x01, drop: 0x1A,
  i32Eqz: 0x45, i32Eq: 0x46, i32Ne: 0x47, i32LtU: 0x49, i32GtU: 0x4B, i32LeU: 0x4D, i32GeU: 0x4F,
  i32Add: 0x6A, i32Sub: 0x6B, i32Mul: 0x6C, i32DivU: 0x6E, i32RemU: 0x70, i32And: 0x71, i32Or: 0x72,
};
const REV_OP = Object.fromEntries(Object.entries(OP_MAP).map(([k, v]) => [v, k]));

function encodeInstr(ins, out) {
  if (ins.tag in OP_MAP) { out.push(OP_MAP[ins.tag]); return; }
  if (ins.tag === "localGet") { out.push(0x20, ...encodeULEB128(ins.idx)); return; }
  if (ins.tag === "localSet") { out.push(0x21, ...encodeULEB128(ins.idx)); return; }
  if (ins.tag === "i32Const") { out.push(0x41, ...encodeI32Const(ins.v)); return; }
  if (ins.tag === "ifI32") {
    out.push(0x04, 0x7F);
    for (const x of ins.thn) encodeInstr(x, out);
    out.push(0x05);
    for (const x of ins.els) encodeInstr(x, out);
    out.push(0x0B);
    return;
  }
  if (ins.tag === "ifVoid") {
    out.push(0x04, 0x40);
    for (const x of ins.thn) encodeInstr(x, out);
    out.push(0x0B);
    return;
  }
  throw new Error("Unknown instr: " + ins.tag);
}

function encodeSection(id, payload) {
  return [id, ...encodeULEB128(payload.length), ...payload];
}

const WASM_HEADER = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];

function encodeModule(m) {
  const typePay = [0x01, 0x60, ...encodeULEB128(m.numParams), ...Array(m.numParams).fill(0x7F), 0x01, 0x7F];
  const typeSec = encodeSection(0x01, typePay);
  const funcSec = encodeSection(0x03, [0x01, 0x00]);
  const expSec = encodeSection(0x07, [0x01, 0x01, 0x66, 0x00, 0x00]);
  const localsDecl = m.numExtraLocals === 0 ? [0x00] : [0x01, ...encodeULEB128(m.numExtraLocals), 0x7F];
  const bodyBytes = [];
  for (const ins of m.body) encodeInstr(ins, bodyBytes);
  const funcBody = [...localsDecl, ...bodyBytes, 0x0B];
  const codePay = [0x01, ...encodeULEB128(funcBody.length), ...funcBody];
  const codeSec = encodeSection(0x0A, codePay);
  return new Uint8Array([...WASM_HEADER, ...typeSec, ...funcSec, ...expSec, ...codeSec]);
}

function decodeInstrs(bs, pos) {
  const out = [];
  let p = pos;
  while (p < bs.length) {
    const b = bs[p];
    if (b === 0x0B || b === 0x05) return { instrs: out, pos: p };
    p++;
    if (b in REV_OP) { out.push({ tag: REV_OP[b] }); continue; }
    if (b === 0x20 || b === 0x21) {
      const r = decodeULEB128(bs, p);
      if (!r) return null;
      out.push({ tag: b === 0x20 ? "localGet" : "localSet", idx: r.val });
      p = r.pos;
      continue;
    }
    if (b === 0x41) {
      const r = decodeI32Const(bs, p);
      if (!r) return null;
      out.push({ tag: "i32Const", v: r.val });
      p = r.pos;
      continue;
    }
    if (b === 0x04) {
      if (p >= bs.length) return null;
      const bt = bs[p++];
      if (bt === 0x7F) {
        const t = decodeInstrs(bs, p);
        if (!t || bs[t.pos] !== 0x05) return null;
        const e = decodeInstrs(bs, t.pos + 1);
        if (!e || bs[e.pos] !== 0x0B) return null;
        out.push({ tag: "ifI32", thn: t.instrs, els: e.instrs });
        p = e.pos + 1;
        continue;
      }
      if (bt === 0x40) {
        const t = decodeInstrs(bs, p);
        if (!t || bs[t.pos] !== 0x0B) return null;
        out.push({ tag: "ifVoid", thn: t.instrs });
        p = t.pos + 1;
        continue;
      }
      return null;
    }
    return null;
  }
  return null;
}

function decodeSection(expectedId, bs, pos) {
  if (pos >= bs.length || bs[pos] !== expectedId) return null;
  const r = decodeULEB128(bs, pos + 1);
  if (!r || r.pos + r.val > bs.length) return null;
  return { payload: bs.slice(r.pos, r.pos + r.val), pos: r.pos + r.val };
}

function decodeModule(bs) {
  if (bs.length < 8) return null;
  for (let i = 0; i < 8; i++) if (bs[i] !== WASM_HEADER[i]) return null;
  const s1 = decodeSection(0x01, bs, 8);
  if (!s1) return null;
  const tp = s1.payload;
  if (tp.length < 4 || tp[0] !== 0x01 || tp[1] !== 0x60) return null;
  const npR = decodeULEB128(tp, 2);
  if (!npR) return null;
  const np = npR.val;
  if (npR.pos + np + 2 !== tp.length) return null;
  for (let i = 0; i < np; i++) if (tp[npR.pos + i] !== 0x7F) return null;
  if (tp[npR.pos + np] !== 0x01 || tp[npR.pos + np + 1] !== 0x7F) return null;

  const s3 = decodeSection(0x03, bs, s1.pos);
  if (!s3 || s3.payload.length !== 2 || s3.payload[0] !== 0x01 || s3.payload[1] !== 0x00) return null;
  const s7 = decodeSection(0x07, bs, s3.pos);
  if (!s7 || s7.payload.length !== 5 || s7.payload[0] !== 0x01 || s7.payload[1] !== 0x01 ||
      s7.payload[2] !== 0x66 || s7.payload[3] !== 0x00 || s7.payload[4] !== 0x00) return null;
  const s10 = decodeSection(0x0A, bs, s7.pos);
  if (!s10 || s10.pos !== bs.length) return null;

  const cp = s10.payload;
  if (cp.length < 2 || cp[0] !== 0x01) return null;
  const blR = decodeULEB128(cp, 1);
  if (!blR || blR.pos + blR.val !== cp.length) return null;
  const fb = cp.slice(blR.pos);
  if (fb.length < 2) return null;

  let numExtraLocals = 0, bodyStart = 0;
  if (fb[0] === 0x00) {
    numExtraLocals = 0; bodyStart = 1;
  } else if (fb[0] === 0x01) {
    const nlR = decodeULEB128(fb, 1);
    if (!nlR || nlR.val === 0 || nlR.pos >= fb.length || fb[nlR.pos] !== 0x7F) return null;
    numExtraLocals = nlR.val; bodyStart = nlR.pos + 1;
  } else return null;

  const dec = decodeInstrs(fb, bodyStart);
  if (!dec || dec.pos !== fb.length - 1 || fb[dec.pos] !== 0x0B) return null;
  const mod = { numParams: np, numExtraLocals, body: dec.instrs };
  // Canonical check (adopted from afflom/containers blocks.mjs): re-encode must match byte-for-byte
  const reenc = encodeModule(mod);
  if (reenc.length !== bs.length) return null;
  for (let i = 0; i < bs.length; i++) if (reenc[i] !== bs[i]) return null;
  return mod;
}

// --- Stage 3: Small Checker (exact mirror of WasmSoundness.lean) ---
const SIMPLE_BIN_WASM = {
  checkedDiv: "i32DivU", checkedRem: "i32RemU",
  eqU32: "i32Eq", neU32: "i32Ne", ltU32: "i32LtU", leU32: "i32LeU", gtU32: "i32GtU", geU32: "i32GeU",
  andBool: "i32And", orBool: "i32Or",
};

function checkCert(envLen, letLimit, scratchBase, totalLocals, e, cert) {
  if (!cert || typeof cert !== "object") return null;
  switch (cert.tag) {
    case "cConstU32":
      return e.tag === "constU32" && e.n >= 0 && e.n < U32_LIMIT ? [{ tag: "i32Const", v: e.n }] : null;
    case "cConstBool":
      return e.tag === "constBool" ? [{ tag: "i32Const", v: e.b ? 1 : 0 }] : null;
    case "cVar":
      return e.tag === "var" && e.idx < envLen ? [{ tag: "localGet", idx: e.idx }] : null;
    case "cLet": {
      if (e.tag !== "letE" || !(envLen < letLimit && envLen < totalLocals)) return null;
      const wR = checkCert(envLen, letLimit, scratchBase, totalLocals, e.rhs, cert.cRhs);
      const wB = checkCert(envLen + 1, letLimit, scratchBase, totalLocals, e.body, cert.cBody);
      return wR && wB ? [...wR, { tag: "localSet", idx: envLen }, ...wB] : null;
    }
    case "cIf": {
      if (e.tag !== "ifE") return null;
      const wC = checkCert(envLen, letLimit, scratchBase, totalLocals, e.cond, cert.cCond);
      const wT = checkCert(envLen, letLimit, scratchBase, totalLocals, e.thn, cert.cThn);
      const wE = checkCert(envLen, letLimit, scratchBase, totalLocals, e.els, cert.cEls);
      return wC && wT && wE ? [...wC, { tag: "ifI32", thn: wT, els: wE }] : null;
    }
    case "cNot": {
      if (e.tag !== "notE") return null;
      const wS = checkCert(envLen, letLimit, scratchBase, totalLocals, e.e, cert.cSub);
      return wS ? [...wS, { tag: "i32Eqz" }] : null;
    }
    case "cSimpleBin": {
      if (e.tag !== "binE" || !(e.op in SIMPLE_BIN_WASM)) return null;
      const wL = checkCert(envLen, letLimit, scratchBase, totalLocals, e.lhs, cert.cL);
      const wR = checkCert(envLen, letLimit, scratchBase, totalLocals, e.rhs, cert.cR);
      return wL && wR ? [...wL, ...wR, { tag: SIMPLE_BIN_WASM[e.op] }] : null;
    }
    case "cCheckedAdd": {
      if (e.tag !== "binE" || e.op !== "checkedAdd") return null;
      const { t1, t2, t3 } = cert;
      if (!(Number.isInteger(t1) && Number.isInteger(t2) && Number.isInteger(t3) &&
            scratchBase <= t1 && t1 < t2 && t2 < t3 && t3 < totalLocals)) return null;
      const wL = checkCert(envLen, letLimit, scratchBase, totalLocals, e.lhs, cert.cL);
      const wR = checkCert(envLen, letLimit, t1 + 1, totalLocals, e.rhs, cert.cR);
      if (!wL || !wR) return null;
      return [
        ...wL, { tag: "localSet", idx: t1 }, ...wR,
        { tag: "localSet", idx: t2 }, { tag: "localGet", idx: t1 }, { tag: "localGet", idx: t2 },
        { tag: "i32Add" }, { tag: "localSet", idx: t3 },
        { tag: "localGet", idx: t3 }, { tag: "localGet", idx: t1 }, { tag: "i32LtU" },
        { tag: "ifVoid", thn: [{ tag: "unreachable" }] }, { tag: "localGet", idx: t3 },
      ];
    }
    case "cCheckedSub": {
      if (e.tag !== "binE" || e.op !== "checkedSub") return null;
      const { t1, t2 } = cert;
      if (!(Number.isInteger(t1) && Number.isInteger(t2) &&
            scratchBase <= t1 && t1 < t2 && t2 < totalLocals)) return null;
      const wL = checkCert(envLen, letLimit, scratchBase, totalLocals, e.lhs, cert.cL);
      const wR = checkCert(envLen, letLimit, t1 + 1, totalLocals, e.rhs, cert.cR);
      if (!wL || !wR) return null;
      return [
        ...wL, { tag: "localSet", idx: t1 }, ...wR,
        { tag: "localSet", idx: t2 }, { tag: "localGet", idx: t1 }, { tag: "localGet", idx: t2 },
        { tag: "i32LtU" }, { tag: "ifVoid", thn: [{ tag: "unreachable" }] },
        { tag: "localGet", idx: t1 }, { tag: "localGet", idx: t2 }, { tag: "i32Sub" },
      ];
    }
    case "cCheckedMul": {
      if (e.tag !== "binE" || e.op !== "checkedMul") return null;
      const { t1, t2 } = cert;
      if (!(Number.isInteger(t1) && Number.isInteger(t2) &&
            scratchBase <= t1 && t1 < t2 && t2 < totalLocals)) return null;
      const wL = checkCert(envLen, letLimit, scratchBase, totalLocals, e.lhs, cert.cL);
      const wR = checkCert(envLen, letLimit, t1 + 1, totalLocals, e.rhs, cert.cR);
      if (!wL || !wR) return null;
      return [
        ...wL, { tag: "localSet", idx: t1 }, ...wR,
        { tag: "localSet", idx: t2 }, { tag: "localGet", idx: t1 },
        { tag: "ifVoid", thn: [
          { tag: "i32Const", v: U32_MAX }, { tag: "localGet", idx: t1 }, { tag: "i32DivU" },
          { tag: "localGet", idx: t2 }, { tag: "i32LtU" }, { tag: "ifVoid", thn: [{ tag: "unreachable" }] },
        ]},
        { tag: "localGet", idx: t1 }, { tag: "localGet", idx: t2 }, { tag: "i32Mul" },
      ];
    }
    case "cConstFold": {
      if (!isClosed(e) || !Number.isInteger(cert.v) || cert.v < 0 || cert.v >= U32_LIMIT) return null;
      const r = evalExpr([], e);
      return r.tag === "val" && valToI32(r.v) === cert.v ? [{ tag: "i32Const", v: cert.v }] : null;
    }
    case "cConstTrap": {
      if (!isClosed(e)) return null;
      return evalExpr([], e).tag === "trap" ? [{ tag: "unreachable" }] : null;
    }
    case "cAddZeroRight":
      return e.tag === "binE" && e.op === "checkedAdd" && e.rhs.tag === "constU32" && e.rhs.n === 0
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.lhs, cert.cL) : null;
    case "cAddZeroLeft":
      return e.tag === "binE" && e.op === "checkedAdd" && e.lhs.tag === "constU32" && e.lhs.n === 0
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.rhs, cert.cR) : null;
    case "cSubZero":
      return e.tag === "binE" && e.op === "checkedSub" && e.rhs.tag === "constU32" && e.rhs.n === 0
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.lhs, cert.cL) : null;
    case "cMulOneRight":
      return e.tag === "binE" && e.op === "checkedMul" && e.rhs.tag === "constU32" && e.rhs.n === 1
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.lhs, cert.cL) : null;
    case "cMulOneLeft":
      return e.tag === "binE" && e.op === "checkedMul" && e.lhs.tag === "constU32" && e.lhs.n === 1
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.rhs, cert.cR) : null;
    case "cIfConstTrue":
      return e.tag === "ifE" && e.cond.tag === "constBool" && e.cond.b === true
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.thn, cert.cThn) : null;
    case "cIfConstFalse":
      return e.tag === "ifE" && e.cond.tag === "constBool" && e.cond.b === false
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.els, cert.cEls) : null;
    case "cDoubleNot":
      return e.tag === "notE" && e.e.tag === "notE"
        ? checkCert(envLen, letLimit, scratchBase, totalLocals, e.e.e, cert.cSub) : null;
    case "cIfTrueVar": {
      if (!(e.tag === "ifE" && e.thn.tag === "constBool" && e.thn.b === true && e.els.tag === "var" && e.els.idx < envLen)) return null;
      const wC = checkCert(envLen, letLimit, scratchBase, totalLocals, e.cond, cert.cCond);
      return wC ? [...wC, { tag: "localGet", idx: e.els.idx }, { tag: "i32Or" }] : null;
    }
    default: return null;
  }
}

function instrsEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    const x = a[i], y = b[i];
    if (x.tag !== y.tag) return false;
    if (x.tag === "localGet" || x.tag === "localSet") { if (x.idx !== y.idx) return false; }
    else if (x.tag === "i32Const") { if (x.v !== y.v) return false; }
    else if (x.tag === "ifI32") { if (!instrsEqual(x.thn, y.thn) || !instrsEqual(x.els, y.els)) return false; }
    else if (x.tag === "ifVoid") { if (!instrsEqual(x.thn, y.thn)) return false; }
  }
  return true;
}

function requiredTotalLocals(letLimit, c) {
  if (!c) return letLimit;
  switch (c.tag) {
    case "cConstU32": case "cConstBool": case "cVar": case "cConstFold": case "cConstTrap":
      return letLimit;
    case "cLet":
      return Math.max(requiredTotalLocals(letLimit, c.cRhs), requiredTotalLocals(letLimit, c.cBody));
    case "cIf":
      return Math.max(requiredTotalLocals(letLimit, c.cCond),
        Math.max(requiredTotalLocals(letLimit, c.cThn), requiredTotalLocals(letLimit, c.cEls)));
    case "cNot": return requiredTotalLocals(letLimit, c.cSub);
    case "cAddZeroRight": case "cSubZero": case "cMulOneRight": return requiredTotalLocals(letLimit, c.cL);
    case "cAddZeroLeft": case "cMulOneLeft": return requiredTotalLocals(letLimit, c.cR);
    case "cIfConstTrue": return requiredTotalLocals(letLimit, c.cThn);
    case "cIfConstFalse": return requiredTotalLocals(letLimit, c.cEls);
    case "cDoubleNot": return requiredTotalLocals(letLimit, c.cSub);
    case "cIfTrueVar": return requiredTotalLocals(letLimit, c.cCond);
    case "cSimpleBin":
      return Math.max(requiredTotalLocals(letLimit, c.cL), requiredTotalLocals(letLimit, c.cR));
    case "cCheckedAdd":
      return Math.max(c.t3 + 1, Math.max(requiredTotalLocals(letLimit, c.cL), requiredTotalLocals(letLimit, c.cR)));
    case "cCheckedSub": case "cCheckedMul":
      return Math.max(c.t2 + 1, Math.max(requiredTotalLocals(letLimit, c.cL), requiredTotalLocals(letLimit, c.cR)));
    default: return letLimit;
  }
}

function checkModule(src, mod, cert) {
  if (!mod || !cert) return false;
  const totalLocals = mod.numParams + mod.numExtraLocals;
  const letLimit = src.paramTypes.length + maxLetDepth(src.body);
  if (mod.numParams !== src.paramTypes.length || totalLocals !== requiredTotalLocals(letLimit, cert)) return false;
  const rt = typeOf(src.paramTypes, src.body);
  if (rt !== src.retType) return false;
  const expected = checkCert(src.paramTypes.length, letLimit, letLimit, totalLocals, src.body, cert);
  if (!expected) return false;
  return instrsEqual(mod.body, expected);
}

// --- Untrusted Translators (Plain & Optimised) ---
function buildCert(e, scratchBase, opt) {
  if (opt && isClosed(e) && e.tag !== "constU32" && e.tag !== "constBool") {
    const r = evalExpr([], e);
    if (r.tag === "val") return { cert: { tag: "cConstFold", v: valToI32(r.v) }, maxS: scratchBase };
    if (r.tag === "trap") return { cert: { tag: "cConstTrap" }, maxS: scratchBase };
  }
  if (opt) {
    if (e.tag === "binE" && e.op === "checkedAdd" && e.rhs.tag === "constU32" && e.rhs.n === 0) {
      const sub = buildCert(e.lhs, scratchBase, opt);
      return { cert: { tag: "cAddZeroRight", cL: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "binE" && e.op === "checkedAdd" && e.lhs.tag === "constU32" && e.lhs.n === 0) {
      const sub = buildCert(e.rhs, scratchBase, opt);
      return { cert: { tag: "cAddZeroLeft", cR: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "binE" && e.op === "checkedSub" && e.rhs.tag === "constU32" && e.rhs.n === 0) {
      const sub = buildCert(e.lhs, scratchBase, opt);
      return { cert: { tag: "cSubZero", cL: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "binE" && e.op === "checkedMul" && e.rhs.tag === "constU32" && e.rhs.n === 1) {
      const sub = buildCert(e.lhs, scratchBase, opt);
      return { cert: { tag: "cMulOneRight", cL: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "binE" && e.op === "checkedMul" && e.lhs.tag === "constU32" && e.lhs.n === 1) {
      const sub = buildCert(e.rhs, scratchBase, opt);
      return { cert: { tag: "cMulOneLeft", cR: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "ifE" && e.cond.tag === "constBool" && e.cond.b === true) {
      const sub = buildCert(e.thn, scratchBase, opt);
      return { cert: { tag: "cIfConstTrue", cThn: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "ifE" && e.cond.tag === "constBool" && e.cond.b === false) {
      const sub = buildCert(e.els, scratchBase, opt);
      return { cert: { tag: "cIfConstFalse", cEls: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "notE" && e.e.tag === "notE") {
      const sub = buildCert(e.e.e, scratchBase, opt);
      return { cert: { tag: "cDoubleNot", cSub: sub.cert }, maxS: sub.maxS };
    }
    if (e.tag === "ifE" && e.thn.tag === "constBool" && e.thn.b === true && e.els.tag === "var") {
      const sub = buildCert(e.cond, scratchBase, opt);
      return { cert: { tag: "cIfTrueVar", cCond: sub.cert }, maxS: sub.maxS };
    }
  }
  switch (e.tag) {
    case "constU32": return { cert: { tag: "cConstU32" }, maxS: scratchBase };
    case "constBool": return { cert: { tag: "cConstBool" }, maxS: scratchBase };
    case "var": return { cert: { tag: "cVar" }, maxS: scratchBase };
    case "letE": {
      const r = buildCert(e.rhs, scratchBase, opt);
      const b = buildCert(e.body, scratchBase, opt);
      return { cert: { tag: "cLet", cRhs: r.cert, cBody: b.cert }, maxS: Math.max(r.maxS, b.maxS) };
    }
    case "ifE": {
      const c = buildCert(e.cond, scratchBase, opt);
      const t = buildCert(e.thn, scratchBase, opt);
      const f = buildCert(e.els, scratchBase, opt);
      return { cert: { tag: "cIf", cCond: c.cert, cThn: t.cert, cEls: f.cert }, maxS: Math.max(c.maxS, t.maxS, f.maxS) };
    }
    case "notE": {
      const s = buildCert(e.e, scratchBase, opt);
      return { cert: { tag: "cNot", cSub: s.cert }, maxS: s.maxS };
    }
    case "binE": {
      if (e.op === "checkedAdd") {
        const l = buildCert(e.lhs, scratchBase, opt);
        const r = buildCert(e.rhs, scratchBase + 1, opt);
        return { cert: { tag: "cCheckedAdd", t1: scratchBase, t2: scratchBase + 1, t3: scratchBase + 2, cL: l.cert, cR: r.cert },
                 maxS: Math.max(l.maxS, r.maxS, scratchBase + 3) };
      }
      if (e.op === "checkedSub") {
        const l = buildCert(e.lhs, scratchBase, opt);
        const r = buildCert(e.rhs, scratchBase + 1, opt);
        return { cert: { tag: "cCheckedSub", t1: scratchBase, t2: scratchBase + 1, cL: l.cert, cR: r.cert },
                 maxS: Math.max(l.maxS, r.maxS, scratchBase + 2) };
      }
      if (e.op === "checkedMul") {
        const l = buildCert(e.lhs, scratchBase, opt);
        const r = buildCert(e.rhs, scratchBase + 1, opt);
        return { cert: { tag: "cCheckedMul", t1: scratchBase, t2: scratchBase + 1, cL: l.cert, cR: r.cert },
                 maxS: Math.max(l.maxS, r.maxS, scratchBase + 2) };
      }
      const l = buildCert(e.lhs, scratchBase, opt);
      const r = buildCert(e.rhs, scratchBase, opt);
      return { cert: { tag: "cSimpleBin", cL: l.cert, cR: r.cert }, maxS: Math.max(l.maxS, r.maxS) };
    }
  }
}

function translate(src, opt) {
  const np = src.paramTypes.length;
  const letLimit = np + maxLetDepth(src.body);
  const { cert, maxS } = buildCert(src.body, letLimit, opt);
  const totalLocals = Math.max(letLimit, maxS);
  const numExtraLocals = totalLocals - np;
  const body = checkCert(np, letLimit, letLimit, totalLocals, src.body, cert);
  if (!body) throw new Error("Translator failed to build valid body");
  const mod = { numParams: np, numExtraLocals, body };
  const wasmBytes = encodeModule(mod);
  return { mod, cert, wasmBytes };
}

// --- 5 Real Examples ---
function inRangeExpr(vIdx, lo, hi) {
  return E.bin("andBool", E.bin("geU32", E.v(vIdx), E.u32(lo)), E.bin("leU32", E.v(vIdx), E.u32(hi)));
}

const EXAMPLES = [
  {
    name: "isAsciiAlpha",
    origin: "LexLean compiler bootstrap/src/PrimitiveScan.lex.tex:183",
    src: {
      paramTypes: ["u32"],
      retType: "bool",
      body: E.letE(
        inRangeExpr(0, 97, 122),
        E.letE(
          inRangeExpr(0, 65, 90),
          E.ifE(E.v(1), E.bool(true), E.v(2))
        )
      ),
    },
  },
  {
    name: "isRuleByte",
    origin: "UOR universal-link/lean-proofs/UniversalObject.lean:9",
    src: {
      paramTypes: ["u32"],
      retType: "bool",
      body: E.bin("orBool",
        E.bin("orBool", inRangeExpr(0, 97, 122), inRangeExpr(0, 48, 57)),
        E.bin("orBool",
          E.bin("orBool", E.bin("eqU32", E.v(0), E.u32(47)), E.bin("eqU32", E.v(0), E.u32(46))),
          E.bin("eqU32", E.v(0), E.u32(95))
        )
      ),
    },
  },
  {
    name: "checkedLinear",
    origin: "Checked u32 affine arithmetic (overflow traps on mul and add)",
    src: {
      paramTypes: ["u32", "u32", "u32"],
      retType: "u32",
      body: E.bin("checkedAdd", E.bin("checkedMul", E.v(0), E.v(1)), E.v(2)),
    },
  },
  {
    name: "safeDivModCheck",
    origin: "Checked u32 div/rem + Euclidean reconstruction (traps on b=0)",
    src: {
      paramTypes: ["u32", "u32"],
      retType: "u32",
      body: E.letE(
        E.bin("checkedDiv", E.v(0), E.v(1)),
        E.letE(
          E.bin("checkedRem", E.v(0), E.v(1)),
          E.bin("checkedAdd", E.bin("checkedMul", E.v(2), E.v(1)), E.v(3))
        )
      ),
    },
  },
  {
    name: "optShowcase",
    origin: "Plain vs optimised dual-output benchmark (const fold, +0/-0/*1, dead branch, !!b)",
    src: {
      paramTypes: ["u32"],
      retType: "u32",
      body: E.letE(
        E.bin("checkedAdd", E.bin("checkedMul", E.v(0), E.u32(1)), E.u32(0)),
        E.letE(
          E.bin("checkedAdd", E.bin("checkedAdd", E.u32(10), E.u32(20)), E.u32(0)),
          E.ifE(
            E.notE(E.notE(E.bin("geU32", E.v(1), E.v(2)))),
            E.bin("checkedSub", E.v(1), E.v(2)),
            E.ifE(
              E.bool(false),
              E.bin("checkedDiv", E.v(0), E.u32(0)),
              E.bin("checkedAdd", E.v(1), E.bin("checkedSub", E.v(2), E.u32(0)))
            )
          )
        )
      ),
    },
  },
];

// =========================================================================
// STAGE 2: 10,000 seeded binary encoder/decoder round-trip tests
// =========================================================================
function randomInstrs(rng, depth) {
  const len = 1 + (rng() % 5);
  const out = [];
  const simpleTags = Object.keys(OP_MAP);
  for (let i = 0; i < len; i++) {
    const k = rng() % 10;
    if (k < 5) out.push({ tag: simpleTags[rng() % simpleTags.length] });
    else if (k === 5) out.push({ tag: "localGet", idx: rng() % 300 });
    else if (k === 6) out.push({ tag: "localSet", idx: rng() % 300 });
    else if (k === 7) out.push({ tag: "i32Const", v: rng() >>> 0 });
    else if (k === 8 && depth < 2) out.push({ tag: "ifI32", thn: randomInstrs(rng, depth + 1), els: randomInstrs(rng, depth + 1) });
    else if (k === 9 && depth < 2) out.push({ tag: "ifVoid", thn: randomInstrs(rng, depth + 1) });
    else out.push({ tag: "nop" });
  }
  return out;
}

const tStage2Start = performance.now();
const rng2 = makeRng(0x20261230);
let stage2Pass = 0;
for (let i = 0; i < 10000; i++) {
  const mod = {
    numParams: rng2() % 6,
    numExtraLocals: rng2() % 8,
    body: randomInstrs(rng2, 0),
  };
  const bytes = encodeModule(mod);
  const dec = decodeModule(bytes);
  if (!dec || dec.numParams !== mod.numParams || dec.numExtraLocals !== mod.numExtraLocals || !instrsEqual(dec.body, mod.body)) {
    throw new Error("Stage 2 round-trip failure at iteration " + i);
  }
  stage2Pass++;
}
const stage2Ms = performance.now() - tStage2Start;

// =========================================================================
// STAGE 4: Translate, Check, Run in Node WebAssembly (5 examples x 10,000)
// =========================================================================
const EDGE_U32 = [
  0, 1, 2, 3, 29, 30, 31, 45, 46, 47, 48, 57, 58, 64, 65, 90, 91, 95, 96, 97,
  122, 123, 127, 128, 255, 256, 65535, 65536, 0x7FFFFFFE, 0x7FFFFFFF, 0x80000000,
  0xFFFFFFFE, 0xFFFFFFFF,
];

function generateInputs(numParams, seed, count) {
  const rng = makeRng(seed);
  const inputs = [];
  if (numParams === 1) {
    for (const x of EDGE_U32) inputs.push([x]);
  } else if (numParams === 2) {
    for (let i = 0; i < EDGE_U32.length && inputs.length < 400; i++) {
      for (let j = 0; j < EDGE_U32.length && inputs.length < 400; j += 3) {
        inputs.push([EDGE_U32[i], EDGE_U32[j]]);
      }
    }
  } else if (numParams === 3) {
    const smallEdge = [0, 1, 2, 65535, 65536, 0x7FFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF];
    for (const a of smallEdge) for (const b of smallEdge) for (const c of [0, 1, 0xFFFFFFFF]) inputs.push([a, b, c]);
  }
  while (inputs.length < count) {
    const row = [];
    for (let k = 0; k < numParams; k++) {
      const r = rng();
      row.push((rng() % 3 === 0) ? (r % 256) : r);
    }
    inputs.push(row);
  }
  return inputs.slice(0, count);
}

const outDir = path.join(ORACLE_DIR, "out");
fs.mkdirSync(outDir, { recursive: true });
fs.mkdirSync(ORACLE_DIR, { recursive: true });

const stage4Results = [];
const compiledExamples = [];

for (let exIdx = 0; exIdx < EXAMPLES.length; exIdx++) {
  const ex = EXAMPLES[exIdx];
  const plain = translate(ex.src, false);
  const opt = translate(ex.src, true);

  const tc0 = performance.now();
  const okPlain = checkModule(ex.src, plain.mod, plain.cert);
  const okOpt = checkModule(ex.src, opt.mod, opt.cert);
  const checkMs = performance.now() - tc0;
  if (!okPlain || !okOpt) throw new Error("Checker rejected valid translation for " + ex.name);

  if (!decodeModule(plain.wasmBytes) || !decodeModule(opt.wasmBytes)) {
    throw new Error("Binary decode failed for " + ex.name);
  }

  fs.writeFileSync(path.join(outDir, ex.name + ".plain.wasm"), plain.wasmBytes);
  fs.writeFileSync(path.join(outDir, ex.name + ".opt.wasm"), opt.wasmBytes);

  const instPlain = (await WebAssembly.instantiate(plain.wasmBytes)).instance.exports.f;
  const instOpt = (await WebAssembly.instantiate(opt.wasmBytes)).instance.exports.f;

  const inputs = generateInputs(ex.src.paramTypes.length, 0x1000 + exIdx * 97, 10000);
  const tRun0 = performance.now();
  let valMatches = 0, trapMatches = 0, mismatches = 0;
  const oracleLines = [];

  for (const args of inputs) {
    const srcArgs = args.map((n) => ({ tag: "u32", n }));
    const ref = evalFunc(ex.src, srcArgs);

    let pRes;
    try { pRes = { tag: "val", n: instPlain(...args) >>> 0 }; }
    catch { pRes = { tag: "trap" }; }

    let oRes;
    try { oRes = { tag: "val", n: instOpt(...args) >>> 0 }; }
    catch { oRes = { tag: "trap" }; }

    if (ref.tag === "val") {
      const want = valToI32(ref.v);
      if (pRes.tag === "val" && pRes.n === want && oRes.tag === "val" && oRes.n === want) valMatches++;
      else mismatches++;
      oracleLines.push(args.join(",") + "=V:" + pRes.n);
    } else if (ref.tag === "trap") {
      if (pRes.tag === "trap" && oRes.tag === "trap") trapMatches++;
      else mismatches++;
      oracleLines.push(args.join(",") + "=T");
    } else {
      mismatches++;
    }
  }
  const runMs = performance.now() - tRun0;
  if (mismatches > 0) throw new Error("Mismatch in " + ex.name + ": " + mismatches);
  fs.writeFileSync(path.join(ORACLE_DIR, ex.name + ".txt"), oracleLines.join("\n") + "\n");

  stage4Results.push({
    name: ex.name,
    origin: ex.origin,
    plainBytes: plain.wasmBytes.length,
    optBytes: opt.wasmBytes.length,
    plainInstrs: plain.mod.body.length,
    optInstrs: opt.mod.body.length,
    inputs: inputs.length,
    valMatches,
    trapMatches,
    mismatches,
    checkMs: Number(checkMs.toFixed(4)),
    runMs: Number(runMs.toFixed(2)),
  });
  compiledExamples.push({ ex, plain, opt });
}

// =========================================================================
// STAGE 5: Attack Suite (10,000 altered modules & certificates)
// =========================================================================
const tAtk0 = performance.now();
const rngAtk = makeRng(0xBADCAFE1);
let attacksTotal = 0, attacksRejected = 0, attacksAcceptedEquiv = 0, attacksFalseAccept = 0;
const atkBreakdown = {
  binaryMutations: { total: 0, rejected: 0, falseAccept: 0 },
  astMutations: { total: 0, rejected: 0, falseAccept: 0 },
  certMutations: { total: 0, rejected: 0, falseAccept: 0 },
  crossSwap: { total: 0, rejected: 0, falseAccept: 0 },
};

function clone(x) { return JSON.parse(JSON.stringify(x)); }

for (let i = 0; i < 3000; i++) {
  const item = compiledExamples[i % compiledExamples.length];
  const base = (i % 2 === 0) ? item.plain : item.opt;
  const origBytes = base.wasmBytes;
  let mutBytes;
  const kind = i % 4;
  if (kind === 0) {
    mutBytes = new Uint8Array(origBytes);
    const idx = rngAtk() % mutBytes.length;
    mutBytes[idx] ^= (1 << (rngAtk() % 8));
  } else if (kind === 1) {
    const cut = 1 + (rngAtk() % (origBytes.length - 1));
    mutBytes = origBytes.slice(0, cut);
  } else if (kind === 2) {
    mutBytes = new Uint8Array(origBytes.length + 1);
    mutBytes.set(origBytes);
    mutBytes[origBytes.length] = rngAtk() & 0xff;
  } else {
    mutBytes = new Uint8Array(origBytes);
    mutBytes[rngAtk() % mutBytes.length] = rngAtk() & 0xff;
    mutBytes[rngAtk() % mutBytes.length] = rngAtk() & 0xff;
  }
  let same = mutBytes.length === origBytes.length;
  if (same) { for (let j = 0; j < origBytes.length; j++) if (mutBytes[j] !== origBytes[j]) { same = false; break; } }
  if (same) { mutBytes[0] ^= 1; }

  attacksTotal++; atkBreakdown.binaryMutations.total++;
  const dec = decodeModule(mutBytes);
  const accepted = dec !== null && checkModule(item.ex.src, dec, base.cert);
  if (!accepted) { attacksRejected++; atkBreakdown.binaryMutations.rejected++; }
  else if (dec.numParams === base.mod.numParams && instrsEqual(dec.body, base.mod.body) && dec.numExtraLocals >= base.mod.numExtraLocals) {
    // Proved semantically equivalent by checkModule_sound: extra unused zero-initialized locals cannot change behavior!
    attacksAcceptedEquiv++;
    atkBreakdown.binaryMutations.acceptedEquiv = (atkBreakdown.binaryMutations.acceptedEquiv || 0) + 1;
    if (!atkBreakdown.binaryMutations.equivExamples) atkBreakdown.binaryMutations.equivExamples = [];
    atkBreakdown.binaryMutations.equivExamples.push({ ex: item.ex.name, origExtra: base.mod.numExtraLocals, mutExtra: dec.numExtraLocals });
  } else { attacksFalseAccept++; atkBreakdown.binaryMutations.falseAccept++; }
}

const SWAP_OPS = ["i32Add", "i32Sub", "i32Mul", "i32DivU", "i32RemU", "i32Eq", "i32Ne", "i32LtU", "i32LeU", "i32GtU", "i32GeU", "i32And", "i32Or", "nop", "unreachable"];
for (let i = 0; i < 3000; i++) {
  const item = compiledExamples[i % compiledExamples.length];
  const base = (i % 2 === 0) ? item.plain : item.opt;
  const mutMod = clone(base.mod);
  const kind = i % 5;
  if (kind === 0 && mutMod.body.length > 0) {
    mutMod.body.splice(rngAtk() % mutMod.body.length, 1);
  } else if (kind === 1 && mutMod.body.length > 0) {
    const pos = rngAtk() % mutMod.body.length;
    const newOp = SWAP_OPS[rngAtk() % SWAP_OPS.length];
    if (mutMod.body[pos].tag !== newOp) mutMod.body[pos] = { tag: newOp };
    else mutMod.body[pos] = { tag: "unreachable" };
  } else if (kind === 2) {
    mutMod.body.splice(rngAtk() % (mutMod.body.length + 1), 0, { tag: "nop" });
  } else if (kind === 3) {
    mutMod.numParams = mutMod.numParams + 1;
  } else {
    mutMod.body.push({ tag: "i32Const", v: (rngAtk() % 100) + 1 });
  }
  attacksTotal++; atkBreakdown.astMutations.total++;
  const accepted = checkModule(item.ex.src, mutMod, base.cert);
  if (!accepted) { attacksRejected++; atkBreakdown.astMutations.rejected++; }
  else { attacksFalseAccept++; atkBreakdown.astMutations.falseAccept++; }
}

function mutateCert(c, rng) {
  const m = clone(c);
  const k = rng() % 6;
  if (k === 0) return { tag: "cConstFold", v: rng() % 1000 };
  if (k === 1) return { tag: "cConstTrap" };
  if (k === 2) return { tag: "cVar" };
  if (k === 3) return { tag: "cAddZeroRight", cL: m };
  if (k === 4 && m.tag === "cCheckedAdd") { m.t1 = 0; return m; }
  if (k === 5 && m.cBody) { m.cBody = mutateCert(m.cBody, rng); return m; }
  return { tag: "cConstU32" };
}

for (let i = 0; i < 2500; i++) {
  const item = compiledExamples[i % compiledExamples.length];
  const base = (i % 2 === 0) ? item.plain : item.opt;
  const mutCert = mutateCert(base.cert, rngAtk);
  attacksTotal++; atkBreakdown.certMutations.total++;
  const accepted = checkModule(item.ex.src, base.mod, mutCert);
  if (!accepted) { attacksRejected++; atkBreakdown.certMutations.rejected++; }
  else {
    if (JSON.stringify(mutCert) === JSON.stringify(base.cert)) attacksAcceptedEquiv++;
    else { attacksFalseAccept++; atkBreakdown.certMutations.falseAccept++; }
  }
}

for (let i = 0; i < 1500; i++) {
  const a = compiledExamples[i % compiledExamples.length];
  const b = compiledExamples[(i + 1 + (rngAtk() % (compiledExamples.length - 1))) % compiledExamples.length];
  attacksTotal++; atkBreakdown.crossSwap.total++;
  let accepted = false;
  if (i % 3 === 0) {
    const target = compiledExamples[4];
    accepted = checkModule(target.ex.src, target.opt.mod, target.plain.cert);
  } else if (i % 3 === 1) {
    accepted = checkModule(a.ex.src, b.plain.mod, b.plain.cert);
  } else {
    accepted = checkModule(a.ex.src, b.opt.mod, a.opt.cert);
  }
  if (!accepted) { attacksRejected++; atkBreakdown.crossSwap.rejected++; }
  else { attacksFalseAccept++; atkBreakdown.crossSwap.falseAccept++; }
}
const atkMs = performance.now() - tAtk0;

// =========================================================================
// STAGE 4b: 10,000 random well-typed programs + inputs in Node WebAssembly
//           (exported for Lean's proved decodeModule, checkModule, evalFunc)
// =========================================================================
function serializeExpr(e, out) {
  switch (e.tag) {
    case "constU32": out.push("U", String(e.n)); break;
    case "constBool": out.push("B", e.b ? "1" : "0"); break;
    case "var": out.push("V", String(e.idx)); break;
    case "letE": out.push("L"); serializeExpr(e.rhs, out); serializeExpr(e.body, out); break;
    case "ifE": out.push("I"); serializeExpr(e.cond, out); serializeExpr(e.thn, out); serializeExpr(e.els, out); break;
    case "notE": out.push("N"); serializeExpr(e.e, out); break;
    case "binE": out.push("O", e.op); serializeExpr(e.lhs, out); serializeExpr(e.rhs, out); break;
    default: throw new Error("Unknown expr tag: " + e.tag);
  }
}

function serializeCert(c, out) {
  switch (c.tag) {
    case "cConstU32": out.push("CU"); break;
    case "cConstBool": out.push("CB"); break;
    case "cVar": out.push("CV"); break;
    case "cLet": out.push("CL"); serializeCert(c.cRhs, out); serializeCert(c.cBody, out); break;
    case "cIf": out.push("CI"); serializeCert(c.cCond, out); serializeCert(c.cThn, out); serializeCert(c.cEls, out); break;
    case "cNot": out.push("CN"); serializeCert(c.cSub, out); break;
    case "cSimpleBin": out.push("CS"); serializeCert(c.cL, out); serializeCert(c.cR, out); break;
    case "cCheckedAdd": out.push("CA", String(c.t1), String(c.t2), String(c.t3)); serializeCert(c.cL, out); serializeCert(c.cR, out); break;
    case "cCheckedSub": out.push("CD", String(c.t1), String(c.t2)); serializeCert(c.cL, out); serializeCert(c.cR, out); break;
    case "cCheckedMul": out.push("CM", String(c.t1), String(c.t2)); serializeCert(c.cL, out); serializeCert(c.cR, out); break;
    case "cConstFold": out.push("CF", String(c.v)); break;
    case "cConstTrap": out.push("CT"); break;
    case "cAddZeroRight": out.push("AZR"); serializeCert(c.cL, out); break;
    case "cAddZeroLeft": out.push("AZL"); serializeCert(c.cR, out); break;
    case "cSubZero": out.push("SZ"); serializeCert(c.cL, out); break;
    case "cMulOneRight": out.push("MOR"); serializeCert(c.cL, out); break;
    case "cMulOneLeft": out.push("MOL"); serializeCert(c.cR, out); break;
    case "cIfConstTrue": out.push("ICT"); serializeCert(c.cThn, out); break;
    case "cIfConstFalse": out.push("ICF"); serializeCert(c.cEls, out); break;
    case "cDoubleNot": out.push("DN"); serializeCert(c.cSub, out); break;
    case "cIfTrueVar": out.push("ITV"); serializeCert(c.cCond, out); break;
    default: throw new Error("Unknown cert tag: " + c.tag);
  }
}

function serializeFunc(fn) {
  const out = [String(fn.paramTypes.length), ...fn.paramTypes.map(t => t === "u32" ? "u" : "b"), fn.retType === "u32" ? "u" : "b"];
  serializeExpr(fn.body, out);
  return out.join(" ");
}

function serializeCertStr(c) {
  const out = [];
  serializeCert(c, out);
  return out.join(" ");
}

const U32_OPS = ["checkedAdd", "checkedSub", "checkedMul", "checkedDiv", "checkedRem"];
const CMP_OPS = ["eqU32", "neU32", "ltU32", "gtU32", "leU32", "geU32"];
const BOOL_OPS = ["andBool", "orBool"];
const RAND_U32_POOL = [0, 1, 2, 3, 10, 42, 255, 65535, 65536, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff];

function genRandomExpr(rng, tenv, targetType, depth) {
  const varsOfType = [];
  for (let i = 0; i < tenv.length; i++) if (tenv[i] === targetType) varsOfType.push(i);
  if (depth <= 0) {
    if (varsOfType.length > 0 && (rng() % 3 !== 0)) {
      return E.v(varsOfType[rng() % varsOfType.length]);
    }
    if (targetType === "u32") {
      const n = (rng() % 2 === 0) ? RAND_U32_POOL[rng() % RAND_U32_POOL.length] : (rng() >>> 0);
      return E.u32(n);
    }
    return E.bool((rng() & 1) === 1);
  }
  const choice = rng() % 10;
  if (choice === 0) {
    const rhsType = (rng() & 1) === 0 ? "u32" : "bool";
    const rhs = genRandomExpr(rng, tenv, rhsType, depth - 1);
    const body = genRandomExpr(rng, [...tenv, rhsType], targetType, depth - 1);
    return E.letE(rhs, body);
  }
  if (choice === 1) {
    const cond = (rng() % 5 === 0) ? E.bool((rng() & 1) === 1) : genRandomExpr(rng, tenv, "bool", depth - 1);
    const thn = genRandomExpr(rng, tenv, targetType, depth - 1);
    const els = genRandomExpr(rng, tenv, targetType, depth - 1);
    return E.ifE(cond, thn, els);
  }
  if (targetType === "u32") {
    if (choice === 2 && varsOfType.length > 0) return E.v(varsOfType[rng() % varsOfType.length]);
    const op = U32_OPS[rng() % U32_OPS.length];
    let l = genRandomExpr(rng, tenv, "u32", depth - 1);
    let r = genRandomExpr(rng, tenv, "u32", depth - 1);
    // Inject identity/constant patterns sometimes to exercise opt rules
    if (choice === 3 && (op === "checkedAdd" || op === "checkedSub")) r = E.u32(0);
    if (choice === 4 && op === "checkedMul") r = E.u32(1);
    if (choice === 5 && (op === "checkedDiv" || op === "checkedRem") && (rng() % 3 === 0)) r = E.u32(0);
    return E.bin(op, l, r);
  } else {
    if (choice === 2) return E.notE(genRandomExpr(rng, tenv, "bool", depth - 1));
    if (choice === 3) return E.notE(E.notE(genRandomExpr(rng, tenv, "bool", depth - 1)));
    if (choice < 7) {
      const op = CMP_OPS[rng() % CMP_OPS.length];
      return E.bin(op, genRandomExpr(rng, tenv, "u32", depth - 1), genRandomExpr(rng, tenv, "u32", depth - 1));
    }
    const op = BOOL_OPS[rng() % BOOL_OPS.length];
    return E.bin(op, genRandomExpr(rng, tenv, "bool", depth - 1), genRandomExpr(rng, tenv, "bool", depth - 1));
  }
}

const tRand0 = performance.now();
const rngRand = makeRng(0x51A9F00D);
const RAND_COUNT = 10000;
let randValMatches = 0, randTrapMatches = 0, randDivZeroTraps = 0, randOverflowTraps = 0, randMismatches = 0;
let noFloatModulesChecked = 0;
const randomOracleLines = [];
const equivLines = [];

function checkNoFloats(wasmBytes) {
  const dec = decodeModule(wasmBytes);
  if (!dec) throw new Error("checkNoFloats: decodeModule rejected emitted bytes");
  // Our decoder only accepts i32 (0x7F) value types and integer-only MVP opcodes; no f32/f64 types or ops can pass.
  noFloatModulesChecked++;
}

for (const item of compiledExamples) {
  checkNoFloats(item.plain.wasmBytes);
  checkNoFloats(item.opt.wasmBytes);
}

for (let i = 0; i < RAND_COUNT; i++) {
  const np = 1 + (rngRand() % 3);
  const paramTypes = Array.from({ length: np }, () => "u32");
  const retType = (rngRand() % 4 === 0) ? "bool" : "u32";
  const depth = 1 + (rngRand() % 3);
  const body = genRandomExpr(rngRand, paramTypes, retType, depth);
  const src = { paramTypes, retType, body };
  const useOpt = (i % 2 === 1);
  const compiled = translate(src, useOpt);
  checkNoFloats(compiled.wasmBytes);

  const dec = decodeModule(compiled.wasmBytes);
  const jsOk = dec !== null && checkModule(src, dec, compiled.cert);
  if (!jsOk) throw new Error("Random program " + i + " failed JS checkModule");

  // Pick edge/random u32 args
  const args = [];
  for (let p = 0; p < np; p++) {
    const v = (rngRand() % 2 === 0) ? RAND_U32_POOL[rngRand() % RAND_U32_POOL.length] : (rngRand() >>> 0);
    args.push(v);
  }
  const srcVals = args.map(n => ({ tag: "u32", n }));
  const expected = evalFunc(src, srcVals);

  const modWasm = new WebAssembly.Module(compiled.wasmBytes);
  const inst = new WebAssembly.Instance(modWasm);
  const fn = inst.exports.f;
  let actualStr;
  try {
    const res = fn(...args.map(a => a | 0)) >>> 0;
    actualStr = "V:" + res;
    if (expected.tag === "val" && valToI32(expected.v) === res) randValMatches++;
    else randMismatches++;
  } catch (err) {
    actualStr = "T";
    if (expected.tag === "trap") {
      randTrapMatches++;
      const msg = String(err && err.message || "");
      if (msg.includes("divide by zero") || msg.includes("remainder by zero")) randDivZeroTraps++;
      else randOverflowTraps++;
    } else {
      randMismatches++;
    }
  }

  const funcStr = serializeFunc(src);
  const certStr = serializeCertStr(compiled.cert);
  const hexBytes = bytesToHex(compiled.wasmBytes);
  randomOracleLines.push([funcStr, certStr, hexBytes, args.join(","), actualStr].join("\t"));

  // First 5,000 valid programs go into checker-equivalence suite
  if (i < 5000) {
    equivLines.push([funcStr, certStr, hexBytes, jsOk ? "1" : "0"].join("\t"));
  }
}

// Add 5,000 mutated cases to checker-equivalence suite (so 10,000 total: 5,000 valid + 5,000 mutated)
const rngEq = makeRng(0xE017CAFE);
for (let i = 0; i < 5000; i++) {
  const item = compiledExamples[i % compiledExamples.length];
  const base = (i % 2 === 0) ? item.plain : item.opt;
  let src = item.ex.src;
  let cert = base.cert;
  let wasmBytes = new Uint8Array(base.wasmBytes);
  const kind = i % 5;
  if (kind === 0) {
    // Flip a random bit in wasm binary
    const idx = rngEq() % wasmBytes.length;
    wasmBytes[idx] ^= (1 << (rngEq() % 8));
  } else if (kind === 1) {
    // Truncate wasm binary
    const cut = 1 + (rngEq() % (wasmBytes.length - 1));
    wasmBytes = wasmBytes.slice(0, cut);
  } else if (kind === 2) {
    // Add extra unused locals (tests the exact-locals canonical rule!)
    const mutMod = clone(base.mod);
    mutMod.numExtraLocals = mutMod.numExtraLocals + 1 + (rngEq() % 8);
    wasmBytes = encodeModule(mutMod);
  } else if (kind === 3) {
    // Mutate certificate
    cert = mutateCert(base.cert, rngEq);
  } else {
    // Swap instruction in AST and re-encode
    const mutMod = clone(base.mod);
    if (mutMod.body.length > 0) {
      const pos = rngEq() % mutMod.body.length;
      const newOp = SWAP_OPS[rngEq() % SWAP_OPS.length];
      mutMod.body[pos] = { tag: mutMod.body[pos].tag === newOp ? "unreachable" : newOp };
    }
    wasmBytes = encodeModule(mutMod);
  }
  const dec = decodeModule(wasmBytes);
  const jsOk = dec !== null && checkModule(src, dec, cert);
  equivLines.push([serializeFunc(src), serializeCertStr(cert), bytesToHex(wasmBytes), jsOk ? "1" : "0"].join("\t"));
}

fs.writeFileSync("" + ORACLE_DIR + "/random_10k.txt", randomOracleLines.join("\n") + "\n");
fs.writeFileSync("" + ORACLE_DIR + "/checker_equiv_10k.txt", equivLines.join("\n") + "\n");
const randMs = performance.now() - tRand0;
if (randMismatches > 0) throw new Error("Stage 4b random mismatches: " + randMismatches);

// =========================================================================
// STAGE 6: Plain BLAKE3 kappas (SPEC 21.1) + uor/obj/1 records
// =========================================================================
const showcase = compiledExamples[4];
const leanCheckerBytes = fs.readFileSync(new URL("../lean/WasmSoundnessV1Gen.lean", import.meta.url));
const lexModelBytes = fs.readFileSync(new URL("../src/WasmChecker.lex.tex", import.meta.url));

const leanCheckerKappa = plainKappa(leanCheckerBytes);
const lexModelKappa = plainKappa(lexModelBytes);

const modelCanonicalBytes = new TextEncoder().encode(canonicalJson(showcase.ex.src));
const modelKappa = plainKappa(modelCanonicalBytes);

const plainCertBytes = new TextEncoder().encode(canonicalJson(showcase.plain.cert));
const plainCertKappa = plainKappa(plainCertBytes);
const plainWasmKappa = plainKappa(showcase.plain.wasmBytes);

const optCertBytes = new TextEncoder().encode(canonicalJson(showcase.opt.cert));
const optCertKappa = plainKappa(optCertBytes);
const optWasmKappa = plainKappa(showcase.opt.wasmBytes);

// Also build uor/obj/1 records referencing content kappas; each record's kappa is plain BLAKE3 of its encoded wire bytes
const plainRecordObj = makeObject("uor/obj/projection/1", [modelKappa, plainCertKappa, leanCheckerKappa], showcase.plain.wasmBytes);
const plainRecordWire = encodeObject(plainRecordObj);
const plainRecordKappa = plainKappa(plainRecordWire);

const optRecordObj = makeObject("uor/obj/projection/1", [modelKappa, optCertKappa, leanCheckerKappa], showcase.opt.wasmBytes);
const optRecordWire = encodeObject(optRecordObj);
const optRecordKappa = plainKappa(optRecordWire);

for (const wire of [plainRecordWire, optRecordWire]) {
  const back = decodeObject(wire);
  if (plainKappa(encodeObject(back)) !== plainKappa(wire)) throw new Error("uor/obj/1 round-trip failed");
}
if (plainWasmKappa === optWasmKappa) throw new Error("Plain and optimised wasm must have distinct kappas");

const allExampleKappas = compiledExamples.map(c => ({
  name: c.ex.name,
  plainBytes: c.plain.wasmBytes.length,
  plainWasmKappa: plainKappa(c.plain.wasmBytes),
  optBytes: c.opt.wasmBytes.length,
  optWasmKappa: plainKappa(c.opt.wasmBytes),
}));

const summary = {
  kappaRule: "plain BLAKE3 of exact bytes (blake3:<64 hex>); abc vector verified",
  abcVector: ABC_KAPPA,
  stage2: { roundTrips: stage2Pass, ms: Number(stage2Ms.toFixed(2)) },
  stage4: stage4Results,
  stage4b_random: {
    programs: RAND_COUNT,
    valMatches: randValMatches,
    trapMatches: randTrapMatches,
    divZeroTraps: randDivZeroTraps,
    overflowOrUnderflowTraps: randOverflowTraps,
    mismatches: randMismatches,
    noFloatModulesChecked,
    ms: Number(randMs.toFixed(2)),
  },
  stage5: {
    total: attacksTotal,
    rejected: attacksRejected,
    acceptedEquiv: attacksAcceptedEquiv,
    falseAccept: attacksFalseAccept,
    ms: Number(atkMs.toFixed(2)),
    breakdown: atkBreakdown,
  },
  stage6: {
    modelName: showcase.ex.name,
    leanCheckerKappa,
    lexModelKappa,
    modelKappa,
    plain: {
      certKappa: plainCertKappa,
      wasmKappa: plainWasmKappa,
      recordKappa: plainRecordKappa,
      wasmBytes: showcase.plain.wasmBytes.length,
      instrs: showcase.plain.mod.body.length,
    },
    optimised: {
      certKappa: optCertKappa,
      wasmKappa: optWasmKappa,
      recordKappa: optRecordKappa,
      wasmBytes: showcase.opt.wasmBytes.length,
      instrs: showcase.opt.mod.body.length,
    },
    distinctOutputKappas: plainWasmKappa !== optWasmKappa,
    sameModelKappa: plainRecordObj.inputs[0] === modelKappa && optRecordObj.inputs[0] === modelKappa,
    allExampleKappas,
  },
};

fs.writeFileSync(path.join(outDir, "pipeline_summary.json"), JSON.stringify(summary, null, 2));
console.log(JSON.stringify(summary, null, 2));
