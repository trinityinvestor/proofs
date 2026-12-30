// Final Byte Format (DECIDED 00:36, Option A: One Address Rule)
//
// kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x))
//
// 1. Content (claims, proofs, files, produced bytes, chunks) is stored and addressed
//    as its plain bytes, NO envelope around content.
//    Same rule as LexLean SPEC 21.1 and PrismPM ADR-018:
//    contentKappa("abc") === "blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
//
// 2. The record { rule, inputs, output } says what was done to content.
//    It names content (or other records) by their 32-byte BLAKE3 digests.
//    The record's own kappa is BLAKE3 of its encoded bytes:
//      "UOR\x01" (4 bytes)
//      || u32be(rule.length) || ruleAsciiBytes
//      || u32be(inputs.length) || inputs[0..n-1] (32 raw bytes each)
//      || u32be(output.length) || outputBytes
//    No trailing bytes. Every other byte form is refused. Bijection proved in Lean 4.
//
// 3. Readers ALWAYS state whether they expect KIND.CONTENT or KIND.RECORD.
//    Plain content bytes are never treated as a record just because they parse as one.
//
// 4. Canonical JSON sorts keys by UTF-8 bytes (matching LexLean and PrismPM).

import { blake3, bytesToHex, hexToBytesStrict } from "./blake3.mjs";

export const MAGIC = new Uint8Array([0x55, 0x4f, 0x52, 0x01]); // "UOR\x01"
export const RULE_RE = /^[a-z0-9/._]{1,256}$/;
export const KAPPA_RE = /^blake3:[0-9a-f]{64}$/;
export const MAX_INPUTS = 1024;
export const MAX_OUTPUT_BYTES = 16 * 1024 * 1024;
export const DEFAULT_CHUNK_BYTES = 262144; // 256 KiB
export const DEFAULT_FANOUT = 1024;
export const DEFAULT_MAX_WALK_BYTES = 64 * 1024 * 1024; // 64 MiB default DAG walk cap

export const KIND = Object.freeze({
  CONTENT: "content",
  RECORD: "record",
});

export function assertExpectedKind(expect) {
  if (expect !== KIND.CONTENT && expect !== KIND.RECORD) {
    throw new Error("INVALID_EXPECTED_KIND");
  }
  return expect;
}

// Swappable hasher hook (for native/SIMD/WASM BLAKE3)
let _hashFn = blake3;
export function setHasher(fn) {
  if (typeof fn !== "function") throw new Error("INVALID_HASHER");
  _hashFn = fn;
}
export function getHasher() { return _hashFn; }
export function hashBytes(bytes) { return _hashFn(bytes); }

export const RULES = Object.freeze({
  RULE: "uor/obj/rule/1",
  REGISTRY: "uor/obj/registry/1",
  LINK: "uor/obj/link/1",
  EVIDENCE: "uor/obj/evidence/1",
  VERDICT: "uor/obj/verdict/1",
  CHUNK_LIST: "uor/obj/chunk_list/1",
  CHUNK_BRANCH: "uor/obj/chunk_branch/1",
  REUSE_KEY: "uor/reuse/key/1",
});

export function parseKappaStrict(k) {
  if (typeof k !== "string" || !KAPPA_RE.test(k)) {
    throw new Error("NON_CANONICAL_KAPPA");
  }
  return hexToBytesStrict(k.slice(7));
}

export function formatKappa(digest32) {
  if (!(digest32 instanceof Uint8Array) || digest32.length !== 32) {
    throw new Error("INVALID_DIGEST_LENGTH");
  }
  return "blake3:" + bytesToHex(digest32);
}

/** Raw-byte content kappa: blake3:<64 hex> over exact bytes (LexLean SPEC 21.1 & PrismPM ADR-018). */
export function contentKappa(bytes) {
  const u8 = bytes instanceof Uint8Array ? bytes : new TextEncoder().encode(String(bytes));
  return formatKappa(_hashFn(u8));
}

export function kappaOfBytes(bytes) {
  if (!(bytes instanceof Uint8Array)) throw new Error("EXPECTED_UINT8ARRAY");
  return formatKappa(_hashFn(bytes));
}

export function validateObject(obj) {
  if (!obj || typeof obj !== "object" || Array.isArray(obj)) {
    throw new Error("INVALID_OBJECT");
  }
  const keys = Object.keys(obj);
  if (keys.length !== 3 || keys[0] !== "rule" || keys[1] !== "inputs" || keys[2] !== "output") {
    throw new Error("NON_CANONICAL_KEYS");
  }
  if (typeof obj.rule !== "string" || !RULE_RE.test(obj.rule)) {
    throw new Error("NON_CANONICAL_RULE");
  }
  if (!Array.isArray(obj.inputs) || obj.inputs.length > MAX_INPUTS) {
    throw new Error("INVALID_INPUTS");
  }
  for (const inp of obj.inputs) {
    if (typeof inp !== "string" || !KAPPA_RE.test(inp)) {
      throw new Error("NON_CANONICAL_KAPPA");
    }
  }
  if (!(obj.output instanceof Uint8Array) || obj.output.length > MAX_OUTPUT_BYTES) {
    throw new Error("INVALID_OUTPUT");
  }
}

function writeU32BE(buf, offset, val) {
  buf[offset] = (val >>> 24) & 0xff;
  buf[offset + 1] = (val >>> 16) & 0xff;
  buf[offset + 2] = (val >>> 8) & 0xff;
  buf[offset + 3] = val & 0xff;
}

function readU32BE(buf, offset) {
  return ((buf[offset] << 24) | (buf[offset + 1] << 16) | (buf[offset + 2] << 8) | buf[offset + 3]) >>> 0;
}

export function makeObject(rule, inputs, output) {
  const outBytes = output instanceof Uint8Array ? output : new TextEncoder().encode(String(output));
  const obj = { rule, inputs: [...inputs], output: outBytes };
  validateObject(obj);
  return obj;
}

export function encodeObject(obj) {
  validateObject(obj);
  const ruleBytes = new Uint8Array(obj.rule.length);
  for (let i = 0; i < obj.rule.length; i++) ruleBytes[i] = obj.rule.charCodeAt(i);
  const totalLen = 4 + 4 + ruleBytes.length + 4 + obj.inputs.length * 32 + 4 + obj.output.length;
  const buf = new Uint8Array(totalLen);
  let p = 0;
  buf.set(MAGIC, p); p += 4;
  writeU32BE(buf, p, ruleBytes.length); p += 4;
  buf.set(ruleBytes, p); p += ruleBytes.length;
  writeU32BE(buf, p, obj.inputs.length); p += 4;
  for (const k of obj.inputs) {
    buf.set(parseKappaStrict(k), p);
    p += 32;
  }
  writeU32BE(buf, p, obj.output.length); p += 4;
  buf.set(obj.output, p); p += obj.output.length;
  return buf;
}

export function decodeObject(buf) {
  if (!(buf instanceof Uint8Array) || buf.length < 16) {
    throw new Error("TRUNCATED_OBJECT");
  }
  if (buf[0] !== MAGIC[0] || buf[1] !== MAGIC[1] || buf[2] !== MAGIC[2] || buf[3] !== MAGIC[3]) {
    throw new Error("INVALID_MAGIC");
  }
  let p = 4;
  const ruleLen = readU32BE(buf, p); p += 4;
  if (ruleLen < 1 || ruleLen > 256 || p + ruleLen + 8 > buf.length) {
    throw new Error("INVALID_RULE_LENGTH");
  }
  let rule = "";
  for (let i = 0; i < ruleLen; i++) {
    const c = buf[p + i];
    const ok = (c >= 0x61 && c <= 0x7a) || (c >= 0x30 && c <= 0x39) || c === 0x2f || c === 0x2e || c === 0x5f;
    if (!ok) throw new Error("NON_CANONICAL_RULE_BYTE");
    rule += String.fromCharCode(c);
  }
  p += ruleLen;

  const inputsLen = readU32BE(buf, p); p += 4;
  if (inputsLen > MAX_INPUTS || p + inputsLen * 32 + 4 > buf.length) {
    throw new Error("INVALID_INPUTS_LENGTH");
  }
  const inputs = [];
  for (let i = 0; i < inputsLen; i++) {
    inputs.push(formatKappa(buf.subarray(p, p + 32)));
    p += 32;
  }

  const outLen = readU32BE(buf, p); p += 4;
  if (outLen > MAX_OUTPUT_BYTES || p + outLen !== buf.length) {
    throw new Error("TRAILING_OR_TRUNCATED_BYTES");
  }
  const output = buf.slice(p, p + outLen);
  const obj = { rule, inputs, output };
  // Defense-in-depth canonicality check: decode then re-encode must match input bytes byte-for-byte.
  const reencoded = encodeObject(obj);
  if (reencoded.length !== buf.length) throw new Error("NON_CANONICAL_REENCODE_LEN");
  for (let i = 0; i < buf.length; i++) {
    if (reencoded[i] !== buf[i]) throw new Error("NON_CANONICAL_REENCODE_BYTE");
  }
  return obj;
}

export function kappaOf(obj) {
  return kappaOfBytes(encodeObject(obj));
}

// Compare two strings strictly by UTF-8 byte order (matching LexLean and PrismPM).
const _utf8Enc = new TextEncoder();
export function compareUtf8Bytes(a, b) {
  const ba = _utf8Enc.encode(a);
  const bb = _utf8Enc.encode(b);
  const len = Math.min(ba.length, bb.length);
  for (let i = 0; i < len; i++) {
    if (ba[i] !== bb[i]) return ba[i] - bb[i];
  }
  return ba.length - bb.length;
}

// General canonical JSON serializer: sorts object keys by UTF-8 bytes, no whitespace.
export function canonicalJsonStringify(value) {
  if (value === null || typeof value === "boolean" || typeof value === "number" || typeof value === "string") {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return "[" + value.map(canonicalJsonStringify).join(",") + "]";
  }
  if (typeof value === "object") {
    const keys = Object.keys(value).sort(compareUtf8Bytes);
    return "{" + keys.map(k => JSON.stringify(k) + ":" + canonicalJsonStringify(value[k])).join(",") + "}";
  }
  throw new Error("UNSUPPORTED_JSON_VALUE");
}

// Strict canonical JSON codec for uor/obj/1 records:
// Keys sorted strictly by UTF-8 byte order: "inputs" < "output_hex" < "rule".
// Rejects reordered keys, duplicate keys, extra whitespace, uppercase hex.
export function encodeCanonicalJson(obj) {
  validateObject(obj);
  const outHex = bytesToHex(obj.output);
  const inps = obj.inputs.map(k => `"${k}"`).join(",");
  return `{"inputs":[${inps}],"output_hex":"${outHex}","rule":"${obj.rule}"}`;
}

export function decodeCanonicalJson(text) {
  if (typeof text !== "string") throw new Error("INVALID_TEXT");
  const m = /^\{"inputs":\[(|"(?:blake3:[0-9a-f]{64})"(?:,"(?:blake3:[0-9a-f]{64})")*)\],"output_hex":"([0-9a-f]*)","rule":"([a-z0-9/._]{1,256})"\}$/.exec(text);
  if (!m) throw new Error("NON_CANONICAL_JSON");
  const inputs = m[1] === "" ? [] : m[1].split(",").map(s => s.slice(1, -1));
  if (inputs.length > MAX_INPUTS) throw new Error("INVALID_INPUTS");
  const hex = m[2];
  if (hex.length % 2 !== 0) throw new Error("INVALID_OUTPUT_HEX");
  const output = new Uint8Array(hex.length / 2);
  for (let i = 0; i < output.length; i++) {
    output[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  const rule = m[3];
  const obj = { rule, inputs, output };
  if (encodeCanonicalJson(obj) !== text) throw new Error("NON_CANONICAL_JSON_ROUNDTRIP");
  return obj;
}

/** LexLean release/v0.5 §21.1 framed carrier bytes:
 *  domain || 0x00 || concat(u32be(len(label)) || label || u64be(len(data)) || data). */
export function lexleanFramedCarrier(domain, frames) {
  const domBytes = _utf8Enc.encode(domain);
  const parts = [domBytes, new Uint8Array([0])];
  for (const [label, data] of frames) {
    const lb = _utf8Enc.encode(label);
    const db = data instanceof Uint8Array ? data : _utf8Enc.encode(String(data));
    const lHdr = new Uint8Array(4);
    lHdr[0] = (lb.length >>> 24) & 0xff;
    lHdr[1] = (lb.length >>> 16) & 0xff;
    lHdr[2] = (lb.length >>> 8) & 0xff;
    lHdr[3] = lb.length & 0xff;
    const dHdr = new Uint8Array(8);
    const lenBig = BigInt(db.length);
    for (let i = 7; i >= 0; i--) {
      dHdr[i] = Number((lenBig >> BigInt((7 - i) * 8)) & 0xffn);
    }
    parts.push(lHdr, lb, dHdr, db);
  }
  const total = parts.reduce((a, b) => a + b.length, 0);
  const buf = new Uint8Array(total);
  let p = 0;
  for (const part of parts) { buf.set(part, p); p += part.length; }
  return buf;
}

/** LexLean release/v0.5 §21.1 framed carrier kappa. */
export function lexleanFramedKappa(domain, frames) {
  return formatKappa(_hashFn(lexleanFramedCarrier(domain, frames)));
}
