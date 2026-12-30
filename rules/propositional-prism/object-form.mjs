// The one place that turns content and records into the bytes that are hashed.
//   kappa(x) = "blake3:" + lowercase hex of BLAKE3(exact bytes of x). No envelope around content.
// 1. Content (a claim, a derivation, a rules file, a source file, a built artifact) is addressed as its plain bytes.
// 2. A record says what was done to content: { rule, inputs, output }, encoded as uor/obj/1
//   :
//      "UOR\x01" || u32be(rule length) || rule || u32be(input count) || 32 raw bytes per input
//      || u32be(output length) || output
//    The record's kappa is BLAKE3 of those encoded bytes.
// The caller says what kind of thing it expects. Bytes are never treated as a record just because they parse as one.
// SPDX-License-Identifier: Apache-2.0

export const KAPPA_RE = /^blake3:[0-9a-f]{64}$/;
export const RULE_RE = /^[a-z0-9/._]{1,256}$/;
export const MAGIC = Buffer.from([0x55, 0x4f, 0x52, 0x01]);
export const MAX_INPUTS = 1024;
export const MAX_OUTPUT = 16777216;

export const RULES = Object.freeze({
  checker: "uor/obj/checker/1",
  proof: "uor/obj/proof/1",
  verdict: "uor/obj/verdict/1",
  projection: "uor/obj/projection/1",
});

function u32(n) {
  if (!Number.isSafeInteger(n) || n < 0 || n > 0xffffffff) throw new Error("INVALID_LENGTH");
  const b = Buffer.alloc(4);
  b.writeUInt32BE(n, 0);
  return b;
}

export function kappaOfDigest(hex) {
  if (!/^[0-9a-f]{64}$/.test(hex)) throw new Error("INVALID_DIGEST");
  return "blake3:" + hex;
}

export function digestOfKappa(kappa) {
  if (typeof kappa !== "string" || !KAPPA_RE.test(kappa)) throw new Error("INVALID_KAPPA:" + kappa);
  return Buffer.from(kappa.slice(7), "hex");
}

// inputs: ordered array of "blake3:<64 hex>". output: Buffer or string (UTF-8).
export function encodeRecord(rule, inputs, output) {
  if (typeof rule !== "string" || !RULE_RE.test(rule)) throw new Error("INVALID_RULE");
  if (!Array.isArray(inputs) || inputs.length > MAX_INPUTS) throw new Error("INVALID_INPUTS");
  const out = Buffer.isBuffer(output) ? output : Buffer.from(String(output), "utf8");
  if (out.length > MAX_OUTPUT) throw new Error("OUTPUT_TOO_LARGE");
  const ruleBytes = Buffer.from(rule, "ascii");
  return Buffer.concat([
    MAGIC,
    u32(ruleBytes.length),
    ruleBytes,
    u32(inputs.length),
    ...inputs.map(digestOfKappa),
    u32(out.length),
    out,
  ]);
}

// Strict decode. Throws on any non canonical or trailing byte. Caller must already expect a record.
export function decodeRecord(bytes) {
  const b = Buffer.from(bytes);
  let p = 0;
  const need = (n) => { if (p + n > b.length) throw new Error("TRUNCATED_RECORD"); };
  need(4);
  if (!b.subarray(0, 4).equals(MAGIC)) throw new Error("BAD_MAGIC");
  p = 4;
  need(4);
  const ruleLen = b.readUInt32BE(p); p += 4;
  if (ruleLen < 1 || ruleLen > 256) throw new Error("BAD_RULE_LENGTH");
  need(ruleLen);
  const rule = b.subarray(p, p + ruleLen).toString("ascii"); p += ruleLen;
  if (!RULE_RE.test(rule)) throw new Error("BAD_RULE");
  need(4);
  const nIn = b.readUInt32BE(p); p += 4;
  if (nIn > MAX_INPUTS) throw new Error("TOO_MANY_INPUTS");
  need(nIn * 32);
  const inputs = [];
  for (let i = 0; i < nIn; i++) { inputs.push("blake3:" + b.subarray(p, p + 32).toString("hex")); p += 32; }
  need(4);
  const outLen = b.readUInt32BE(p); p += 4;
  if (outLen > MAX_OUTPUT) throw new Error("OUTPUT_TOO_LARGE");
  need(outLen);
  const output = Buffer.from(b.subarray(p, p + outLen)); p += outLen;
  if (p !== b.length) throw new Error("TRAILING_BYTES");
  const again = encodeRecord(rule, inputs, output);
  if (!again.equals(b)) throw new Error("NOT_CANONICAL");
  return { rule, inputs, output };
}
