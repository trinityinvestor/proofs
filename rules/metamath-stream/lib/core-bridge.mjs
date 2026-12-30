// Bridge to the vendored canonical core (vendor/lexlean-core) and the vendored fast
// BLAKE3 hasher (vendor/hash). No path outside this folder is used.
// Kappa rule (release 1): kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x)).
// Content is plain bytes. Records {rule, inputs, output} name content by its kappa.
// The reader always states the expected kind (content or record).
// Status: TESTED, NOT PROVED.

import {
  MAGIC,
  DEFAULT_CHUNK_BYTES,
  KIND,
  encodeObject,
  decodeObject,
  makeObject,
  kappaOf,
  validateObject,
  parseKappaStrict,
  formatKappa,
  setHasher,
  hashBytes,
} from "../core/object.mjs";
import { blake3 as jsBlake3, bytesToHex, hexToBytesStrict } from "../core/blake3.mjs";
import * as fast from "../hash/blake3_fast.mjs";

setHasher(fast.blake3);

export function getHasherInfo() {
  return { label: "hash/blake3_fast.mjs (" + fast.activeBackend() + ")" };
}

export function rawBlake3(bytes) {
  return hashBytes(bytes);
}

/** Plain content kappa of exact bytes. */
export function contentKappa(bytes) {
  if (!(bytes instanceof Uint8Array)) throw new Error("EXPECTED_UINT8ARRAY");
  return formatKappa(hashBytes(bytes));
}

export function kappaHexFromBytes(bytes) {
  return contentKappa(bytes);
}

/** Encode a record; its kappa is BLAKE3 of its encoded bytes. */
export function encodeRecord(rule, inputs, output = new Uint8Array(0)) {
  const obj = makeObject(rule, inputs, output);
  const bytes = encodeObject(obj);
  const digest = hashBytes(bytes);
  return { obj, bytes, digest, kappa: formatKappa(digest) };
}

export function encodeAndHash(obj) {
  return encodeRecord(obj.rule, obj.inputs, obj.output);
}

function eqBytes(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

/**
 * Verify bytes against an expected kappa, with the reader stating the expected kind.
 * RECORD: canonical decode, including the decode then re-encode byte comparison in decodeObject.
 * CONTENT: plain bytes, never decoded as a record even if they parse as one.
 */
export function verifyPiece(bytes, expectedKappa, expectedKind) {
  if (expectedKind !== KIND.CONTENT && expectedKind !== KIND.RECORD) {
    return { ok: false, reason: "EXPECTED_KIND_NOT_STATED" };
  }
  const digest = hashBytes(bytes);
  const actualKappa = formatKappa(digest);
  if (actualKappa !== expectedKappa) {
    return { ok: false, reason: "DIGEST_MISMATCH", actualKappa, expectedKappa };
  }
  if (expectedKind === KIND.CONTENT) {
    return { ok: true, kind: KIND.CONTENT, bytes, digest, kappa: actualKappa, inputs: [] };
  }
  let obj;
  try {
    obj = decodeObject(bytes); // throws on non canonical, including re-encode mismatch
  } catch (err) {
    return { ok: false, reason: "RECORD_DECODE_ERROR:" + (err?.message || String(err)), actualKappa };
  }
  const reencoded = encodeObject(obj);
  if (!eqBytes(reencoded, bytes)) {
    return { ok: false, reason: "NON_CANONICAL_REENCODE", actualKappa };
  }
  return { ok: true, kind: KIND.RECORD, obj, bytes, digest, kappa: actualKappa, inputs: obj.inputs };
}

export const decodeAndVerify = (bytes, expectedKappa) => verifyPiece(bytes, expectedKappa, KIND.RECORD);

export {
  MAGIC,
  DEFAULT_CHUNK_BYTES,
  KIND,
  encodeObject,
  decodeObject,
  makeObject,
  kappaOf,
  validateObject,
  parseKappaStrict,
  formatKappa,
  jsBlake3,
  bytesToHex,
  hexToBytesStrict,
};
