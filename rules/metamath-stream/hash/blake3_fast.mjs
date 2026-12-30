// Fast Incremental BLAKE3 (WebAssembly SIMD128 + Pure-Integer JS Fallback + Merkle Tree Proofs)
// Author: UOR Foundation / LexLean Speed Workstream (2026-12-30)
// Licence: MIT OR Apache-2.0
// Pure integer arithmetic only. Zero external dependencies.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const WASM_PATH = path.join(__dirname, "blake3_simd.wasm");

const IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);

const CHUNK_LEN = 1024;
const BLOCK_LEN = 64;
const CHUNK_START = 1;
const CHUNK_END = 2;
const PARENT = 4;
const ROOT = 8;

// Hex lookup table (fast, integer-only)
const HEX_LUT = Array.from({ length: 256 }, (_, i) => i.toString(16).padStart(2, "0"));

export function bytesToHex(bytes) {
  let out = "";
  for (let i = 0; i < bytes.length; i++) out += HEX_LUT[bytes[i]];
  return out;
}

export function hexToBytesStrict(hex) {
  if (typeof hex !== "string" || hex.length % 2 !== 0) {
    throw new Error("NON_CANONICAL_HEX");
  }
  const out = new Uint8Array(hex.length >>> 1);
  for (let i = 0; i < out.length; i++) {
    const hi = hex.charCodeAt(i * 2);
    const lo = hex.charCodeAt(i * 2 + 1);
    const h = hi >= 48 && hi <= 57 ? hi - 48 : hi >= 97 && hi <= 102 ? hi - 87 : -1;
    const l = lo >= 48 && lo <= 57 ? lo - 48 : lo >= 97 && lo <= 102 ? lo - 87 : -1;
    if (h < 0 || l < 0) throw new Error("NON_CANONICAL_HEX");
    out[i] = (h << 4) | l;
  }
  return out;
}

// =========================================================================
// Optimized Pure-Integer JS Scalar Backend (zero per-block heap allocations)
// =========================================================================
const JS_S = new Uint32Array(16);
const JS_M = new Uint32Array(16);
const JS_CV = new Uint32Array(8);
const JS_PAR_BLK = new Uint32Array(16);

const MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const SCHED = [];
{
  let cur = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15];
  for (let r = 0; r < 7; r++) {
    SCHED.push(cur.slice());
    cur = MSG_PERM.map(i => cur[i]);
  }
}

function jsCompressTo(cv, m, outWords, cLo, cHi, blockLen, flags) {
  let s0 = cv[0], s1 = cv[1], s2 = cv[2], s3 = cv[3];
  let s4 = cv[4], s5 = cv[5], s6 = cv[6], s7 = cv[7];
  let s8 = 0x6a09e667, s9 = 0xbb67ae85, s10 = 0x3c6ef372, s11 = 0xa54ff53a;
  let s12 = cLo | 0, s13 = cHi | 0, s14 = blockLen | 0, s15 = flags | 0;

  for (let r = 0; r < 7; r++) {
    const p = SCHED[r];
    let t;
    // col 0
    s0 = (s0 + s4 + m[p[0]]) | 0; t = s12 ^ s0; s12 = (t >>> 16) | (t << 16);
    s8 = (s8 + s12) | 0; t = s4 ^ s8; s4 = (t >>> 12) | (t << 20);
    s0 = (s0 + s4 + m[p[1]]) | 0; t = s12 ^ s0; s12 = (t >>> 8) | (t << 24);
    s8 = (s8 + s12) | 0; t = s4 ^ s8; s4 = (t >>> 7) | (t << 25);
    // col 1
    s1 = (s1 + s5 + m[p[2]]) | 0; t = s13 ^ s1; s13 = (t >>> 16) | (t << 16);
    s9 = (s9 + s13) | 0; t = s5 ^ s9; s5 = (t >>> 12) | (t << 20);
    s1 = (s1 + s5 + m[p[3]]) | 0; t = s13 ^ s1; s13 = (t >>> 8) | (t << 24);
    s9 = (s9 + s13) | 0; t = s5 ^ s9; s5 = (t >>> 7) | (t << 25);
    // col 2
    s2 = (s2 + s6 + m[p[4]]) | 0; t = s14 ^ s2; s14 = (t >>> 16) | (t << 16);
    s10 = (s10 + s14) | 0; t = s6 ^ s10; s6 = (t >>> 12) | (t << 20);
    s2 = (s2 + s6 + m[p[5]]) | 0; t = s14 ^ s2; s14 = (t >>> 8) | (t << 24);
    s10 = (s10 + s14) | 0; t = s6 ^ s10; s6 = (t >>> 7) | (t << 25);
    // col 3
    s3 = (s3 + s7 + m[p[6]]) | 0; t = s15 ^ s3; s15 = (t >>> 16) | (t << 16);
    s11 = (s11 + s15) | 0; t = s7 ^ s11; s7 = (t >>> 12) | (t << 20);
    s3 = (s3 + s7 + m[p[7]]) | 0; t = s15 ^ s3; s15 = (t >>> 8) | (t << 24);
    s11 = (s11 + s15) | 0; t = s7 ^ s11; s7 = (t >>> 7) | (t << 25);
    // diag 0
    s0 = (s0 + s5 + m[p[8]]) | 0; t = s15 ^ s0; s15 = (t >>> 16) | (t << 16);
    s10 = (s10 + s15) | 0; t = s5 ^ s10; s5 = (t >>> 12) | (t << 20);
    s0 = (s0 + s5 + m[p[9]]) | 0; t = s15 ^ s0; s15 = (t >>> 8) | (t << 24);
    s10 = (s10 + s15) | 0; t = s5 ^ s10; s5 = (t >>> 7) | (t << 25);
    // diag 1
    s1 = (s1 + s6 + m[p[10]]) | 0; t = s12 ^ s1; s12 = (t >>> 16) | (t << 16);
    s11 = (s11 + s12) | 0; t = s6 ^ s11; s6 = (t >>> 12) | (t << 20);
    s1 = (s1 + s6 + m[p[11]]) | 0; t = s12 ^ s1; s12 = (t >>> 8) | (t << 24);
    s11 = (s11 + s12) | 0; t = s6 ^ s11; s6 = (t >>> 7) | (t << 25);
    // diag 2
    s2 = (s2 + s7 + m[p[12]]) | 0; t = s13 ^ s2; s13 = (t >>> 16) | (t << 16);
    s8 = (s8 + s13) | 0; t = s7 ^ s8; s7 = (t >>> 12) | (t << 20);
    s2 = (s2 + s7 + m[p[13]]) | 0; t = s13 ^ s2; s13 = (t >>> 8) | (t << 24);
    s8 = (s8 + s13) | 0; t = s7 ^ s8; s7 = (t >>> 7) | (t << 25);
    // diag 3
    s3 = (s3 + s4 + m[p[14]]) | 0; t = s14 ^ s3; s14 = (t >>> 16) | (t << 16);
    s9 = (s9 + s14) | 0; t = s4 ^ s9; s4 = (t >>> 12) | (t << 20);
    s3 = (s3 + s4 + m[p[15]]) | 0; t = s14 ^ s3; s14 = (t >>> 8) | (t << 24);
    s9 = (s9 + s14) | 0; t = s4 ^ s9; s4 = (t >>> 7) | (t << 25);
  }

  outWords[0] = (s0 ^ s8) >>> 0;
  outWords[1] = (s1 ^ s9) >>> 0;
  outWords[2] = (s2 ^ s10) >>> 0;
  outWords[3] = (s3 ^ s11) >>> 0;
  outWords[4] = (s4 ^ s12) >>> 0;
  outWords[5] = (s5 ^ s13) >>> 0;
  outWords[6] = (s6 ^ s14) >>> 0;
  outWords[7] = (s7 ^ s15) >>> 0;
}

function loadBlockLE(bytes, offset, len, dst) {
  if (len === 64) {
    for (let i = 0; i < 16; i++) {
      const p = offset + (i << 2);
      dst[i] = (bytes[p] | (bytes[p + 1] << 8) | (bytes[p + 2] << 16) | (bytes[p + 3] << 24)) >>> 0;
    }
    return;
  }
  dst.fill(0);
  const end = offset + len;
  for (let i = 0; i < 16; i++) {
    const p = offset + (i << 2);
    if (p >= end) break;
    const b0 = bytes[p];
    const b1 = p + 1 < end ? bytes[p + 1] : 0;
    const b2 = p + 2 < end ? bytes[p + 2] : 0;
    const b3 = p + 3 < end ? bytes[p + 3] : 0;
    dst[i] = (b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)) >>> 0;
  }
}

function wordsToBytes32(words, out = new Uint8Array(32)) {
  for (let i = 0; i < 8; i++) {
    const v = words[i];
    const p = i << 2;
    out[p] = v & 0xff;
    out[p + 1] = (v >>> 8) & 0xff;
    out[p + 2] = (v >>> 16) & 0xff;
    out[p + 3] = (v >>> 24) & 0xff;
  }
  return out;
}

function bytes32ToWords(bytes, offset, dst, dstOff = 0) {
  for (let i = 0; i < 8; i++) {
    const p = offset + (i << 2);
    dst[dstOff + i] = (bytes[p] | (bytes[p + 1] << 8) | (bytes[p + 2] << 16) | (bytes[p + 3] << 24)) >>> 0;
  }
}

function jsHashChunk(bytes, offset, len, cLo, cHi, extraFlags, outBytes, outOff) {
  JS_CV.set(IV);
  let pos = 0;
  let blocksDone = 0;
  while (len - pos > 64) {
    loadBlockLE(bytes, offset + pos, 64, JS_M);
    jsCompressTo(JS_CV, JS_M, JS_CV, cLo, cHi, 64, blocksDone === 0 ? CHUNK_START : 0);
    pos += 64;
    blocksDone++;
  }
  const rem = len - pos;
  loadBlockLE(bytes, offset + pos, rem, JS_M);
  const flags = (blocksDone === 0 ? CHUNK_START : 0) | CHUNK_END | extraFlags;
  jsCompressTo(JS_CV, JS_M, JS_CV, cLo, cHi, rem, flags);
  for (let i = 0; i < 8; i++) {
    const v = JS_CV[i];
    const p = outOff + (i << 2);
    outBytes[p] = v & 0xff;
    outBytes[p + 1] = (v >>> 8) & 0xff;
    outBytes[p + 2] = (v >>> 16) & 0xff;
    outBytes[p + 3] = (v >>> 24) & 0xff;
  }
}

function jsParentCV(left, leftOff, right, rightOff, isRoot, outBytes, outOff) {
  bytes32ToWords(left, leftOff, JS_PAR_BLK, 0);
  bytes32ToWords(right, rightOff, JS_PAR_BLK, 8);
  jsCompressTo(IV, JS_PAR_BLK, JS_CV, 0, 0, 64, PARENT | (isRoot ? ROOT : 0));
  for (let i = 0; i < 8; i++) {
    const v = JS_CV[i];
    const p = outOff + (i << 2);
    outBytes[p] = v & 0xff;
    outBytes[p + 1] = (v >>> 8) & 0xff;
    outBytes[p + 2] = (v >>> 16) & 0xff;
    outBytes[p + 3] = (v >>> 24) & 0xff;
  }
}

// =========================================================================
// WebAssembly SIMD128 Backend
// =========================================================================
let wasmBackend = null;
const WASM_IN_PTR = 1024;          // 64 KiB input staging buffer (64 chunks = 16 groups of 4)
const WASM_MAX_GROUPS = 16;        // 16 * 4096 = 65536 bytes per WASM call
const WASM_OUT_PTR = 1024 + 65536; // 64 * 32 = 2048 bytes output CVs
const WASM_PAR_CV = 192;
const WASM_PAR_BLK = 256;
const WASM_PAR_OUT = 320;

function initWasmBackend() {
  if (wasmBackend !== null) return wasmBackend;
  try {
    const wasmBytes = fs.readFileSync(WASM_PATH);
    const mod = new WebAssembly.Module(wasmBytes);
    const inst = new WebAssembly.Instance(mod);
    const mem = new Uint8Array(inst.exports.memory.buffer);
    const mem32 = new Uint32Array(inst.exports.memory.buffer);
    // Pre-write IV at WASM_PAR_CV
    mem32.set(IV, WASM_PAR_CV >>> 2);
    wasmBackend = {
      mem,
      compress1x: inst.exports.compress_1x,
      hashChunk1x: inst.exports.hash_chunk_1x,
      hash4x: inst.exports.hash_4x_chunks,
      hashMany4x: inst.exports.hash_many_4x,
    };
  } catch {
    wasmBackend = false;
  }
  return wasmBackend;
}

export function activeBackend() {
  return initWasmBackend() ? "wasm-simd" : "js-scalar";
}

function resolveBackend(opts) {
  if (opts && opts.backend === "js-scalar") return false;
  if (opts && opts.backend === "wasm-simd") {
    const w = initWasmBackend();
    if (!w) throw new Error("WASM_SIMD_UNAVAILABLE");
    return w;
  }
  return initWasmBackend();
}

function splitCounter64(n) {
  // Pure integer split for JS safe integers up to 2^53 - 1
  const lo = n >>> 0;
  const hi = ((n - lo) / 4294967296) >>> 0;
  return [lo, hi];
}

// =========================================================================
// Core Primitives (exported for Merkle Tree & Streaming Worker)
// =========================================================================

export function chunkCV(chunkBytes, chunkIndex = 0, isRoot = false, opts = null) {
  if (!(chunkBytes instanceof Uint8Array) || chunkBytes.length > CHUNK_LEN) {
    throw new Error("INVALID_CHUNK_BYTES");
  }
  const [cLo, cHi] = splitCounter64(chunkIndex);
  const out = new Uint8Array(32);
  const w = resolveBackend(opts);
  if (w) {
    w.mem.set(chunkBytes, WASM_IN_PTR);
    w.hashChunk1x(WASM_IN_PTR, chunkBytes.length, WASM_OUT_PTR, cLo, cHi, isRoot ? ROOT : 0);
    out.set(w.mem.subarray(WASM_OUT_PTR, WASM_OUT_PTR + 32));
  } else {
    jsHashChunk(chunkBytes, 0, chunkBytes.length, cLo, cHi, isRoot ? ROOT : 0, out, 0);
  }
  return out;
}

export function parentCV(leftCv32, rightCv32, isRoot = false, opts = null) {
  if (!(leftCv32 instanceof Uint8Array) || leftCv32.length !== 32 ||
      !(rightCv32 instanceof Uint8Array) || rightCv32.length !== 32) {
    throw new Error("INVALID_CV_LENGTH");
  }
  const out = new Uint8Array(32);
  const w = resolveBackend(opts);
  if (w) {
    w.mem.set(leftCv32, WASM_PAR_BLK);
    w.mem.set(rightCv32, WASM_PAR_BLK + 32);
    w.compress1x(WASM_PAR_CV, WASM_PAR_BLK, WASM_PAR_OUT, 0, 0, 64, PARENT | (isRoot ? ROOT : 0));
    out.set(w.mem.subarray(WASM_PAR_OUT, WASM_PAR_OUT + 32));
  } else {
    jsParentCV(leftCv32, 0, rightCv32, 0, isRoot, out, 0);
  }
  return out;
}

// =========================================================================
// Incremental Streaming Hasher (start / update / finish / reset)
// =========================================================================

export function createHasher(opts = null) {
  const w = resolveBackend(opts);
  // Stack holds up to 54 chaining values (54 * 32 = 1728 bytes)
  const cvStack = new Uint8Array(54 * 32);
  let stackLen = 0;
  const chunkBuf = new Uint8Array(CHUNK_LEN);
  let chunkBufLen = 0;
  let chunksCompressed = 0;

  function mergeParent(leftOff, rightOff, dstOff, isRoot) {
    if (w) {
      w.mem.set(cvStack.subarray(leftOff, leftOff + 32), WASM_PAR_BLK);
      w.mem.set(cvStack.subarray(rightOff, rightOff + 32), WASM_PAR_BLK + 32);
      w.compress1x(WASM_PAR_CV, WASM_PAR_BLK, WASM_PAR_OUT, 0, 0, 64, PARENT | (isRoot ? ROOT : 0));
      cvStack.set(w.mem.subarray(WASM_PAR_OUT, WASM_PAR_OUT + 32), dstOff);
    } else {
      jsParentCV(cvStack, leftOff, cvStack, rightOff, isRoot, cvStack, dstOff);
    }
  }

  function pushCV(cvBytes, cvOff) {
    // Copy cv onto stack top
    const topOff = stackLen * 32;
    cvStack.set(cvBytes.subarray(cvOff, cvOff + 32), topOff);
    stackLen++;
    chunksCompressed++;
    // Merge while lowest bit of chunksCompressed is 0
    let total = chunksCompressed;
    while ((total & 1) === 0) {
      const rightOff = (stackLen - 1) * 32;
      const leftOff = (stackLen - 2) * 32;
      mergeParent(leftOff, rightOff, leftOff, false);
      stackLen--;
      total = Math.floor(total / 2);
    }
  }

  const tmpCv = new Uint8Array(32);

  function hashSingleFullChunk(src, off) {
    const [cLo, cHi] = splitCounter64(chunksCompressed);
    if (w) {
      w.mem.set(src.subarray(off, off + CHUNK_LEN), WASM_IN_PTR);
      w.hashChunk1x(WASM_IN_PTR, CHUNK_LEN, WASM_OUT_PTR, cLo, cHi, 0);
      pushCV(w.mem, WASM_OUT_PTR);
    } else {
      jsHashChunk(src, off, CHUNK_LEN, cLo, cHi, 0, tmpCv, 0);
      pushCV(tmpCv, 0);
    }
  }

  return {
    backend: w ? "wasm-simd" : "js-scalar",

    reset() {
      stackLen = 0;
      chunkBufLen = 0;
      chunksCompressed = 0;
    },

    update(input) {
      const bytes = input instanceof Uint8Array ? input : new TextEncoder().encode(String(input));
      let pos = 0;
      const totalLen = bytes.length;
      if (totalLen === 0) return this;

      // 1. If we already have buffered partial chunk bytes, top it up.
      // IMPORTANT: Never eagerly compress the VERY LAST chunk if no more bytes follow,
      // because we don't know yet if it's the final root chunk!
      if (chunkBufLen > 0) {
        const need = CHUNK_LEN - chunkBufLen;
        if (totalLen <= need) {
          chunkBuf.set(bytes, chunkBufLen);
          chunkBufLen += totalLen;
          return this;
        }
        // We have strictly more bytes after filling chunkBuf -> chunkBuf is definitely NOT the last chunk!
        chunkBuf.set(bytes.subarray(0, need), chunkBufLen);
        pos += need;
        chunkBufLen = 0;
        hashSingleFullChunk(chunkBuf, 0);
      }

      // 2. Fast path: while strictly more than 4096 bytes remain, process batches of 4 chunks via WASM SIMD128!
      if (w) {
        while (totalLen - pos > 4096) {
          // Leave at least 1 byte for the final chunk!
          const avail = totalLen - pos - 1;
          const groups = Math.min(WASM_MAX_GROUPS, avail >>> 12);
          if (groups === 0) break;
          const batchBytes = groups << 12;
          const [cLo, cHi] = splitCounter64(chunksCompressed);
          w.mem.set(bytes.subarray(pos, pos + batchBytes), WASM_IN_PTR);
          w.hashMany4x(WASM_IN_PTR, groups, WASM_OUT_PTR, cLo, cHi);
          const numChunks = groups << 2;
          for (let c = 0; c < numChunks; c++) {
            pushCV(w.mem, WASM_OUT_PTR + (c << 5));
          }
          pos += batchBytes;
        }
      }

      // 3. Remaining full chunks (strictly leaving at least 1 byte for the final chunk)
      while (totalLen - pos > CHUNK_LEN) {
        hashSingleFullChunk(bytes, pos);
        pos += CHUNK_LEN;
      }

      // 4. Buffer final 1..1024 bytes in chunkBuf
      const rem = totalLen - pos;
      if (rem > 0) {
        chunkBuf.set(bytes.subarray(pos, totalLen), 0);
        chunkBufLen = rem;
      }
      return this;
    },

    finish() {
      const out = new Uint8Array(32);
      const [cLo, cHi] = splitCounter64(chunksCompressed);
      // Case A: Single chunk (including empty message) -> hash directly with ROOT flag!
      if (stackLen === 0) {
        if (w) {
          if (chunkBufLen > 0) w.mem.set(chunkBuf.subarray(0, chunkBufLen), WASM_IN_PTR);
          w.hashChunk1x(WASM_IN_PTR, chunkBufLen, WASM_OUT_PTR, cLo, cHi, ROOT);
          out.set(w.mem.subarray(WASM_OUT_PTR, WASM_OUT_PTR + 32));
        } else {
          jsHashChunk(chunkBuf, 0, chunkBufLen, cLo, cHi, ROOT, out, 0);
        }
        return out;
      }

      // Case B: Multiple chunks -> hash final chunk as non-root CV, then fold stack right-to-left
      const curCv = new Uint8Array(32);
      if (w) {
        if (chunkBufLen > 0) w.mem.set(chunkBuf.subarray(0, chunkBufLen), WASM_IN_PTR);
        w.hashChunk1x(WASM_IN_PTR, chunkBufLen, WASM_OUT_PTR, cLo, cHi, 0);
        curCv.set(w.mem.subarray(WASM_OUT_PTR, WASM_OUT_PTR + 32));
      } else {
        jsHashChunk(chunkBuf, 0, chunkBufLen, cLo, cHi, 0, curCv, 0);
      }

      for (let i = stackLen - 1; i >= 0; i--) {
        const isRoot = (i === 0);
        const leftOff = i * 32;
        if (w) {
          w.mem.set(cvStack.subarray(leftOff, leftOff + 32), WASM_PAR_BLK);
          w.mem.set(curCv, WASM_PAR_BLK + 32);
          w.compress1x(WASM_PAR_CV, WASM_PAR_BLK, WASM_PAR_OUT, 0, 0, 64, PARENT | (isRoot ? ROOT : 0));
          (isRoot ? out : curCv).set(w.mem.subarray(WASM_PAR_OUT, WASM_PAR_OUT + 32));
        } else {
          jsParentCV(cvStack, leftOff, curCv, 0, isRoot, isRoot ? out : curCv, 0);
        }
      }
      return out;
    },

    finishHex() { return bytesToHex(this.finish()); },
    finishKappa() { return "blake3:" + bytesToHex(this.finish()); },
  };
}

// =========================================================================
// Fast One-Shot API (optimized for small objects <= 1 KiB with zero allocs)
// =========================================================================
export function blake3(input, opts = null) {
  const bytes = input instanceof Uint8Array ? input : new TextEncoder().encode(String(input));
  const len = bytes.length;
  const w = resolveBackend(opts);
  if (len <= CHUNK_LEN) {
    const out = new Uint8Array(32);
    if (w) {
      if (len > 0) w.mem.set(bytes, WASM_IN_PTR);
      w.hashChunk1x(WASM_IN_PTR, len, WASM_OUT_PTR, 0, 0, ROOT);
      out.set(w.mem.subarray(WASM_OUT_PTR, WASM_OUT_PTR + 32));
    } else {
      jsHashChunk(bytes, 0, len, 0, 0, ROOT, out, 0);
    }
    return out;
  }
  const h = createHasher(opts);
  h.update(bytes);
  return h.finish();
}

export function blake3Hex(input, opts = null) {
  return bytesToHex(blake3(input, opts));
}

export function blake3Kappa(input, opts = null) {
  return "blake3:" + bytesToHex(blake3(input, opts));
}

// =========================================================================
// BLAKE3 Binary Merkle Tree: Chunk & Subtree Proof Construction + Verification
// Exact BLAKE3 tree split: for N > 1 chunks, left subtree has largest power of 2 < N.
// =========================================================================
function largestPow2LessThan(n) {
  let p = 1;
  while ((p << 1) < n) p <<= 1;
  return p;
}

export function computeSubtreeCV(bytes, startChunk, numChunks, isRoot = false, opts = null) {
  if (numChunks <= 0) throw new Error("INVALID_SUBTREE_CHUNKS");
  if (numChunks === 1) {
    const off = startChunk * CHUNK_LEN;
    const end = Math.min(off + CHUNK_LEN, bytes.length);
    return chunkCV(bytes.subarray(off, end), startChunk, isRoot, opts);
  }
  const leftN = largestPow2LessThan(numChunks);
  const leftCv = computeSubtreeCV(bytes, startChunk, leftN, false, opts);
  const rightCv = computeSubtreeCV(bytes, startChunk + leftN, numChunks - leftN, false, opts);
  return parentCV(leftCv, rightCv, isRoot, opts);
}

export function buildMerkleTree(bytes, opts = null) {
  const input = bytes instanceof Uint8Array ? bytes : new TextEncoder().encode(String(bytes));
  const totalChunks = input.length === 0 ? 1 : Math.ceil(input.length / CHUNK_LEN);
  const w = resolveBackend(opts);

  // Compute all leaf chunk CVs (using 4-way SIMD for full 4-chunk groups!)
  const leafCVs = new Array(totalChunks);
  if (totalChunks === 1) {
    leafCVs[0] = chunkCV(input, 0, true, opts);
  } else {
    let c = 0;
    if (w) {
      const fullChunks = Math.floor(input.length / CHUNK_LEN);
      while (fullChunks - c >= 4) {
        const groups = Math.min(WASM_MAX_GROUPS, (fullChunks - c) >>> 2);
        const [cLo, cHi] = splitCounter64(c);
        w.mem.set(input.subarray(c * CHUNK_LEN, (c + groups * 4) * CHUNK_LEN), WASM_IN_PTR);
        w.hashMany4x(WASM_IN_PTR, groups, WASM_OUT_PTR, cLo, cHi);
        for (let i = 0; i < groups * 4; i++) {
          leafCVs[c + i] = w.mem.slice(WASM_OUT_PTR + i * 32, WASM_OUT_PTR + (i + 1) * 32);
        }
        c += groups * 4;
      }
    }
    while (c < totalChunks) {
      const off = c * CHUNK_LEN;
      const end = Math.min(off + CHUNK_LEN, input.length);
      leafCVs[c] = chunkCV(input.subarray(off, end), c, false, opts);
      c++;
    }
  }

  // Build exact BLAKE3 binary tree nodes
  function buildNode(start, count, isRoot) {
    if (count === 1) {
      return { start, count: 1, cv: leafCVs[start], left: null, right: null };
    }
    const leftN = largestPow2LessThan(count);
    const left = buildNode(start, leftN, false);
    const right = buildNode(start + leftN, count - leftN, false);
    const cv = parentCV(left.cv, right.cv, isRoot, opts);
    return { start, count, cv, left, right };
  }

  const rootNode = buildNode(0, totalChunks, true);

  function getSubtreeProof(startChunk, subtreeChunks) {
    if (startChunk < 0 || subtreeChunks <= 0 || startChunk + subtreeChunks > totalChunks) {
      throw new Error("SUBTREE_OUT_OF_RANGE");
    }
    const siblings = [];
    let node = rootNode;
    while (node.start !== startChunk || node.count !== subtreeChunks) {
      if (!node.left || !node.right) {
        throw new Error("NOT_A_CANONICAL_BLAKE3_SUBTREE");
      }
      if (startChunk + subtreeChunks <= node.left.start + node.left.count) {
        siblings.push({ side: "R", cv: node.right.cv });
        node = node.left;
      } else if (startChunk >= node.right.start) {
        siblings.push({ side: "L", cv: node.left.cv });
        node = node.right;
      } else {
        throw new Error("NOT_A_CANONICAL_BLAKE3_SUBTREE");
      }
    }
    // Return bottom-up order (from leaf/subtree up to root)
    siblings.reverse();
    return { startChunk, subtreeChunks, totalChunks, siblings };
  }

  return {
    root: rootNode.cv,
    rootHex: bytesToHex(rootNode.cv),
    totalChunks,
    leafCVs,
    getChunkProof(chunkIndex) {
      return getSubtreeProof(chunkIndex, 1);
    },
    getSubtreeProof,
  };
}

function bytesEqual32(a, b) {
  if (!(a instanceof Uint8Array) || !(b instanceof Uint8Array) || a.length !== 32 || b.length !== 32) return false;
  let diff = 0;
  for (let i = 0; i < 32; i++) diff |= (a[i] ^ b[i]);
  return diff === 0;
}

// Verify a subtree CV (1 chunk or any canonical BLAKE3 subtree of chunks) against an expected 32-byte root
export function verifySubtreeProof(subtreeCv, proof, expectedRoot, opts = null) {
  if (!(subtreeCv instanceof Uint8Array) || subtreeCv.length !== 32) return false;
  if (!(expectedRoot instanceof Uint8Array) || expectedRoot.length !== 32) return false;
  if (!proof || !Array.isArray(proof.siblings)) return false;

  // Verify the tree path structure matches BLAKE3's canonical split for (startChunk, subtreeChunks, totalChunks)
  const expectedSides = [];
  let s = 0, n = proof.totalChunks;
  if (!Number.isInteger(n) || n < 1) return false;
  if (!Number.isInteger(proof.startChunk) || !Number.isInteger(proof.subtreeChunks)) return false;
  if (proof.startChunk < 0 || proof.subtreeChunks < 1 || proof.startChunk + proof.subtreeChunks > n) return false;

  while (s !== proof.startChunk || n !== proof.subtreeChunks) {
    if (n <= 1) return false;
    const leftN = largestPow2LessThan(n);
    if (proof.startChunk + proof.subtreeChunks <= s + leftN) {
      expectedSides.push("R");
      n = leftN;
    } else if (proof.startChunk >= s + leftN) {
      expectedSides.push("L");
      s += leftN;
      n -= leftN;
    } else {
      return false;
    }
  }
  expectedSides.reverse();
  if (expectedSides.length !== proof.siblings.length) return false;

  if (proof.siblings.length === 0) {
    return bytesEqual32(subtreeCv, expectedRoot);
  }

  let cur = subtreeCv;
  for (let i = 0; i < proof.siblings.length; i++) {
    const step = proof.siblings[i];
    if (!step || step.side !== expectedSides[i]) return false;
    if (!(step.cv instanceof Uint8Array) || step.cv.length !== 32) return false;
    const isRoot = (i === proof.siblings.length - 1);
    cur = step.side === "L"
      ? parentCV(step.cv, cur, isRoot, opts)
      : parentCV(cur, step.cv, isRoot, opts);
  }
  return bytesEqual32(cur, expectedRoot);
}

// Verify a single 1 KiB (or final <= 1 KiB) chunk against an expected BLAKE3 root
export function verifyChunkProof(chunkBytes, chunkIndex, proof, expectedRoot, opts = null) {
  if (!(chunkBytes instanceof Uint8Array) || chunkBytes.length > CHUNK_LEN) return false;
  if (!proof || proof.startChunk !== chunkIndex || proof.subtreeChunks !== 1) return false;
  // Non-final chunks in BLAKE3 MUST be exactly 1024 bytes!
  if (chunkIndex < proof.totalChunks - 1 && chunkBytes.length !== CHUNK_LEN) return false;
  const isSingleChunkRoot = (proof.totalChunks === 1);
  const cv = chunkCV(chunkBytes, chunkIndex, isSingleChunkRoot, opts);
  return verifySubtreeProof(cv, proof, expectedRoot, opts);
}


// Fast 4-way SIMD non-root subtree CV for any canonical BLAKE3 subtree [startChunk, startChunk + numChunks)
export function hashSubtreeCVFast(bytes, startChunk, numChunks, opts = null) {
  const w = resolveBackend(opts);
  const cvStack = new Uint8Array(54 * 32);
  let stackLen = 0;
  let localCompressed = 0;

  function mergeParent(leftOff, rightOff, dstOff) {
    if (w) {
      w.mem.set(cvStack.subarray(leftOff, leftOff + 32), WASM_PAR_BLK);
      w.mem.set(cvStack.subarray(rightOff, rightOff + 32), WASM_PAR_BLK + 32);
      w.compress1x(WASM_PAR_CV, WASM_PAR_BLK, WASM_PAR_OUT, 0, 0, 64, PARENT);
      cvStack.set(w.mem.subarray(WASM_PAR_OUT, WASM_PAR_OUT + 32), dstOff);
    } else {
      jsParentCV(cvStack, leftOff, cvStack, rightOff, false, cvStack, dstOff);
    }
  }

  function pushCV(src, off) {
    cvStack.set(src.subarray(off, off + 32), stackLen * 32);
    stackLen++;
    localCompressed++;
    let t = localCompressed;
    while ((t & 1) === 0) {
      const rOff = (stackLen - 1) * 32;
      const lOff = (stackLen - 2) * 32;
      mergeParent(lOff, rOff, lOff);
      stackLen--;
      t = Math.floor(t / 2);
    }
  }

  let c = 0;
  const fullChunks = Math.min(numChunks, Math.floor(bytes.length / CHUNK_LEN));
  if (w) {
    while (fullChunks - c >= 4) {
      const groups = Math.min(WASM_MAX_GROUPS, (fullChunks - c) >>> 2);
      const [cLo, cHi] = splitCounter64(startChunk + c);
      w.mem.set(bytes.subarray(c * CHUNK_LEN, (c + groups * 4) * CHUNK_LEN), WASM_IN_PTR);
      w.hashMany4x(WASM_IN_PTR, groups, WASM_OUT_PTR, cLo, cHi);
      const n = groups << 2;
      for (let i = 0; i < n; i++) pushCV(w.mem, WASM_OUT_PTR + (i << 5));
      c += n;
    }
  }
  const tmp = new Uint8Array(32);
  while (c < numChunks) {
    const off = c * CHUNK_LEN;
    const end = Math.min(off + CHUNK_LEN, bytes.length);
    const [cLo, cHi] = splitCounter64(startChunk + c);
    if (w) {
      if (end > off) w.mem.set(bytes.subarray(off, end), WASM_IN_PTR);
      w.hashChunk1x(WASM_IN_PTR, end - off, WASM_OUT_PTR, cLo, cHi, 0);
      pushCV(w.mem, WASM_OUT_PTR);
    } else {
      jsHashChunk(bytes, off, end - off, cLo, cHi, 0, tmp, 0);
      pushCV(tmp, 0);
    }
    c++;
  }
  // Fold remaining stack right-to-left (non-root!)
  while (stackLen > 1) {
    const rOff = (stackLen - 1) * 32;
    const lOff = (stackLen - 2) * 32;
    mergeParent(lOff, rOff, lOff);
    stackLen--;
  }
  return cvStack.slice(0, 32);
}


// Drop-in compatibility wrappers for lexlean-core/lib/split.mjs
export function blake3ProofForChunk(input, chunkIndex, opts = null) {
  const bytes = input instanceof Uint8Array ? input : new TextEncoder().encode(String(input));
  const numChunks = bytes.length === 0 ? 1 : Math.ceil(bytes.length / CHUNK_LEN);
  if (!Number.isInteger(chunkIndex) || chunkIndex < 0 || chunkIndex >= numChunks) {
    throw new Error("CHUNK_INDEX_OUT_OF_RANGE");
  }
  const tree = buildMerkleTree(bytes, opts);
  const proof = tree.getChunkProof(chunkIndex);
  const start = chunkIndex * CHUNK_LEN;
  const chunkBytes = bytes.slice(start, Math.min(bytes.length, start + CHUNK_LEN));
  const siblings = proof.siblings.map(s => ({
    side: s.side === "L" ? "left" : "right",
    cv: s.cv,
  }));
  return { chunkIndex, numChunks, chunkBytes, siblings, rootKappa: "blake3:" + tree.rootHex };
}

export function blake3VerifyChunk(chunkBytes, chunkIndex, siblings, expectedRootKappa, opts = null) {
  if (!(chunkBytes instanceof Uint8Array) || chunkBytes.length > CHUNK_LEN) return false;
  if (!Number.isInteger(chunkIndex) || chunkIndex < 0) return false;
  if (!Array.isArray(siblings)) return false;
  if (typeof expectedRootKappa !== "string" || !/^blake3:[0-9a-f]{64}$/.test(expectedRootKappa)) return false;
  if (siblings.length === 0) {
    if (chunkIndex !== 0) return false;
    return "blake3:" + bytesToHex(chunkCV(chunkBytes, 0, true, opts)) === expectedRootKappa;
  }
  let cur = chunkCV(chunkBytes, chunkIndex, false, opts);
  for (let i = 0; i < siblings.length; i++) {
    const s = siblings[i];
    if (!s || !(s.cv instanceof Uint8Array) || s.cv.length !== 32) return false;
    if (s.side !== "left" && s.side !== "right") return false;
    const isRoot = (i === siblings.length - 1);
    cur = s.side === "left"
      ? parentCV(s.cv, cur, isRoot, opts)
      : parentCV(cur, s.cv, isRoot, opts);
  }
  return "blake3:" + bytesToHex(cur) === expectedRootKappa;
}
