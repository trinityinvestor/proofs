// Pure integer-only BLAKE3 (256-bit default mode) + inner-tree chunk verification.
// Verified against official BLAKE3 test vectors and LexLean tests/kappa/vectors.json.
const IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);

const MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const CHUNK_START = 1;
const CHUNK_END = 2;
const PARENT = 4;
const ROOT = 8;

export const BLAKE3_CHUNK_LEN = 1024;

function rotr(x, n) {
  return (x >>> n) | (x << (32 - n));
}

function g(s, a, b, c, d, mx, my) {
  s[a] = (s[a] + s[b] + mx) | 0;
  s[d] = rotr(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) | 0;
  s[b] = rotr(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b] + my) | 0;
  s[d] = rotr(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) | 0;
  s[b] = rotr(s[b] ^ s[c], 7);
}

function round(s, m) {
  g(s, 0, 4, 8, 12, m[0], m[1]);
  g(s, 1, 5, 9, 13, m[2], m[3]);
  g(s, 2, 6, 10, 14, m[4], m[5]);
  g(s, 3, 7, 11, 15, m[6], m[7]);
  g(s, 0, 5, 10, 15, m[8], m[9]);
  g(s, 1, 6, 11, 12, m[10], m[11]);
  g(s, 2, 7, 8, 13, m[12], m[13]);
  g(s, 3, 4, 9, 14, m[14], m[15]);
}

function compress(cv, blockWords, counterLo, counterHi, blockLen, flags) {
  const s = new Uint32Array([
    cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
    IV[0], IV[1], IV[2], IV[3], counterLo, counterHi, blockLen, flags,
  ]);
  const m = new Uint32Array(blockWords);
  const tmp = new Uint32Array(16);
  for (let r = 0; r < 7; r++) {
    round(s, m);
    if (r < 6) {
      for (let i = 0; i < 16; i++) tmp[i] = m[MSG_PERM[i]];
      m.set(tmp);
    }
  }
  for (let i = 0; i < 8; i++) {
    s[i] ^= s[i + 8];
    s[i + 8] ^= cv[i];
  }
  return s;
}

function wordsFromBytesLE(bytes, offset, len) {
  const w = new Uint32Array(16);
  const end = offset + len;
  for (let i = 0; i < 16; i++) {
    const p = offset + i * 4;
    if (p >= end) break;
    const b0 = p < end ? bytes[p] : 0;
    const b1 = p + 1 < end ? bytes[p + 1] : 0;
    const b2 = p + 2 < end ? bytes[p + 2] : 0;
    const b3 = p + 3 < end ? bytes[p + 3] : 0;
    w[i] = (b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)) >>> 0;
  }
  return w;
}

function wordsToBytesLE(words, count) {
  const out = new Uint8Array(count * 4);
  for (let i = 0; i < count; i++) {
    const v = words[i];
    out[i * 4] = v & 0xff;
    out[i * 4 + 1] = (v >>> 8) & 0xff;
    out[i * 4 + 2] = (v >>> 16) & 0xff;
    out[i * 4 + 3] = (v >>> 24) & 0xff;
  }
  return out;
}

function chunkOutput(bytes, start, len, chunkCounter) {
  let cv = new Uint32Array(IV);
  let blockStart = 0;
  let blocksCompressed = 0;
  while (len - blockStart > 64) {
    const w = wordsFromBytesLE(bytes, start + blockStart, 64);
    const flags = blocksCompressed === 0 ? CHUNK_START : 0;
    cv = compress(cv, w, chunkCounter >>> 0, Math.floor(chunkCounter / 0x100000000) >>> 0, 64, flags).subarray(0, 8);
    blockStart += 64;
    blocksCompressed++;
  }
  const rem = len - blockStart;
  const w = wordsFromBytesLE(bytes, start + blockStart, rem);
  const flags = (blocksCompressed === 0 ? CHUNK_START : 0) | CHUNK_END;
  return {
    cv,
    blockWords: w,
    counterLo: chunkCounter >>> 0,
    counterHi: Math.floor(chunkCounter / 0x100000000) >>> 0,
    blockLen: rem,
    flags,
  };
}

function parentOutput(leftCv, rightCv) {
  const blockWords = new Uint32Array(16);
  blockWords.set(leftCv, 0);
  blockWords.set(rightCv, 8);
  return { cv: IV, blockWords, counterLo: 0, counterHi: 0, blockLen: 64, flags: PARENT };
}

function outputCV(out) {
  return compress(out.cv, out.blockWords, out.counterLo, out.counterHi, out.blockLen, out.flags).subarray(0, 8);
}

function outputRootBytes(out) {
  const s = compress(out.cv, out.blockWords, out.counterLo, out.counterHi, out.blockLen, out.flags | ROOT);
  return wordsToBytesLE(s, 8);
}

export function blake3(input) {
  const bytes = input instanceof Uint8Array ? input : new TextEncoder().encode(String(input));
  const cvStack = [];
  let chunkCounter = 0;
  let pos = 0;

  if (bytes.length === 0) {
    return outputRootBytes(chunkOutput(bytes, 0, 0, 0));
  }

  let currentOut = null;
  while (pos < bytes.length) {
    const chunkLen = Math.min(1024, bytes.length - pos);
    const isLast = pos + chunkLen === bytes.length;
    const out = chunkOutput(bytes, pos, chunkLen, chunkCounter);
    pos += chunkLen;
    if (isLast) {
      currentOut = out;
    } else {
      let newCv = outputCV(out);
      chunkCounter++;
      let totalChunks = chunkCounter;
      while ((totalChunks & 1) === 0) {
        newCv = outputCV(parentOutput(cvStack.pop(), newCv));
        totalChunks >>>= 1;
      }
      cvStack.push(newCv);
    }
  }

  while (cvStack.length > 0) {
    currentOut = parentOutput(cvStack.pop(), outputCV(currentOut));
  }
  return outputRootBytes(currentOut);
}

// Largest power of 2 strictly less than n (for n >= 2), matching BLAKE3 binary tree split.
function leftSubtreeChunks(n) {
  let p = 1;
  while (p * 2 < n) p *= 2;
  return p;
}

function subtreeCV(bytes, loChunk, hiChunk) {
  const count = hiChunk - loChunk;
  if (count === 1) {
    const start = loChunk * 1024;
    const len = Math.min(1024, Math.max(0, bytes.length - start));
    return outputCV(chunkOutput(bytes, start, len, loChunk));
  }
  const split = loChunk + leftSubtreeChunks(count);
  const left = subtreeCV(bytes, loChunk, split);
  const right = subtreeCV(bytes, split, hiChunk);
  return outputCV(parentOutput(left, right));
}

// Produce an inner-tree inclusion proof for 1024-byte chunkIndex against the plain BLAKE3 root hash.
export function blake3ProofForChunk(input, chunkIndex) {
  const bytes = input instanceof Uint8Array ? input : new TextEncoder().encode(String(input));
  const numChunks = bytes.length === 0 ? 1 : Math.ceil(bytes.length / 1024);
  if (!Number.isInteger(chunkIndex) || chunkIndex < 0 || chunkIndex >= numChunks) {
    throw new Error("CHUNK_INDEX_OUT_OF_RANGE");
  }
  const start = chunkIndex * 1024;
  const chunkBytes = bytes.slice(start, Math.min(bytes.length, start + 1024));
  const siblings = [];
  let lo = 0;
  let hi = numChunks;
  while (hi - lo > 1) {
    const split = lo + leftSubtreeChunks(hi - lo);
    if (chunkIndex < split) {
      const sibCv = subtreeCV(bytes, split, hi);
      siblings.push({ side: "right", cv: wordsToBytesLE(sibCv, 8) });
      hi = split;
    } else {
      const sibCv = subtreeCV(bytes, lo, split);
      siblings.push({ side: "left", cv: wordsToBytesLE(sibCv, 8) });
      lo = split;
    }
  }
  // Reverse so siblings[0] is the leaf-level sibling and siblings[last] is the root-level sibling.
  siblings.reverse();
  const rootKappa = "blake3:" + bytesToHex(blake3(bytes));
  return { chunkIndex, numChunks, chunkBytes, siblings, rootKappa };
}

// Verify a single 1024-byte (or tail) chunk on arrival against the plain BLAKE3 whole-file kappa.
export function blake3VerifyChunk(chunkBytes, chunkIndex, siblings, expectedRootKappa) {
  if (!(chunkBytes instanceof Uint8Array) || chunkBytes.length > 1024) return false;
  if (!Number.isInteger(chunkIndex) || chunkIndex < 0) return false;
  if (!Array.isArray(siblings)) return false;
  if (typeof expectedRootKappa !== "string" || !/^blake3:[0-9a-f]{64}$/.test(expectedRootKappa)) return false;

  if (siblings.length === 0) {
    if (chunkIndex !== 0) return false;
    const rootBytes = outputRootBytes(chunkOutput(chunkBytes, 0, chunkBytes.length, 0));
    return "blake3:" + bytesToHex(rootBytes) === expectedRootKappa;
  }

  let curCv = outputCV(chunkOutput(chunkBytes, 0, chunkBytes.length, chunkIndex));
  for (let i = 0; i < siblings.length; i++) {
    const s = siblings[i];
    if (!s || !(s.cv instanceof Uint8Array) || s.cv.length !== 32) return false;
    const sibWords = wordsFromBytesLE(s.cv, 0, 32).subarray(0, 8);
    const out = s.side === "left"
      ? parentOutput(sibWords, curCv)
      : s.side === "right"
        ? parentOutput(curCv, sibWords)
        : null;
    if (!out) return false;
    if (i === siblings.length - 1) {
      const rootBytes = outputRootBytes(out);
      return "blake3:" + bytesToHex(rootBytes) === expectedRootKappa;
    }
    curCv = outputCV(out);
  }
  return false;
}

const HEX = "0123456789abcdef";
export function bytesToHex(bytes) {
  let s = "";
  for (let i = 0; i < bytes.length; i++) {
    s += HEX[bytes[i] >>> 4] + HEX[bytes[i] & 0x0f];
  }
  return s;
}

export function hexToBytesStrict(hex) {
  if (typeof hex !== "string" || hex.length !== 64 || !/^[0-9a-f]{64}$/.test(hex)) {
    throw new Error("NON_CANONICAL_HEX");
  }
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function blake3Hex(input) {
  return bytesToHex(blake3(input));
}
