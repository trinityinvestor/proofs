// Stream format v2: plain kappa addressing (see STREAM-FORMAT.md).
// Root record first, then records and content parent before child, END last.
// Status: TESTED, NOT PROVED.

import {
  KIND,
  DEFAULT_CHUNK_BYTES,
  parseKappaStrict,
  formatKappa,
  contentKappa,
  encodeRecord,
} from "./core-bridge.mjs";

export const STREAM_MAGIC = new Uint8Array([0x55, 0x4f, 0x52, 0x53, 0x02]); // "UORS\x02"
export const STREAM_HEADER_BYTES = 5 + 32 + 4 + 4; // 45
export const PIECE_HEADER_BYTES = 1 + 32 + 4; // 37
export const MAX_PIECE_BYTES = DEFAULT_CHUNK_BYTES; // 262144

export const PIECE_KIND = Object.freeze({
  ROOT: 0, // the root record
  CONTENT: 1, // plain content bytes
  RECORD: 2, // a record {rule, inputs, output}
  END: 3, // commits to the theorem list named by the root
});

export const RULE = Object.freeze({
  LIBRARY: "uor/stream/library/1",
  CHUNKS: "uor/stream/chunks/1",
});

export function expectedKindOf(pieceKind) {
  if (pieceKind === PIECE_KIND.CONTENT || pieceKind === PIECE_KIND.END) return KIND.CONTENT;
  if (pieceKind === PIECE_KIND.ROOT || pieceKind === PIECE_KIND.RECORD) return KIND.RECORD;
  return null;
}

export function u32be(n) {
  const b = new Uint8Array(4);
  b[0] = (n >>> 24) & 0xff;
  b[1] = (n >>> 16) & 0xff;
  b[2] = (n >>> 8) & 0xff;
  b[3] = n & 0xff;
  return b;
}

export function readU32be(buf, off) {
  return ((buf[off] << 24) | (buf[off + 1] << 16) | (buf[off + 2] << 8) | buf[off + 3]) >>> 0;
}

export function encodeStreamHeader(rootKappa, { maxPieceBytes = MAX_PIECE_BYTES, totalPiecesHint = 0 } = {}) {
  if (!Number.isInteger(maxPieceBytes) || maxPieceBytes < 64 || maxPieceBytes > MAX_PIECE_BYTES) {
    throw new Error("INVALID_MAX_PIECE_BYTES");
  }
  const out = new Uint8Array(STREAM_HEADER_BYTES);
  out.set(STREAM_MAGIC, 0);
  out.set(parseKappaStrict(rootKappa), 5);
  out.set(u32be(maxPieceBytes), 37);
  out.set(u32be(totalPiecesHint >>> 0), 41);
  return out;
}

export function encodePieceFrame(kind, expectedKappa, payloadBytes) {
  if (!(payloadBytes instanceof Uint8Array)) throw new Error("PAYLOAD_NOT_BYTES");
  if (payloadBytes.length === 0 || payloadBytes.length > MAX_PIECE_BYTES) {
    throw new Error("PIECE_SIZE_OUT_OF_BOUNDS:" + payloadBytes.length);
  }
  const out = new Uint8Array(PIECE_HEADER_BYTES + payloadBytes.length);
  out[0] = kind & 0xff;
  out.set(parseKappaStrict(expectedKappa), 1);
  out.set(u32be(payloadBytes.length), 33);
  out.set(payloadBytes, PIECE_HEADER_BYTES);
  return out;
}

export function concatBytes(chunks) {
  let total = 0;
  for (const c of chunks) total += c.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    out.set(c, off);
    off += c.length;
  }
  return out;
}

/** Theorem list bytes: labels joined by LF, in file order, no trailing LF. */
/** END piece kappa: BLAKE3 of the 32 raw bytes of the theorem list kappa. */
export function endKappaOf(theoremListKappa) {
  return contentKappa(parseKappaStrict(theoremListKappa));
}

export function theoremListBytes(labels) {
  return new TextEncoder().encode(labels.join("\n"));
}

/**
 * Build the objects of a Metamath library stream.
 * store: Map kappa -> { kappa, bytes, kind: pieceKind, obj? }
 */
export function buildLibraryObjects(sourceBytes, theoremLabels, { chunkBytes = MAX_PIECE_BYTES } = {}) {
  const store = new Map();
  const fileKappa = contentKappa(sourceBytes);
  let sourceRef;
  if (sourceBytes.length <= chunkBytes) {
    store.set(fileKappa, { kappa: fileKappa, bytes: sourceBytes, kind: PIECE_KIND.CONTENT });
    sourceRef = fileKappa;
  } else {
    const chunkKappas = [];
    for (let off = 0; off < sourceBytes.length; off += chunkBytes) {
      const chunk = sourceBytes.slice(off, Math.min(off + chunkBytes, sourceBytes.length));
      const k = contentKappa(chunk);
      if (!store.has(k)) store.set(k, { kappa: k, bytes: chunk, kind: PIECE_KIND.CONTENT });
      chunkKappas.push(k);
    }
    if (chunkKappas.length > 1024) throw new Error("TOO_MANY_CHUNKS_FOR_ONE_LIST:" + chunkKappas.length);
    const list = encodeRecord(RULE.CHUNKS, chunkKappas, parseKappaStrict(fileKappa));
    store.set(list.kappa, { kappa: list.kappa, bytes: list.bytes, obj: list.obj, kind: PIECE_KIND.RECORD });
    sourceRef = list.kappa;
  }
  const tlBytes = theoremListBytes(theoremLabels);
  if (tlBytes.length === 0) throw new Error("EMPTY_THEOREM_LIST");
  const tlKappa = contentKappa(tlBytes);
  let theoremListRef;
  if (tlBytes.length <= chunkBytes) {
    store.set(tlKappa, { kappa: tlKappa, bytes: tlBytes, kind: PIECE_KIND.CONTENT });
    theoremListRef = tlKappa;
  } else {
    const ks = [];
    for (let off = 0; off < tlBytes.length; off += chunkBytes) {
      const chunk = tlBytes.slice(off, Math.min(off + chunkBytes, tlBytes.length));
      const k = contentKappa(chunk);
      if (!store.has(k)) store.set(k, { kappa: k, bytes: chunk, kind: PIECE_KIND.CONTENT });
      ks.push(k);
    }
    const list = encodeRecord(RULE.CHUNKS, ks, parseKappaStrict(tlKappa));
    store.set(list.kappa, { kappa: list.kappa, bytes: list.bytes, obj: list.obj, kind: PIECE_KIND.RECORD });
    theoremListRef = list.kappa;
  }
  const root = encodeRecord(RULE.LIBRARY, [sourceRef, theoremListRef], new Uint8Array(0));
  store.set(root.kappa, { kappa: root.kappa, bytes: root.bytes, obj: root.obj, kind: PIECE_KIND.ROOT });
  return { rootKappa: root.kappa, store, fileKappa, theoremListKappa: tlKappa, theoremListBytes: tlBytes, sourceRef, theoremListRef };
}

/** Frames in stream order: header, root, records/content parent before child, END. */
export function* generateLibraryStream(lib, { skipSet = null, maxPieceBytes = MAX_PIECE_BYTES } = {}) {
  const { rootKappa, store, theoremListKappa, theoremListBytes } = lib;
  const order = [];
  const emitted = new Set();
  const visit = (k, isRoot) => {
    if (emitted.has(k)) return;
    if (skipSet && skipSet.has(k) && !isRoot) return;
    const e = store.get(k);
    if (!e) throw new Error("MISSING_OBJECT:" + k);
    emitted.add(k);
    order.push(e);
    if (e.obj) for (const child of e.obj.inputs) visit(child, false);
  };
  visit(rootKappa, true);
  yield encodeStreamHeader(rootKappa, { maxPieceBytes, totalPiecesHint: order.length + 1 });
  for (const e of order) yield encodePieceFrame(e.kind, e.kappa, e.bytes);
  // END carries the theorem list bytes; its kappa must be the theorem list kappa named by the root.
  yield encodePieceFrame(PIECE_KIND.END, endKappaOf(theoremListKappa), parseKappaStrict(theoremListKappa));
}

export function buildLibraryStreamBytes(lib, opts = {}) {
  return concatBytes([...generateLibraryStream(lib, opts)]);
}

export { formatKappa };
