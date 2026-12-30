// Large-file handling under Option A (DECIDED 00:36 point 5):
// - Whole file kappa is plain BLAKE3 of all its bytes: contentKappa(bytes).
// - Pieces can be verified on arrival against that exact whole-file kappa via
//   blake3ProofForChunk / blake3VerifyChunk (in lib/blake3.mjs).
// - For deduplication, splitBytes stores each chunk as plain CONTENT (chunk kappa = BLAKE3(chunk bytes))
//   and builds a canonical uor/obj/chunk_list/1 tree record carrying the whole-file kappa in output.
// - Enforces maxDepth and maxBytes when walking linked objects so oversized graphs stop cleanly.

import {
  KIND, contentKappa, makeObject, parseKappaStrict,
  DEFAULT_CHUNK_BYTES, DEFAULT_FANOUT, DEFAULT_MAX_WALK_BYTES,
} from "./object.mjs";
import { blake3ProofForChunk, blake3VerifyChunk } from "./blake3.mjs";

export {
  DEFAULT_CHUNK_BYTES, DEFAULT_FANOUT, DEFAULT_MAX_WALK_BYTES,
  blake3ProofForChunk, blake3VerifyChunk,
};

export function splitBytes(bytes, store, { chunkBytes = DEFAULT_CHUNK_BYTES, fanout = DEFAULT_FANOUT } = {}) {
  if (!(bytes instanceof Uint8Array)) throw new Error("EXPECTED_UINT8ARRAY");
  const wholeFileKappa = contentKappa(bytes);
  const chunkKappas = [];
  if (bytes.length === 0) {
    chunkKappas.push(store.putContent(new Uint8Array(0)));
  } else {
    for (let off = 0; off < bytes.length; off += chunkBytes) {
      const slice = bytes.subarray(off, Math.min(off + chunkBytes, bytes.length));
      chunkKappas.push(store.putContent(slice));
    }
  }
  const treeRoot = buildChunkTree(chunkKappas, wholeFileKappa, store, fanout);
  return { rootKappa: treeRoot, wholeFileKappa, chunkCount: chunkKappas.length };
}

function buildChunkTree(chunkKappas, wholeFileKappa, store, fanout) {
  // Single level fits inside one chunk_list root record directly naming content kappas.
  if (chunkKappas.length <= fanout) {
    return store.putRecord(makeObject("uor/obj/chunk_list/1", chunkKappas, wholeFileKappa));
  }
  // Multiple levels: internal nodes are chunk_branch (height encoded in output), root is chunk_list carrying wholeFileKappa.
  let level = chunkKappas;
  let height = 1;
  while (level.length > fanout) {
    const next = [];
    for (let i = 0; i < level.length; i += fanout) {
      const group = level.slice(i, Math.min(i + fanout, level.length));
      next.push(store.putRecord(makeObject("uor/obj/chunk_branch/1", group, String(height))));
    }
    level = next;
    height++;
  }
  return store.putRecord(makeObject("uor/obj/chunk_list/1", level, wholeFileKappa + "|h=" + height));
}

export function joinBytes(rootKappa, store, { maxDepth = 16, maxBytes = DEFAULT_MAX_WALK_BYTES } = {}) {
  const rootEntry = store.getVerified(rootKappa, KIND.RECORD);
  if (!rootEntry) throw new Error("MISSING_OR_TAMPERED_CHUNK_LIST:" + rootKappa);
  if (rootEntry.obj.rule !== "uor/obj/chunk_list/1") {
    throw new Error("UNEXPECTED_ROOT_RULE:" + rootEntry.obj.rule);
  }
  const metaStr = new TextDecoder().decode(rootEntry.obj.output);
  const [wholeFileKappa, hTag] = metaStr.split("|");
  parseKappaStrict(wholeFileKappa);
  const rootHeight = hTag && hTag.startsWith("h=") ? Number(hTag.slice(2)) : 0;

  const parts = [];
  let total = 0;

  function walk(k, height, depth) {
    if (depth > maxDepth) throw new Error("MAX_SPLIT_DEPTH");
    if (height === 0) {
      const chunk = store.getVerified(k, KIND.CONTENT);
      if (!chunk) throw new Error("MISSING_OR_TAMPERED_CHUNK:" + k);
      total += chunk.bytes.length;
      if (total > maxBytes) throw new Error("MAX_WALK_BYTES_EXCEEDED");
      parts.push(chunk.bytes);
      return;
    }
    const branch = store.getVerified(k, KIND.RECORD);
    if (!branch) throw new Error("MISSING_OR_TAMPERED_BRANCH:" + k);
    if (branch.obj.rule !== "uor/obj/chunk_branch/1") {
      throw new Error("UNEXPECTED_CHUNK_RULE:" + branch.obj.rule);
    }
    const bHeight = Number(new TextDecoder().decode(branch.obj.output));
    if (bHeight !== height) throw new Error("NON_CANONICAL_BRANCH_HEIGHT");
    for (const child of branch.obj.inputs) walk(child, height - 1, depth + 1);
  }

  for (const child of rootEntry.obj.inputs) {
    walk(child, rootHeight, 1);
  }

  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) { out.set(p, off); off += p.length; }
  if (contentKappa(out) !== wholeFileKappa) {
    throw new Error("WHOLE_FILE_KAPPA_MISMATCH");
  }
  return out;
}

export function buildBalancedTree(kappas, store, fanout = DEFAULT_FANOUT) {
  if (kappas.length === 0) {
    return store.putRecord(makeObject("uor/obj/chunk_branch/1", [], "0"));
  }
  let level = kappas;
  let height = 1;
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += fanout) {
      const group = level.slice(i, Math.min(i + fanout, level.length));
      next.push(store.putRecord(makeObject("uor/obj/chunk_branch/1", group, String(height))));
    }
    level = next;
    height++;
  }
  return level[0];
}

export function splitInputList(inputKappas, store, { fanout = DEFAULT_FANOUT } = {}) {
  return buildBalancedTree(inputKappas, store, fanout);
}

export function joinInputList(rootKappa, store, { maxDepth = 16, maxItems = 100000 } = {}) {
  const out = [];
  function walk(k, depth) {
    if (depth > maxDepth) throw new Error("MAX_SPLIT_DEPTH");
    const entry = store.getVerified(k, KIND.RECORD);
    if (!entry) {
      if (out.length + 1 > maxItems) throw new Error("MAX_WALK_ITEMS_EXCEEDED");
      out.push(k);
      return;
    }
    if (entry.obj.rule === "uor/obj/chunk_branch/1") {
      for (const child of entry.obj.inputs) walk(child, depth + 1);
    } else {
      if (out.length + 1 > maxItems) throw new Error("MAX_WALK_ITEMS_EXCEEDED");
      out.push(k);
    }
  }
  walk(rootKappa, 0);
  return out;
}
