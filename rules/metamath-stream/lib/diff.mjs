// Root-to-root Merkle/DAG difference: compare two root kappas, skip every matching
// subtree, and stream ONLY the missing objects.
// Status: TESTED, NOT PROVED (runner code outside the LexLean model).

import { buildStreamBytes } from "./stream-format.mjs";

/**
 * Compute the set of all kappas reachable from oldRootKappa in oldStore (if receiver
 * doesn't already maintain an indexed set).
 */
export function collectSubtreeKappas(rootKappa, store) {
  const seen = new Set();
  const stack = [rootKappa];
  while (stack.length > 0) {
    const k = stack.pop();
    if (seen.has(k)) continue;
    const entry = store.get(k);
    if (!entry) continue;
    seen.add(k);
    for (const child of entry.obj.inputs) {
      if (!seen.has(child)) stack.push(child);
    }
  }
  return seen;
}

/**
 * Compute the difference between oldRootKappa and newRootKappa and build a
 * minimal verifiable stream containing ONLY the missing objects.
 *
 * - If oldRootKappa === newRootKappa: 0 bytes need to move!
 * - Otherwise: every subtree whose kappa is already in knownSet is skipped in O(1).
 */
export function buildDiffStream(oldRootKappa, newRootKappa, newStore, knownSet) {
  if (oldRootKappa === newRootKappa) {
    return {
      identical: true,
      bytes: new Uint8Array(0),
      objectsSent: 0,
      subtreesSkipped: 1,
    };
  }

  let subtreesSkipped = 0;
  let objectsSent = 0;
  const visited = new Set();
  const queue = [newRootKappa];
  let qi = 0;
  while (qi < queue.length) {
    const k = queue[qi++];
    if (visited.has(k)) continue;
    if (knownSet.has(k)) {
      subtreesSkipped++;
      continue;
    }
    visited.add(k);
    objectsSent++;
    const entry = newStore.get(k);
    if (!entry) throw new Error("DIFF_MISSING_IN_NEW_STORE:" + k);
    for (const child of entry.obj.inputs) {
      if (!visited.has(child)) queue.push(child);
    }
  }

  const bytes = buildStreamBytes(newRootKappa, newStore, { skipSet: knownSet });
  return {
    identical: false,
    bytes,
    objectsSent,
    subtreesSkipped,
  };
}
