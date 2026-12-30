# UOR Streaming Format Specification (v1, draft)

Status: Provisional (aligned with the `uor/obj/1` object form).
Every object payload inside a stream piece is encoded and decoded strictly via `lexlean-core/lib/object.mjs`.

## 1. Wire Framing
- **Stream Header (45 bytes):**
  - `magic`: 5 bytes `"UORS\x01"`
  - `rootKappa`: 32 raw BLAKE3 bytes (must equal the reader's requested root κ)
  - `maxPieceBytes`: `u32be` (must satisfy `64 <= maxPieceBytes <= 262144`)
  - `totalPiecesHint`: `u32be` (advisory count; 0 for open/live streams)
- **Piece Frame (37 + payloadLen bytes):**
  - `kind`: `u8` (`0 = ROOT`, `1 = OBJECT`, `2 = THEOREM`, `3 = END`)
  - `expectedKappa`: 32 raw BLAKE3 bytes (`0x00*32` for `END`)
  - `payloadLen`: `u32be` (`1 <= payloadLen <= maxPieceBytes`; `0` for `END`)
  - `payload`: `payloadLen` bytes of canonical `uor/obj/1` encoded object

## 2. Ordering Invariants
1. **Root first:** Piece 0 must have `kind = ROOT` and `expectedKappa == rootKappa`.
2. **Parent before child:** Every subsequent piece's `expectedKappa` must already be in the receiver's `expectedKappas` set (populated only from `inputs` of already-verified parents). Unrequested, extra, or reordered pieces are refused immediately.
3. **Dependencies before users:** The sender emits dependency objects before theorem objects that cite them, so a theorem can be checked and given a verdict as soon as its piece arrives.

## 3. Piece Size and Memory Bound
- **Maximum piece size:** `262,144` bytes (256 KiB), matching `core/object.mjs`. Larger payloads are deterministically split into 256 KiB `uor/obj/chunk_leaf/1` leaves under `uor/obj/chunk_branch/1` branches.
- **Stated memory bound:**
  - Partial frame receive buffer: `<= 2 * 256 KiB + 1 KiB` (513 KiB).
  - Checker work queue (with backpressure): bounded to `MAX_QUEUE_ITEMS = 64` and `MAX_QUEUE_BYTES = 8 MiB`.
  - Statement index: compact metadata + 32-byte κs per statement; proof bodies are discarded after checking. Memory does not grow with total proof bytes streamed.

## 4. What O(1) Means Here
- **O(1) lookup:** Checking whether a κ (object, subtree, or saved theorem verdict) is already known takes constant time in a hash table.
- **O(1) bounded work and memory per piece:** Each piece is capped at 256 KiB, verified in bounded time and fixed buffer memory, and released immediately.
- **What is NOT O(1):** BLAKE3 hashing is linear in the bytes hashed, and checking a brand-new proof takes time proportional to that proof's size (done once, then cached under its input κs).
