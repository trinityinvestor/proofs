// Resumable streaming receiver, runtime mirror of model/src/StreamReceiver.lex.tex.
// Status: TESTED, NOT PROVED.
//
// - The reader asks for one root kappa and states the expected kind of every piece.
// - Root record first; it must have rule uor/stream/library/1 and inputs [source, theoremList].
// - Every piece is checked against its kappa (and records decoded then re-encoded) BEFORE release.
// - Parent before child: a piece must be named by an accepted record.
// - END must carry the theorem list named by the root, and every required piece must have arrived.
// - Cut or stalled stream: UNDECIDED, never PROVEN.

import {
  verifyPiece,
  formatKappa,
  contentKappa,
  rawBlake3,
  bytesToHex,
  parseKappaStrict,
  KIND,
} from "./core-bridge.mjs";
import {
  STREAM_MAGIC,
  STREAM_HEADER_BYTES,
  PIECE_HEADER_BYTES,
  MAX_PIECE_BYTES,
  PIECE_KIND,
  RULE,
  expectedKindOf,
  readU32be,
  concatBytes,
} from "./stream-format.mjs";

export class StreamReceiver {
  constructor({
    rootKappa,
    maxPieceBytes = MAX_PIECE_BYTES,
    maxExpectedKappas = 500000,
    maxTotalPieces = 500000,
    alreadyHave = null,
    onPiece = null,
    keepSourceBytes = true,
  }) {
    if (typeof rootKappa !== "string" || !/^blake3:[0-9a-f]{64}$/.test(rootKappa)) {
      throw new Error("INVALID_ROOT_KAPPA");
    }
    this.rootKappa = rootKappa;
    this.maxPieceBytes = Math.min(maxPieceBytes, MAX_PIECE_BYTES);
    this.maxExpectedKappas = maxExpectedKappas;
    this.maxTotalPieces = maxTotalPieces;
    this.alreadyHave = alreadyHave ? new Set(alreadyHave) : new Set();
    this.onPiece = onPiece;
    // keepSourceBytes=false: source pieces are handed to onPiece and then dropped, and the
    // source is not joined here. The caller hashes the source bytes in file order itself and
    // compares with fileKappa. Saves keeping the whole library in memory.
    this.keepSourceBytes = keepSourceBytes;
    this.sourceChunkSet = null;
    this.sourceChunksSeen = 0;

    this.headerParsed = false;
    this.streamMaxPiece = this.maxPieceBytes;
    this.totalPiecesHint = 0;
    this.rootSeen = false;
    this.endSeen = false;
    this.halted = false;
    this.haltReason = null;
    this.verdict = "UNDECIDED";

    this.acceptedCount = 0;
    this.bytesReceived = 0;
    this.expected = new Map([[rootKappa, PIECE_KIND.ROOT]]); // kappa -> piece kind promised by a parent
    this.acceptedKappas = new Set();
    this.objects = new Map(); // kappa -> verified piece

    this.sourceRef = null;
    this.theoremListKappa = null;
    this.fileKappa = null;
    this.sourceComplete = false;

    this.buf = new Uint8Array(0);
    this.released = [];
  }

  _halt(reason) {
    this.halted = true;
    this.haltReason = reason;
    this.verdict = "REFUSED";
    return false;
  }

  _appendBuf(chunk) {
    if (chunk.length === 0) return;
    const next = new Uint8Array(this.buf.length + chunk.length);
    next.set(this.buf, 0);
    next.set(chunk, this.buf.length);
    this.buf = next;
  }

  feedBytes(chunk) {
    if (!(chunk instanceof Uint8Array)) {
      this._halt("NON_BYTES_INPUT");
      return this._result([]);
    }
    if (this.halted) return this._result([]);
    this.bytesReceived += chunk.length;
    const releasedThisCall = [];
    const SLICE = this.maxPieceBytes;
    for (let off = 0; off < chunk.length && !this.halted; off += SLICE) {
      this._appendBuf(chunk.subarray(off, Math.min(off + SLICE, chunk.length)));
      this._drainBuffer(releasedThisCall);
    }
    return this._result(releasedThisCall);
  }

  _result(releasedThisCall) {
    return { ok: !this.halted, halted: this.halted, verdict: this.verdict, haltReason: this.haltReason, releasedThisCall };
  }

  _drainBuffer(releasedThisCall) {
    while (!this.halted) {
      if (!this.headerParsed) {
        if (this.buf.length < STREAM_HEADER_BYTES) return;
        for (let i = 0; i < STREAM_MAGIC.length; i++) {
          if (this.buf[i] !== STREAM_MAGIC[i]) return void this._halt("BAD_STREAM_MAGIC");
        }
        if (formatKappa(this.buf.subarray(5, 37)) !== this.rootKappa) return void this._halt("WRONG_ROOT_IN_HEADER");
        const streamMax = readU32be(this.buf, 37);
        if (streamMax < 64 || streamMax > this.maxPieceBytes) return void this._halt("INVALID_HEADER_MAX_PIECE");
        this.streamMaxPiece = streamMax;
        this.totalPiecesHint = readU32be(this.buf, 41);
        this.headerParsed = true;
        this.buf = this.buf.subarray(STREAM_HEADER_BYTES);
        continue;
      }
      if (this.endSeen) {
        if (this.buf.length > 0) this._halt("TRAILING_BYTES_AFTER_END");
        return;
      }
      if (this.buf.length < PIECE_HEADER_BYTES) return;
      const kind = this.buf[0];
      const kappaBytes = this.buf.subarray(1, 33);
      const payloadLen = readU32be(this.buf, 33);
      if (kind > 3) return void this._halt("UNKNOWN_PIECE_KIND:" + kind);
      if (payloadLen === 0 || payloadLen > this.streamMaxPiece) return void this._halt("OVERSIZED_OR_EMPTY_PIECE:" + payloadLen);
      if (this.buf.length < PIECE_HEADER_BYTES + payloadLen) return;
      if (this.acceptedCount >= this.maxTotalPieces) return void this._halt("FLOOD_PIECE_LIMIT_EXCEEDED");

      const expectedKappa = formatKappa(kappaBytes);
      const payload = this.buf.slice(PIECE_HEADER_BYTES, PIECE_HEADER_BYTES + payloadLen);
      this.buf = this.buf.subarray(PIECE_HEADER_BYTES + payloadLen);

      if (kind === PIECE_KIND.END) {
        this._acceptEnd(expectedKappa, payload, releasedThisCall);
        continue;
      }

      if (kind === PIECE_KIND.ROOT) {
        if (this.rootSeen) return void this._halt("DUPLICATE_ROOT_PIECE");
        if (expectedKappa !== this.rootKappa) return void this._halt("WRONG_ROOT_PIECE_KAPPA");
      } else {
        if (!this.rootSeen) return void this._halt("PIECE_BEFORE_ROOT");
        if (this.acceptedKappas.has(expectedKappa)) return void this._halt("REPEATED_PIECE:" + expectedKappa);
        if (!this.expected.has(expectedKappa)) return void this._halt("UNREQUESTED_OR_REORDERED_PIECE:" + expectedKappa);
        const promised = this.expected.get(expectedKappa);
        if (promised !== null && promised !== kind) return void this._halt("PIECE_KIND_DIFFERS_FROM_PROMISED_KIND");
        if (promised === null && kind !== PIECE_KIND.CONTENT && kind !== PIECE_KIND.RECORD) return void this._halt("PIECE_KIND_DIFFERS_FROM_PROMISED_KIND");
      }

      // The reader states the expected kind; bytes are never treated as a record just because they parse.
      const check = verifyPiece(payload, expectedKappa, expectedKindOf(kind));
      if (!check.ok) return void this._halt(check.reason);

      if (kind === PIECE_KIND.ROOT) {
        const o = check.obj;
        if (o.rule !== RULE.LIBRARY) return void this._halt("ROOT_RULE_NOT_LIBRARY:" + o.rule);
        if (o.inputs.length !== 2) return void this._halt("ROOT_MUST_NAME_SOURCE_AND_THEOREM_LIST");
        this.sourceRef = o.inputs[0];
        this.theoremListRef = o.inputs[1];
        this.rootSeen = true;
      }
      if (kind === PIECE_KIND.RECORD) {
        const o = check.obj;
        if (o.rule !== RULE.CHUNKS) return void this._halt("UNKNOWN_RECORD_RULE:" + o.rule);
        if (o.output.length !== 32) return void this._halt("CHUNK_LIST_WITHOUT_FILE_KAPPA");
        if (o.inputs.length === 0) return void this._halt("EMPTY_CHUNK_LIST");
        // Only the source chunk list carries the file kappa; the theorem list chunk list carries
        // the theorem list kappa in its output.
        if (expectedKappa === this.sourceRef) this.fileKappa = formatKappa(o.output);
        if (expectedKappa === this.theoremListRef) this.theoremListKappaFromList = formatKappa(o.output);
      }

      this.expected.delete(expectedKappa);
      this.acceptedKappas.add(expectedKappa);
      this.acceptedCount++;
      const piece = { kind, kappa: expectedKappa, bytes: payload, obj: check.obj ?? null, inputs: check.inputs };
      const isSourceChunk = this.sourceChunkSet !== null && this.sourceChunkSet.has(expectedKappa);
      if (!this.keepSourceBytes && isSourceChunk) {
        this.objects.set(expectedKappa, { kind, kappa: expectedKappa, bytes: null, obj: null, inputs: [] });
        this.sourceChunksSeen++;
        if (this.sourceChunksSeen === this.sourceChunkSet.size) this.sourceComplete = true;
      } else if (!this.keepSourceBytes && kind === PIECE_KIND.CONTENT && expectedKappa === this.sourceRef) {
        this.objects.set(expectedKappa, { kind, kappa: expectedKappa, bytes: null, obj: null, inputs: [] });
        this.fileKappa = expectedKappa;
        this.sourceComplete = true;
      } else {
        this.objects.set(expectedKappa, piece);
      }

      if (check.obj) {
        for (const child of check.obj.inputs) {
          if (child === expectedKappa) return void this._halt("CYCLE_DETECTED:" + child);
          if (this.acceptedKappas.has(child) || this.alreadyHave.has(child)) continue;
          if (!this.expected.has(child)) {
            if (this.expected.size >= this.maxExpectedKappas) return void this._halt("FLOOD_EXPECTED_SET_LIMIT");
            // child kind: root names source (record or content) and theorem list (content);
            // chunk list names chunks (content). Kind is confirmed when the piece arrives.
            let childKind = PIECE_KIND.CONTENT;
            if (kind === PIECE_KIND.ROOT) childKind = null; // source or theorem list: content, or a chunk list record
            this.expected.set(child, childKind);
          }
        }
      }
      this._maybeAssembleSource();
      if (this.halted) return;
      this._maybeAssembleTheoremList();
      if (this.halted) return;

      if (this.onPiece) this.onPiece(piece);
      else this.released.push(piece);
      releasedThisCall.push(piece);
    }
  }

  _maybeAssembleSource() {
    if (!this.rootSeen || this.sourceComplete) return;
    const src = this.objects.get(this.sourceRef) ?? null;
    if (this.sourceRef === this.theoremListKappa) return void this._halt("SOURCE_AND_THEOREM_LIST_SAME");
    if (src) {
      if (src.kind === PIECE_KIND.CONTENT) {
        this.sourceBytes = src.bytes;
        this.fileKappa = src.kappa;
        this.sourceComplete = true;
      } else if (src.kind === PIECE_KIND.RECORD && !this.keepSourceBytes) {
        if (this.sourceChunkSet === null) {
          this.sourceChunkSet = new Set(src.obj.inputs);
          for (const ck of src.obj.inputs) if (this.objects.has(ck)) this.sourceChunksSeen++;
        }
        if (this.sourceChunksSeen === this.sourceChunkSet.size) this.sourceComplete = true;
        return;
      } else if (src.kind === PIECE_KIND.RECORD) {
        const chunks = [];
        for (const ck of src.obj.inputs) {
          const c = this.objects.get(ck);
          if (!c) return;
          chunks.push(c.bytes);
        }
        const joined = concatBytes(chunks);
        if (contentKappa(joined) !== this.fileKappa) return void this._halt("FILE_KAPPA_MISMATCH_AFTER_JOIN");
        this.sourceBytes = joined;
        this.sourceComplete = true;
      }
      return;
    }
    // source not yet arrived: if it is a chunk list, its kind is learned on arrival
  }

  _maybeAssembleTheoremList() {
    if (!this.rootSeen || this.theoremListComplete) return;
    const ref = this.objects.get(this.theoremListRef);
    if (!ref) return;
    if (ref.kind === PIECE_KIND.CONTENT) {
      this.theoremListBytes = ref.bytes;
      this.theoremListComplete = true;
    } else if (ref.kind === PIECE_KIND.RECORD) {
      const chunks = [];
      for (const ck of ref.obj.inputs) {
        const c = this.objects.get(ck);
        if (!c) return;
        chunks.push(c.bytes);
      }
      const joined = concatBytes(chunks);
      if (contentKappa(joined) !== formatKappa(ref.obj.output)) return void this._halt("THEOREM_LIST_KAPPA_MISMATCH_AFTER_JOIN");
      this.theoremListBytes = joined;
      this.theoremListComplete = true;
    }
  }

  _acceptEnd(expectedKappa, payload, releasedThisCall) {
    if (!this.rootSeen) return void this._halt("END_BEFORE_ROOT");
    if (payload.length !== 32) return void this._halt("END_PAYLOAD_NOT_32_BYTES");
    const check = verifyPiece(payload, expectedKappa, KIND.CONTENT);
    if (!check.ok) return void this._halt("END_" + check.reason);
    const committed = formatKappa(payload);
    for (const k of this.expected.keys()) {
      if (!this.alreadyHave.has(k)) return void this._halt("END_WITH_MISSING_PIECES:" + this.expected.size);
    }
    if (!this.theoremListComplete) return void this._halt("END_BEFORE_THEOREM_LIST_COMPLETE");
    if (!this.sourceComplete && this.alreadyHave.size === 0) return void this._halt("END_BEFORE_SOURCE_COMPLETE");
    if (contentKappa(this.theoremListBytes) !== committed) return void this._halt("END_COMMITS_TO_DIFFERENT_THEOREM_LIST");
    this.theoremListKappa = committed;
    this.endSeen = true;
    this.acceptedCount++;
    if (this.buf.length > 0) return void this._halt("TRAILING_BYTES_AFTER_END");
    const piece = { kind: PIECE_KIND.END, kappa: expectedKappa, bytes: payload, obj: null, inputs: [] };
    if (this.onPiece) this.onPiece(piece);
    else this.released.push(piece);
    releasedThisCall.push(piece);
  }

  /** Transport verdict. PROVEN/REFUSED of theorems is decided by the checker, not here. */
  finish() {
    if (this.halted) {
      this.verdict = "REFUSED";
      return { verdict: "REFUSED", reason: this.haltReason, acceptedCount: this.acceptedCount, missingCount: this.expected.size };
    }
    const missing = [...this.expected.keys()].filter((k) => !this.alreadyHave.has(k));
    if (!this.headerParsed || !this.rootSeen || !this.endSeen || this.buf.length > 0 || missing.length > 0) {
      this.verdict = "UNDECIDED";
      const reason = !this.headerParsed ? "CUT_BEFORE_HEADER"
        : !this.rootSeen ? "CUT_BEFORE_ROOT"
        : this.buf.length > 0 ? "CUT_MID_FRAME"
        : missing.length > 0 ? "MISSING_PIECES:" + missing.length
        : "CUT_BEFORE_END";
      return { verdict: "UNDECIDED", reason, acceptedCount: this.acceptedCount, missingCount: missing.length };
    }
    this.verdict = "ACCEPTED";
    return { verdict: "ACCEPTED", reason: "COMPLETE", acceptedCount: this.acceptedCount, missingCount: 0 };
  }

  saveState() {
    const core = {
      v: 2,
      rootKappa: this.rootKappa,
      maxPieceBytes: this.maxPieceBytes,
      maxExpectedKappas: this.maxExpectedKappas,
      maxTotalPieces: this.maxTotalPieces,
      headerParsed: this.headerParsed,
      streamMaxPiece: this.streamMaxPiece,
      totalPiecesHint: this.totalPiecesHint,
      rootSeen: this.rootSeen,
      endSeen: this.endSeen,
      halted: this.halted,
      haltReason: this.haltReason,
      verdict: this.verdict,
      acceptedCount: this.acceptedCount,
      bytesReceived: this.bytesReceived,
      expected: [...this.expected.entries()].sort(),
      acceptedKappas: [...this.acceptedKappas].sort(),
      alreadyHave: [...this.alreadyHave].sort(),
      sourceRef: this.sourceRef,
      theoremListKappa: this.theoremListKappa,
      fileKappa: this.fileKappa,
      objects: [...this.objects.values()].map((p) => [p.kappa, p.kind, bytesToHex(p.bytes)]),
      bufHex: bytesToHex(this.buf),
    };
    const stateKappa = formatKappa(rawBlake3(new TextEncoder().encode(JSON.stringify(core))));
    return { core, stateKappa };
  }

  static restoreState(saved, { onPiece = null } = {}) {
    if (!saved || typeof saved !== "object" || !saved.core || typeof saved.stateKappa !== "string") {
      return { ok: false, verdict: "REFUSED", reason: "MALFORMED_SAVED_STATE" };
    }
    const actual = formatKappa(rawBlake3(new TextEncoder().encode(JSON.stringify(saved.core))));
    if (actual !== saved.stateKappa) return { ok: false, verdict: "REFUSED", reason: "ALTERED_RESUME_STATE" };
    const c = saved.core;
    if (c.v !== 2 || typeof c.rootKappa !== "string" || !/^blake3:[0-9a-f]{64}$/.test(c.rootKappa)) {
      return { ok: false, verdict: "REFUSED", reason: "INVALID_SAVED_CORE" };
    }
    const r = new StreamReceiver({
      rootKappa: c.rootKappa,
      maxPieceBytes: c.maxPieceBytes,
      maxExpectedKappas: c.maxExpectedKappas,
      maxTotalPieces: c.maxTotalPieces,
      alreadyHave: c.alreadyHave,
      onPiece,
    });
    Object.assign(r, {
      headerParsed: Boolean(c.headerParsed),
      streamMaxPiece: c.streamMaxPiece,
      totalPiecesHint: c.totalPiecesHint,
      rootSeen: Boolean(c.rootSeen),
      endSeen: Boolean(c.endSeen),
      halted: Boolean(c.halted),
      haltReason: c.haltReason,
      verdict: c.verdict,
      acceptedCount: c.acceptedCount,
      bytesReceived: c.bytesReceived,
      sourceRef: c.sourceRef,
      theoremListKappa: c.theoremListKappa,
      fileKappa: c.fileKappa,
    });
    r.expected = new Map(c.expected);
    r.acceptedKappas = new Set(c.acceptedKappas);
    for (const [k, kind, hex] of c.objects) {
      const bytes = new Uint8Array(Buffer.from(hex, "hex"));
      // recheck every saved object against its kappa before trusting resumed state
      const v = verifyPiece(bytes, k, kind === PIECE_KIND.CONTENT ? KIND.CONTENT : KIND.RECORD);
      if (!v.ok) return { ok: false, verdict: "REFUSED", reason: "SAVED_OBJECT_DOES_NOT_REHASH:" + k };
      r.objects.set(k, { kind, kappa: k, bytes, obj: v.obj ?? null, inputs: v.inputs });
    }
    if (typeof c.bufHex !== "string" || c.bufHex.length % 2 !== 0 || !/^[0-9a-f]*$/.test(c.bufHex)) {
      return { ok: false, verdict: "REFUSED", reason: "INVALID_SAVED_BUF" };
    }
    r.buf = c.bufHex.length ? new Uint8Array(Buffer.from(c.bufHex, "hex")) : new Uint8Array(0);
    r._maybeAssembleSource();
    if (r.halted) return { ok: false, verdict: "REFUSED", reason: r.haltReason };
    return { ok: true, receiver: r };
  }
}

function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

export { parseKappaStrict };
