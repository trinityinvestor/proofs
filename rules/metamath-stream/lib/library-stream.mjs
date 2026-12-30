// Library stream session: takes a library as a stream of kappa addressed pieces, checks every
// piece before release (lib/receiver.mjs), passes released source bytes in file order to the
// checker generated from the LexLean model (vendor/kernel stream-checker --stream-stdin), and
// reports theorem verdicts as the checker prints them.
//
// Library verdict:
//   REFUSED    a piece failed, or the checker refused the library, or the theorem list named by
//              the root differs from the theorems the checker found.
//   UNDECIDED  the stream was cut before END, or the checker died before DONE/FAILED.
//   ACCEPTED   END arrived, every piece arrived, the checker printed DONE, and the theorem list
//              equals the list of theorems the checker checked, in order.
// Individual theorem verdicts: PROVEN or REFUSED from the checker; every listed theorem without
// a verdict is UNDECIDED.
// Status: TESTED, NOT PROVED.

import { spawn } from "node:child_process";
import { StreamReceiver } from "./receiver.mjs";
import { PIECE_KIND } from "./stream-format.mjs";
import { checkerPath, checkerKappaOf } from "./checker.mjs";
import { createHasher } from "../hash/blake3_fast.mjs";

export class LibraryStreamSession {
  constructor({ rootKappa, onVerdict = null, onEvent = null, checkerBinary = checkerPath(), killCheckerAfter = null } = {}) {
    this.t0 = process.hrtime.bigint();
    this.onVerdict = onVerdict;
    this.onEvent = onEvent;
    this.checkerBinary = checkerBinary;
    this.checkerKappa = checkerKappaOf(checkerBinary);
    this.killCheckerAfter = killCheckerAfter; // test hook: kill the checker after n verdicts
    this.receiver = new StreamReceiver({ rootKappa, onPiece: (p) => this._onPiece(p), keepSourceBytes: false });
    this.sourceHasher = createHasher();
    this.sourceChunkSet = null;
    this.sourceChunks = null; // ordered kappas of source pieces, once known
    this.sourceIsSingle = false;
    this.nextChunk = 0;
    this.held = new Map();
    this.sourceBytesFed = 0;
    this.proc = null;
    this.checkerOut = "";
    this.checkerDone = null; // {status, ...}
    this.checkerExited = false;
    this.verdicts = []; // {index,label,verdict,code,atMs}
    this.firstVerdictMs = null;
    this.stdinEnded = false;
    this.checkerExitPromise = null;
  }

  ms() {
    return Number(process.hrtime.bigint() - this.t0) / 1e6;
  }

  _startChecker() {
    if (this.proc) return;
    this.proc = spawn(this.checkerBinary, ["--stream-stdin"], { stdio: ["pipe", "pipe", "inherit"] });
    this.proc.stdout.setEncoding("latin1");
    this.proc.stdout.on("data", (d) => this._onCheckerData(d));
    this.proc.stdin.on("error", () => {});
    this.checkerExitPromise = new Promise((resolve) => {
      this.proc.on("exit", (code, signal) => {
        this.checkerExited = true;
        this.checkerExit = { code, signal };
        // stdout may still be draining; resolve on close instead
      });
      this.proc.on("close", (code, signal) => {
        this.checkerExited = true;
        this.checkerExit = { code, signal };
        this._flushCheckerLines(true);
        resolve(this.checkerExit);
      });
    });
  }

  _onCheckerData(d) {
    this.checkerOut += d;
    this._flushCheckerLines(false);
  }

  _flushCheckerLines(final) {
    let nl;
    while ((nl = this.checkerOut.indexOf("\n")) >= 0) {
      const line = this.checkerOut.slice(0, nl);
      this.checkerOut = this.checkerOut.slice(nl + 1);
      this._checkerLine(line);
    }
    if (final && this.checkerOut.length) {
      this._checkerLine(this.checkerOut);
      this.checkerOut = "";
    }
  }

  _checkerLine(line) {
    const f = line.split("\t");
    if (f[0] === "THM") {
      // Early lines are provisional: CHECKED_SO_FAR (or PROVEN from an older checker build).
      // The final PROVEN is given only by finish(), and only when the library is ACCEPTED.
      const early = f[3] === "PROVEN" ? "CHECKED_SO_FAR" : f[3];
      const v = {
        index: Number(f[1]),
        label: f[2],
        verdict: early,
        provisional: early === "CHECKED_SO_FAR",
        code: f[5] !== undefined ? Number(f[5]) : null,
        atMs: this.ms(),
        sourceBytesFed: this.sourceBytesFed,
      };
      if (this.firstVerdictMs === null) this.firstVerdictMs = v.atMs;
      this.verdicts.push(v);
      if (this.onVerdict) this.onVerdict(v);
      if (this.killCheckerAfter !== null && this.verdicts.length >= this.killCheckerAfter) {
        this.proc.kill("SIGKILL");
      }
    } else if (f[0] === "DONE") {
      this.checkerDone = { status: "DONE", theorems: Number(f[1]), axioms: Number(f[2]) };
    } else if (f[0] === "FAILED") {
      this.checkerDone = { status: "FAILED", code: Number(f[1]), checked: Number(f[2]), message: f[4] ?? "" };
    }
  }

  _feedSource(bytes) {
    this._startChecker();
    this.sourceHasher.update(bytes);
    this.sourceBytesFed += bytes.length;
    if (!this.proc.killed) this.proc.stdin.write(bytes);
  }

  _onPiece(p) {
    const r = this.receiver;
    if (p.kind === PIECE_KIND.END) return;
    if (p.kind === PIECE_KIND.ROOT) return;
    if (r.sourceRef === null) return;
    if (p.kappa === r.sourceRef) {
      if (p.kind === PIECE_KIND.CONTENT) {
        this.sourceIsSingle = true;
        this._feedSource(p.bytes);
        this.sourceAllFed = true;
      } else {
        this.sourceChunks = p.obj.inputs.slice();
        this.sourceChunkSet = new Set(this.sourceChunks);
        this.sourceIndex = new Map(this.sourceChunks.map((k, i) => [k, i]));
        this._drainChunks();
      }
      return;
    }
    if (this.sourceChunkSet && this.sourceChunkSet.has(p.kappa)) {
      this.held.set(p.kappa, p.bytes);
      this._drainChunks();
    }
  }

  _drainChunks() {
    while (this.nextChunk < this.sourceChunks.length) {
      const k = this.sourceChunks[this.nextChunk];
      if (!this.held.has(k)) return;
      const b = this.held.get(k);
      this.held.delete(k);
      this._feedSource(b);
      this.nextChunk++;
    }
    this.sourceAllFed = true;
  }

  feedBytes(chunk) {
    return this.receiver.feedBytes(chunk);
  }

  /** End of stream. Returns library verdict and theorem verdicts. */
  async finish() {
    const t = this.receiver.finish();
    const r = this.receiver;
    let theoremList = null;
    if (r.theoremListComplete) {
      theoremList = Buffer.from(r.theoremListBytes).toString("latin1").split("\n");
    }
    if (this.proc && !this.stdinEnded) {
      this.stdinEnded = true;
      this.proc.stdin.end();
    }
    if (this.proc) await this.checkerExitPromise;
    const checkerDied = this.proc ? this.checkerDone === null : false;
    const byLabel = new Map();
    for (const v of this.verdicts) byLabel.set(v.label, v);
    const theorems = [];
    if (theoremList) {
      for (const label of theoremList) {
        const v = byLabel.get(label);
        theorems.push({ label, verdict: v ? v.verdict : "UNDECIDED" });
      }
    } else {
      for (const v of this.verdicts) theorems.push({ label: v.label, verdict: v.verdict });
    }
    let verdict;
    let reason;
    if (t.verdict === "REFUSED") {
      verdict = "REFUSED";
      reason = t.reason;
    } else if (t.verdict === "UNDECIDED") {
      verdict = "UNDECIDED";
      reason = t.reason;
    } else if (!this.proc) {
      verdict = "UNDECIDED";
      reason = "NO_SOURCE_REACHED_CHECKER";
    } else if (checkerDied) {
      verdict = "UNDECIDED";
      reason = "CHECKER_DIED_BEFORE_DONE:" + JSON.stringify(this.checkerExit);
    } else if (this.checkerDone.status === "FAILED") {
      verdict = "REFUSED";
      reason = "CHECKER_FAILED:" + this.checkerDone.code + ":" + this.checkerDone.message;
    } else {
      const checked = this.verdicts.map((v) => v.label);
      const listed = theoremList ?? [];
      const same = checked.length === listed.length && checked.every((l, i) => l === listed[i]);
      if (!same) {
        verdict = "REFUSED";
        const cs = new Set(checked);
        const ls = new Set(listed);
        const absent = listed.filter((l) => !cs.has(l));
        const unlisted = checked.filter((l) => !ls.has(l));
        reason = "THEOREM_LIST_MISMATCH:listed=" + listed.length + ",checked=" + checked.length +
          ",listed_but_absent=" + absent.length + ",checked_but_not_listed=" + unlisted.length;
      } else if (this.verdicts.some((v) => v.verdict !== "CHECKED_SO_FAR")) {
        verdict = "REFUSED";
        reason = "THEOREM_NOT_PROVEN";
      } else if (this.checkerDone.theorems !== checked.length) {
        verdict = "REFUSED";
        reason = "CHECKER_COUNT_MISMATCH";
      } else {
        verdict = "ACCEPTED";
        reason = "COMPLETE";
      }
    }
    // Source bytes fed to the checker, hashed in file order, must match the file kappa named by
    // the root. The receiver no longer joins the source, so this check lives here.
    const srcKappa = this.sourceBytesFed > 0 || r.sourceComplete ? this.sourceHasher.finishKappa() : null;
    if (verdict === "ACCEPTED" || t.verdict === "ACCEPTED") {
      if (r.fileKappa && srcKappa !== r.fileKappa) {
        verdict = "REFUSED";
        reason = "SOURCE_KAPPA_MISMATCH";
      }
    }
    // Final theorem verdicts. PROVEN only when the whole library is ACCEPTED (DONE arrived,
    // END arrived, theorem list matches). Otherwise a theorem checked so far is UNDECIDED,
    // never PROVEN.
    for (const x of theorems) {
      if (x.verdict === "CHECKED_SO_FAR" || x.verdict === "PROVEN") {
        x.verdict = verdict === "ACCEPTED" ? "PROVEN" : "UNDECIDED";
        if (verdict !== "ACCEPTED") x.checkedSoFar = true;
      }
    }
    return {
      verdict,
      reason,
      transport: t,
      checker: this.checkerDone,
      checkerKappa: this.checkerKappa,
      theorems,
      proven: theorems.filter((x) => x.verdict === "PROVEN").length,
      refused: theorems.filter((x) => x.verdict === "REFUSED").length,
      undecided: theorems.filter((x) => x.verdict === "UNDECIDED").length,
      firstVerdictMs: this.firstVerdictMs,
      totalMs: this.ms(),
      sourceBytesFed: this.sourceBytesFed,
      bytesReceived: r.bytesReceived,
      sourceKappa: srcKappa,
      fileKappa: r.fileKappa ?? null,
      sourceMatchesFileKappa: r.fileKappa ? srcKappa === r.fileKappa : null,
      theoremList,
    };
  }
}
