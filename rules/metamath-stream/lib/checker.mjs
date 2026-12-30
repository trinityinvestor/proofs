// Small interface to the checker generated from the LexLean model.
// The verdicts come from vendor/kernel/.lake/build/bin/stream-checker, compiled from
// vendor/kernel/UniversalKernel/MmKernel.lean, which is byte identical to the Lean emitted
// from the LexLean model in universal-kernel. This file only starts it, sends file paths,
// and reads verdict lines. A parallel build of the same checker can replace the binary
// through UOR_STREAM_CHECKER, as long as it speaks the same line protocol:
//   stdin:  CHECK <path> [FROM n] | QUIT
//   stdout: THM <index> <label> PROVEN|REFUSED <ms> [code] ... DONE <thms> <axioms> <ms>
//           or FAILED <code> <checked> <ms> <message>
// The checker kappa is BLAKE3 of the exact binary bytes that run, never a name or version.
// Status: TESTED, NOT PROVED.

import fs from "node:fs";
import path from "node:path";
import { spawn } from "node:child_process";
import { fileURLToPath } from "node:url";
import { contentKappa } from "./core-bridge.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const DEFAULT_CHECKER = path.join(HERE, "..", "checker", ".lake", "build", "bin", "stream-checker");

export function checkerPath() {
  return process.env.UOR_STREAM_CHECKER ? path.resolve(process.env.UOR_STREAM_CHECKER) : DEFAULT_CHECKER;
}

export function checkerKappaOf(file = checkerPath()) {
  return contentKappa(new Uint8Array(fs.readFileSync(file)));
}

export class LexLeanChecker {
  constructor({ binary = checkerPath() } = {}) {
    this.binary = binary;
    this.kappa = checkerKappaOf(binary); // read once at start
    this.proc = null;
    this.buf = "";
    this.pending = null;
  }

  start() {
    if (this.proc) return;
    this.proc = spawn(this.binary, ["--serve"], { stdio: ["pipe", "pipe", "inherit"] });
    this.proc.stdout.setEncoding("latin1");
    this.proc.stdout.on("data", (d) => this._onData(d));
    this.proc.on("exit", () => {
      if (this.pending) {
        const p = this.pending;
        this.pending = null;
        p.resolve({ status: "FAILED", code: -1, checked: 0, message: "CHECKER_EXITED", theorems: p.theorems });
      }
      this.proc = null;
    });
  }

  _onData(d) {
    this.buf += d;
    let nl;
    while ((nl = this.buf.indexOf("\n")) >= 0) {
      const line = this.buf.slice(0, nl);
      this.buf = this.buf.slice(nl + 1);
      const p = this.pending;
      if (!p) continue;
      const f = line.split("\t");
      if (f[0] === "THM") {
        const t = { index: Number(f[1]), label: f[2], verdict: f[3], ms: Number(f[4]), code: f[5] !== undefined ? Number(f[5]) : null };
        p.theorems.push(t);
        if (p.onTheorem) p.onTheorem(t);
      } else if (f[0] === "DONE") {
        this.pending = null;
        p.resolve({ status: "DONE", theorems: p.theorems, count: Number(f[1]), axioms: Number(f[2]), ms: Number(f[3]) });
      } else if (f[0] === "FAILED") {
        this.pending = null;
        p.resolve({ status: "FAILED", code: Number(f[1]), checked: Number(f[2]), ms: Number(f[3]), message: f[4] ?? "", theorems: p.theorems });
      }
    }
  }

  /** Check a Metamath file. onTheorem is called as each verdict arrives. */
  checkFile(file, { onTheorem = null, from = 0 } = {}) {
    this.start();
    if (this.pending) return Promise.reject(new Error("CHECKER_BUSY"));
    return new Promise((resolve) => {
      this.pending = { resolve, onTheorem, theorems: [] };
      this.proc.stdin.write("CHECK " + file + (from ? " FROM " + from : "") + "\n");
    });
  }

  close() {
    if (this.proc) {
      this.proc.stdin.write("QUIT\n");
      this.proc.stdin.end();
      this.proc = null;
    }
  }
}
