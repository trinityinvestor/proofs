#!/usr/bin/env node
// Tests for the multi core Metamath checker mm-par. Splitting work across cores is TESTED, not proved.
// Without the built mm-par, prints NOT RUN and exits 0.
import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import os from "node:os";
import { checkMmFile } from "../rules/metamath/js/mm-loader.mjs";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const BIN = path.join(ROOT, "rules", "metamath", "lean-host", ".lake", "build", "bin", process.platform === "win32" ? "mm-par.exe" : "mm-par");
if (!fs.existsSync(BIN)) {
  console.log("NOT RUN multi core Metamath checker tests: mm-par is not built. Build it with Lean 4 (v4.32.2): node scripts/build-metamath-parallel.mjs");
  process.exit(0);
}
let pass = 0, fail = 0;
const ok = (name, cond, detail = "") => { if (cond) { pass++; console.log("PASS    " + name + (detail ? ": " + detail : "")); } else { fail++; console.log("FAIL    " + name + (detail ? ": " + detail : "")); } };
const run = (file, workers, dump) => {
  const args = ["--check", file, "--workers", String(workers)];
  if (dump) args.push("--dump", dump);
  const r = spawnSync(BIN, args, { encoding: "latin1", timeout: 120000 });
  return { code: r.status, out: (r.stdout || "").trim() };
};
const verdict = (out) => out.split("\t").slice(0, 3).join(" ");

// Collect Metamath files shipped in this repository.
const files = [];
const walk = (d) => { for (const e of fs.readdirSync(d, { withFileTypes: true })) { const p = path.join(d, e.name); if (e.isDirectory()) walk(p); else if (e.name.endsWith(".mm")) files.push(p); } };
for (const d of ["examples", "tests/metamath-rules", "tests/metamath-extra", "rules/metamath-stream/tests"]) walk(path.join(ROOT, d));
files.sort();

const tmp = fs.mkdtempSync(path.join(fs.realpathSync(process.env.RUNNER_TEMP || os.tmpdir()), "uor-mm-par-"));
let sameWorkers = 0, diffWorkers = 0, agreeNode = 0, disagreeNode = 0, skippedInclude = 0;
const diffs = [];
try {
  for (const f of files) {
    const rel = path.relative(ROOT, f).split(path.sep).join("/");
    const d1 = path.join(tmp, "w1.tsv"), d4 = path.join(tmp, "w4.tsv");
    const a = run(f, 1, d1), b = run(f, 4, d4);
    const dumpSame = fs.existsSync(d1) && fs.existsSync(d4) ? fs.readFileSync(d1, "utf8") === fs.readFileSync(d4, "utf8") : fs.existsSync(d1) === fs.existsSync(d4);
    if (a.code === b.code && verdict(a.out) === verdict(b.out) && dumpSame) sameWorkers++;
    else { diffWorkers++; diffs.push(rel + ": 1 worker " + a.out + " | 4 workers " + b.out); }
    const text = fs.readFileSync(f, "latin1");
    if (/\$\[/.test(text)) { skippedInclude++; continue; }
    const n = checkMmFile(f);
    const nodeAccepts = n.status === "ok" && n.theorems > 0;
    const parAccepts = a.code === 0;
    // A file with no theorems is UNDECIDED for the command line tool; compare only accept against refuse otherwise.
    if (nodeAccepts === parAccepts || (n.status === "ok" && n.theorems === 0)) agreeNode++;
    else { disagreeNode++; diffs.push(rel + ": mm-par " + a.out + " | node " + n.status + " theorems " + n.theorems + " " + (n.message || "")); }
  }
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
ok("1 worker and 4 workers give the same result", diffWorkers === 0, sameWorkers + " of " + files.length + " files agree");
ok("mm-par and the Node.js Metamath checker agree", disagreeNode === 0, agreeNode + " agree, " + disagreeNode + " differ, " + skippedInclude + " files with includes not compared");
for (const d of diffs.slice(0, 20)) console.log("  " + d);
const hol = path.join(ROOT, "rules", "metamath-stream", "tests", "examples", "hol.mm");
const h = run(hol, 4);
ok("hol.mm accepted with 4 workers", h.code === 0 && h.out.startsWith("OK\t151\t"), h.out);
console.log("MULTI CORE METAMATH: " + pass + " passed, " + fail + " failed");
process.exit(fail ? 1 : 0);
