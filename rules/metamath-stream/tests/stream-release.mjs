#!/usr/bin/env node
// Tests for the streaming Metamath checker. Reader, hashing and incremental logic are TESTED, not proved.
// Needs the stream checker built with Lean 4 (v4.32.2). Without it, prints NOT RUN and exits 0.
//   node rules/metamath-stream/tests/stream-release.mjs [--attacks N]
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { checkerPath } from "../lib/checker.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ai = process.argv.indexOf("--attacks");
const ATTACKS = ai > 0 ? Number(process.argv[ai + 1]) : 550;
let pass = 0, fail = 0;
const ok = (name, cond, detail = "") => { if (cond) { pass++; console.log("PASS    " + name + (detail ? ": " + detail : "")); } else { fail++; console.log("FAIL    " + name + (detail ? ": " + detail : "")); } };

const bin = checkerPath();
if (!fs.existsSync(bin)) {
  console.log("NOT RUN streaming Metamath checker tests: the stream checker is not built. Build it with Lean 4 (v4.32.2): cd rules/metamath-stream/checker && lake build stream-checker");
  process.exit(0);
}

// 1. Early verdict cases: each bad file must end with FAILED and never print PROVEN.
const early = (f) => { const r = spawnSync(bin, ["--stream-stdin"], { input: fs.readFileSync(path.join(HERE, "early", f)), encoding: "latin1" }); return { code: r.status, out: r.stdout }; };
for (const f of fs.readdirSync(path.join(HERE, "early")).filter((x) => x.startsWith("a")).sort()) {
  const r = early(f);
  ok("early case " + f + " refused", r.code !== 0 && /FAILED/.test(r.out) && !/\bPROVEN\b/.test(r.out), "exit " + r.code + "; " + r.out.trim().split("\n").pop());
}
{ const r = early("demo0.mm"); ok("early case demo0.mm accepted", r.code === 0 && /DONE/.test(r.out), "exit " + r.code); }

// 2. Library stream session over local HTTP, demo0.mm and hol.mm.
for (const f of ["demo0.mm", "hol.mm"]) {
  const r = spawnSync(process.execPath, [path.join(HERE, "..", "demo", "serve-demo.mjs"), path.join(HERE, "examples", f)], { encoding: "utf8", timeout: 120000 });
  const line = (r.stdout || "").trim().split("\n").pop();
  ok("stream session " + f, r.status === 0 && /library ACCEPTED/.test(line) && /source matches file kappa true/.test(line), line);
}

// 3. Session attacks.
{
  const r = spawnSync(process.execPath, [path.join(HERE, "session-attacks.mjs"), "20261230", String(ATTACKS)], { encoding: "utf8", timeout: 600000 });
  let j = null; try { j = JSON.parse(r.stdout); } catch {}
  ok("session attacks seed 20261230, " + ATTACKS + " attacks", r.status === 0 && j && j.falseAccepted === 0 && j.finalProvenOnNotAccepted === 0 && j.earlyProvenLines === 0,
    j ? "cases " + j.casesIncludingControls + ", false ACCEPTED " + j.falseAccepted + ", final PROVEN on not accepted " + j.finalProvenOnNotAccepted + ", early PROVEN lines " + j.earlyProvenLines : "no JSON output, exit " + r.status);
}

// 4. Incremental checking on hol.mm.
{
  const { IncrementalChecker } = await import("../lib/incremental.mjs");
  const work = fs.mkdtempSync(path.join(os.tmpdir(), "uor-stream-incr-"));
  try {
    const base = fs.readFileSync(path.join(HERE, "examples", "hol.mm"));
    const ic = new IncrementalChecker({ stateDir: path.join(work, "state") });
    const show = (r) => "accepted " + r.accepted + ", theorems " + r.theorems + ", rechecked " + r.rechecked + ", reused " + r.reused;
    const b = ic.update(base, { workDir: work, full: true });
    ok("incremental baseline full check of hol.mm", b.accepted && b.rechecked === b.theorems, show(b));
    const u = ic.update(base, { workDir: work });
    ok("incremental unchanged hol.mm reuses every theorem", u.accepted && u.rechecked === 0 && u.reused === u.theorems, show(u));
    const c = ic.update(Buffer.concat([base, Buffer.from("\n$( a comment added $)\n")]), { workDir: work });
    ok("incremental comment added at end reuses every theorem", c.accepted && c.rechecked === 0, show(c));
    const text = base.toString("latin1");
    const m = /\n[ \t]*(\S+) \$p ([^$]*)\$=/.exec(text);
    if (!m) ok("incremental altered proof", false, "no theorem found in hol.mm");
    else {
      const at = m.index + m[0].length;
      const bad = text.slice(0, at) + " boguslabel " + text.slice(at);
      const p = ic.update(Buffer.from(bad, "latin1"), { workDir: work });
      ok("incremental altered proof of " + m[1] + " refused", !p.accepted, show(p));
      const back = ic.update(base, { workDir: work });
      ok("incremental back to original hol.mm accepted", back.accepted, show(back));
    }
  } finally {
    fs.rmSync(work, { recursive: true, force: true });
  }
}

console.log("STREAMING METAMATH: " + pass + " passed, " + fail + " failed");
process.exit(fail ? 1 : 0);
