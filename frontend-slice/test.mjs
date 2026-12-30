#!/usr/bin/env node
// Tests the LexLean front end slice. Run "node frontend-slice/build.mjs" first.
// Checks the nine regression cases and the forged glossary check with the generation 2 runners.
// If the runners are not built, prints NOT RUN with the reason and exits 0.
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const exe = process.platform === "win32" ? ".exe" : "";
const B = path.join(HERE, ".lake", "build");
const emit = path.join(B, "emit_one" + exe);
const forge = path.join(B, "forge" + exe);
if (!fs.existsSync(emit) || !fs.existsSync(forge)) {
  console.log("NOT RUN front end slice tests: the runners are not built; run node frontend-slice/build.mjs with the LexLean compiler and Lean 4.32.2");
  process.exit(0);
}
const REG = path.join(HERE, "tools", "regressions");
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "frontend-slice-"));
let pass = 0, fail = 0;
try {
  const runCase = (file) => {
    const out = path.join(tmp, "out.lean");
    fs.rmSync(out, { force: true });
    const r = spawnSync(emit, ["src/Main.lex.tex", path.join(REG, file), "Main", "LexLeanExample", out], { encoding: "utf8" });
    return { code: r.status, msg: (r.stdout || "") + (r.stderr || ""), wrote: fs.existsSync(out) };
  };
  const report = (ok, line) => { console.log((ok ? "PASS " : "FAIL ") + line); if (ok) pass++; else fail++; };
  const v = runCase("valid_control.lex.tex");
  report(v.code === 0 && v.wrote, "[valid_control] accepted");
  const cases = [
    ["bad_pkg_syntax.lex.tex", "LLR3001"], ["bad_pkg_version.lex.tex", "LLR3001"], ["unknown_pkg.lex.tex", "LLR3001"],
    ["dup_pkg.lex.tex", "LLP2003"], ["unknown_word_naturxl.lex.tex", "LLL1004"], ["unknown_word_natural.lex.tex", "LLL1004"],
    ["unknown_word_naturax.lex.tex", "LLL1004"], ["lone_cr.lex.tex", "LLL1001"],
  ];
  for (const [file, code] of cases) {
    const r = runCase(file);
    report(r.code !== 0 && r.msg.includes(code), "[" + file.replace(".lex.tex", "") + "] refused with " + code + ": " + r.msg.trim());
  }
  console.log("REGRESSIONS: PASS=" + pass + " FAIL=" + fail);

  const f = spawnSync(forge, [REG], { cwd: HERE, encoding: "utf8" });
  const lines = ((f.stdout || "") + (f.stderr || "")).trim().split(/\r?\n/);
  for (const l of lines) console.log("FORGE " + l);
  const expect = [
    ["forged blob, declared list empty", "REFUSED LLR3001"],
    ["forged blob, declared list names unknown.pkg@1.0.0", "REFUSED LLL1004"],
    ["no blob, declared list empty", "REFUSED LLR3001"],
    ["valid control, empty blob and declared", "ACCEPTED"],
  ];
  let fok = f.status === 0 && lines.length === expect.length;
  expect.forEach(([label, want], i) => { if (!(lines[i] || "").startsWith(label + ": " + want)) fok = false; });
  report(fok, "[forged glossary] four checks as recorded");
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
console.log("FRONT END SLICE: PASS=" + pass + " FAIL=" + fail);
process.exit(fail === 0 ? 0 : 1);
