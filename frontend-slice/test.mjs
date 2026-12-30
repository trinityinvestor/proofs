#!/usr/bin/env node
// Tests the self hosted LexLean front end slice. Run "node frontend-slice/build.mjs" first.
// Checks the nine regression cases and the forged glossary check with the runners built from the
// verified Lean, then the prefix and module list regressions with reg_driver, and checks the
// shipped Lean of the verified text against its recorded kappas.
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
const driver = path.join(B, "reg_driver" + exe);
if (!fs.existsSync(emit) || !fs.existsSync(forge) || !fs.existsSync(driver)) {
  console.log("NOT RUN front end slice tests: the runners are not built; run node frontend-slice/build.mjs with Lean 4.32.2");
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
}

// Prefix and module list regressions (tests/prefix), with reg_driver.
const PREFIX = [
  ["dotted_project_import", "dotted_project_import", "--project", "exact"],
  ["dotted_reference", "dotted_reference", "--project", "exact"],
  ["external_library_import", "external_library_import/external_library_import", "--project", "exact"],
  ["local_name", "local_name", "--project", "exact"],
  ["undotted_own_import", "undotted_own_import", "--project", "exact"],
  ["module_list_good_line", "base", "good.txt", "exact"],
  ["undotted_unknown_with_list", "undotted_unknown_import", "--project", "import module cannot be resolved"],
  ["dotted_import_no_list", "dotted_project_import", "--none", "import module cannot be resolved"],
  ["lin_defs", "lin_defs", "--project", "exact"],
  ["lin_empty", "lin_empty", "--project", "exact"],
  ["lin_unsorted", "lin_unsorted", "--project", "unsupported semanticmodule construct"],
  ["lin_dup", "lin_dup", "--project", "unsupported semanticmodule construct"],
  ["title_addition", "title_addition", "--project", "exact"],
  ["title_unknown_addition", "title_unknown_addition", "--project", "LLL1004"],
  ["simp_defs", "simp_defs", "--project", "exact"],
  ["simp_empty", "simp_empty", "--project", "unsupported semanticmodule construct"],
  ["uni_escape_ok", "uni_escape_ok", "--project", "exact"],
  ["uni_escape_surrogate", "uni_escape_surrogate", "--project", "unsupported semanticmodule construct"],
  ["widen_uint32_ok", "widen_uint32_ok", "--project", "exact"],
  // The old expectation was a refusal. The case is now accepted, and its output equals the official LexLean output.
  ["widen_uint32_untyped", "widen_uint32_untyped", "--project", "exact-official"],
  ["prop_binops_ok", "prop_binops_ok", "--project", "exact"],
  ["prop_binops_bad", "prop_binops_bad", "--project", "unsupported semanticmodule construct"],
  ["cases_quoted_ctor_ok", "cases_quoted_ctor_ok", "--project", "exact"],
  ["cases_quoted_ctor_bad", "cases_quoted_ctor_bad", "--project", "unsupported semanticmodule construct"],
  ["inductive_tparams_ok", "inductive_tparams_ok", "--project", "exact"],
  ["inductive_tparams_bad", "inductive_tparams_bad", "--project", "unsupported semanticmodule construct"],
  ["induction_ok", "induction_ok", "--project", "exact"],
  ["induction_bad", "induction_bad", "--project", "unsupported semanticmodule construct"],
  ["induction_gen_ok", "induction_gen_ok", "--project", "exact"],
  ["apply_ok", "apply_ok", "--project", "exact"],
  ["apply_bad", "apply_bad", "--project", "unsupported semanticmodule construct"],
  ["ctor_cong_ok", "ctor_cong_ok", "--project", "exact"],
  ["ctor_empty_bad", "ctor_empty_bad", "--project", "unsupported semanticmodule construct"],
  ["thm_tparams_ok", "thm_tparams_ok", "--project", "exact"],
  ["thm_tparams_bad", "thm_tparams_bad", "--project", "unsupported semanticmodule construct"],
  ["simp_unsorted_bad", "simp_unsorted_bad", "--project", "unsupported semanticmodule construct"],
  ...["bad_letter", "bad_noname", "bad_twospaces", "bad_trailing", "bad_nospace", "bad_lower", "bad_blank", "bad_cr"].map((b) => ["module_list_" + b, "base", b + ".txt", "module list line is not O name or E name"]),
];
{
  const P = path.join(HERE, "tests", "prefix");
  let pp = 0, pf = 0;
  for (const [name, dir, mods, want] of PREFIX) {
    const d = path.join(P, dir);
    const modsArg = mods.startsWith("--") ? mods : path.join(P, mods);
    const out = path.join(tmp, "prefix_" + name + ".lean");
    fs.rmSync(out, { force: true });
    const r = spawnSync(driver, [path.join(d, "src", "Main.lex.tex"), "Main", "LanguageTwelve", out, modsArg], { encoding: "utf8" });
    const msg = ((r.stdout || "") + (r.stderr || "")).trim();
    let ok = false, detail = "";
    if (want === "exact" || want === "exact-official") {
      const exp = path.join(d, want === "exact" ? "expected_Main.lean" : "official_0.4.0_Main.lean");
      ok = r.status === 0 && fs.existsSync(out) && fs.readFileSync(out).equals(fs.readFileSync(exp));
      detail = ok ? "output equals " + (want === "exact" ? "the expected Lean" : "the official LexLean 0.4.0 output (the old expectation of a refusal is stale)") : "rc=" + r.status + " " + msg;
    } else {
      ok = r.status !== 0 && msg.includes(want);
      detail = ok ? "refused: " + msg : "expected refusal with " + want + ", got rc=" + r.status + " " + msg;
    }
    console.log((ok ? "PASS " : "FAIL ") + "[" + name + "] " + detail);
    if (ok) pp++; else pf++;
  }
  console.log("PREFIX REGRESSIONS: PASS=" + pp + " FAIL=" + pf);
  if (pf) fail += pf;
  pass += pp;
}

// The shipped Lean of the verified text, checked against the kappas recorded for it.
{
  const V = path.join(HERE, "generated-lean", "verified-0.4.0");
  const want = {
    "LexLeanStd/Text.lean": "blake3:e252912a0c23e000618dcce9e5d5881260cf8d4145e6d64ecf29d2e9fc7e4d97",
    "LexLeanStd/Buffer.lean": "blake3:e25d5389836483f58331d85f82794f92fc2c57597baad51f117ae598a8ea5270",
    "LexLeanStd/Numeral.lean": "blake3:6f736442f3eb7449b251a6bb39f45dd7aa0110d2d36e400b187a9c1a89e91b3d",
    "LexLeanSlice/PrimitiveScan.lean": "blake3:c3ee26742ff9a62f350b479d6ec8fcbbbd075822f6845c2c045c18dacda869cf",
    "LexLeanSlice/StructuralGrammar.lean": "blake3:233fbdf8ea7e8dad9c690284a70333261e6791929e299b90e1b8a15d13bd85a3",
    "LexLeanSlice/SurfaceLower.lean": "blake3:638cf9a74813cbce8cc850e512c9a9dcb216b09c8c8ec7ce15f4ae8da7dff51a",
  };
  const files = Object.keys(want);
  const h = spawnSync(process.execPath, [path.join(HERE, "tools", "cli", "kappa_batch.mjs")], { input: JSON.stringify(files.map((f) => ({ id: f, file: path.join(V, f) }))), encoding: "utf8" });
  const got = h.status === 0 ? JSON.parse(h.stdout) : {};
  const bad = files.filter((f) => got[f] !== want[f]);
  const ok = bad.length === 0;
  console.log((ok ? "PASS " : "FAIL ") + "[verified Lean] " + (files.length - bad.length) + " of " + files.length + " files match their recorded kappa" + (ok ? "" : ": " + bad.join(", ")));
  if (ok) pass++; else fail++;
}
fs.rmSync(tmp, { recursive: true, force: true });

// The build record written by build.mjs, recomputed.
{
  const recPath = path.join(B, "build-record.json");
  let ok = false, detail = "build-record.json is missing";
  if (fs.existsSync(recPath)) {
    const rec = JSON.parse(fs.readFileSync(recPath, "utf8"));
    const entries = [];
    for (const [f, want] of Object.entries(rec.inputs || {})) entries.push([f, path.join(HERE, f), want]);
    for (const [f, want] of Object.entries(rec.runtime_used || {})) entries.push([f, path.join(HERE, f), want]);
    for (const [n, want] of Object.entries(rec.binaries || {})) entries.push([n, path.join(B, n + exe), want]);
    const h = spawnSync(process.execPath, [path.join(HERE, "tools", "cli", "kappa_batch.mjs")], { input: JSON.stringify(entries.map(([id, f]) => ({ id, file: f }))), encoding: "utf8" });
    const got = h.status === 0 ? JSON.parse(h.stdout) : {};
    const bad = entries.filter(([id, , want]) => got[id] !== want).map(([id]) => id);
    const count = Object.keys(rec.inputs || {}).length;
    ok = bad.length === 0 && count === 12 && Object.keys(rec.binaries || {}).length === 4 && Object.keys(rec.runtime_used || {}).length === 2;
    detail = ok ? entries.length + " kappas match (inputs, runtime and four binaries)" : "mismatch: " + (bad.join(", ") || "unexpected record shape");
  }
  console.log((ok ? "PASS " : "FAIL ") + "[build record] " + detail);
  if (ok) pass++; else fail++;
}
console.log("FRONT END SLICE: PASS=" + pass + " FAIL=" + fail);
process.exit(fail === 0 ? 0 : 1);
