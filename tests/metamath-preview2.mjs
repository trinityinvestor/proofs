#!/usr/bin/env node
// Additional Metamath rule regressions, proof record checks and native runner selection.
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath, pathToFileURL } from "node:url";
import { checkMmFile } from "../rules/metamath/js/mm-loader.mjs";
import { findMmRunner, MM_PROOF_DEPENDENCIES } from "../rules/metamath/adapter.mjs";
import { contentKappa } from "../core/lib/object.mjs";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const EXTRA = path.join(ROOT, "tests", "metamath-extra");
let passed = 0, failed = 0;
function ok(cond, name, detail = "") {
  if (cond) { passed++; console.log("PASS " + name); }
  else { failed++; console.log("FAIL " + name + " :: " + detail); }
}
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "uor-mm-preview2-"));
const env = { ...process.env, CI: "true", HOME: tmp, USERPROFILE: tmp };
delete env.UOR_MM_RUNNER;
function cli(root, file, node = false, extra = {}) {
  const args = [path.join(root, "bin", "proofs.mjs"), file, "--json", "--no-cache"];
  if (node) args.push("--node");
  const r = spawnSync(process.execPath, args, { cwd: root, env: { ...env, ...extra }, encoding: "utf8" });
  let json = null;
  try { json = JSON.parse(r.stdout); } catch {}
  return { exit: r.status, json, text: (r.stdout || "") + (r.stderr || "") };
}
function inspect(root, nativeRunner = null) {
  const url = p => JSON.stringify(pathToFileURL(path.join(root, p)).href);
  const code = "const a=await import(" + url("rules/metamath/adapter.mjs") + ");"
    + "const c=await import(" + url("core/lib/core.mjs") + ");"
    + "const reg=new c.RuleRegistry();"
    + "const p=" + (nativeRunner ? JSON.stringify(nativeRunner) : "a.findMmRunner(" + JSON.stringify(root) + ")") + ";"
    + "const r=a.registerMetamathRule(reg,{mmRunnerPath:p});"
    + "const pr=a.metamathProofRecordStatus();"
    + "console.log(JSON.stringify({found:a.findMmRunner(" + JSON.stringify(root) + "),checker:r.checkerKappa,rule:r.ruleContentKappa,proved:pr.proved,reason:pr.reason,native:!!p}));";
  const r = spawnSync(process.execPath, ["--input-type=module", "-e", code], { cwd: root, env, encoding: "utf8" });
  try { return JSON.parse(r.stdout); } catch { throw new Error(r.stdout + r.stderr); }
}
const PROVED = "rule proved, runner tested";
try {
  delete process.env.UOR_MM_RUNNER;
  const runner = findMmRunner(ROOT);

  const cases = JSON.parse(fs.readFileSync(path.join(EXTRA, "cases.json"), "utf8"));
  ok(cases.length === 78, "78 additional Metamath rule cases are listed", String(cases.length));
  for (const c of cases) {
    const file = path.join(EXTRA, c.file);
    const includes = c.id >= "c060" && c.id <= "c071";
    const direct = checkMmFile(file);
    const directAccepted = direct.status === "ok" && direct.theorems > 0;
    let good = directAccepted === c.expectedNodeDirect;
    if (c.book.startsWith("reject") && !c.knownNodeDifference) good = good && !directAccepted;
    const results = [];
    const node = cli(ROOT, file, true);
    const wantCli = includes ? "UNDECIDED" : (c.book.startsWith("reject") ? "UNDECIDED" : c.expectedCli);
    good = good && node.exit === 0 && node.json?.verdict === wantCli;
    results.push({ runner: "node", ...node });
    if (runner) {
      const n = spawnSync(runner, ["--check-db", file], { encoding: "utf8", env });
      const st = (n.stdout || "").split("\t")[0].trim();
      const accepted = n.status === 0 && st === "OK";
      good = good && accepted === c.expectedNativeDirect;
      if (c.book.startsWith("reject")) good = good && !accepted;
      const a = cli(ROOT, file, false);
      good = good && a.exit === 0 && a.json?.verdict === wantCli;
      results.push({ runner: "native", exit: n.status, output: n.stdout }, { runner: "native adapter", ...a });
    }
    ok(good, c.id + " " + c.name, JSON.stringify({ direct, results, expected: c }));
  }

  const demo = path.join(ROOT, "examples", "demo-id.mm");
  for (const useNode of runner ? [true, false] : [true]) {
    const r = cli(ROOT, demo, useNode);
    ok(r.exit === 0 && r.json?.verdict === "PROVEN" && r.json.label === PROVED,
      "valid Metamath proof record gives " + PROVED + (useNode ? " (Node.js)" : " (native)"), r.text);
  }

  // Existing regression files are checked by the Node.js loader in metamath-rules.mjs.
  // Check them with the native runner as well when it is present.
  const existingDir = path.join(ROOT, "tests", "metamath-rules");
  if (runner) {
    const bad = [];
    for (const f of fs.readdirSync(existingDir).filter(f => f.endsWith(".mm")).sort()) {
      const r = cli(ROOT, path.join(existingDir, f), false);
      const valid = f === "valid-base.mm" || f.includes("-valid-");
      if (r.exit !== 0 || r.json?.verdict !== (valid ? "PROVEN" : "UNDECIDED")) bad.push({ f, r: r.text });
    }
    ok(bad.length === 0, "native runner agrees on the 21 earlier Metamath regression files", JSON.stringify(bad));

    const blake = spawnSync(runner, ["--blake3", demo], { encoding: "utf8", env });
    ok(blake.status === 0 && blake.stdout.trim() === contentKappa(new Uint8Array(fs.readFileSync(demo))),
      "native BLAKE3 equals Node.js BLAKE3", blake.stdout + blake.stderr);
    const wrong = spawnSync(runner, ["--check-db", demo, "--expect-kappa", "blake3:" + "0".repeat(64)], { encoding: "utf8", env });
    ok(wrong.status !== 0 && !(wrong.stdout || "").startsWith("OK\t"), "native runner refuses a different expected file kappa", wrong.stdout + wrong.stderr);

    const empty = path.join(tmp, "empty-theorems.mm");
    fs.writeFileSync(empty, "$c term $.\n");
    for (const useNode of [true, false]) {
      const r = cli(ROOT, empty, useNode);
      ok(r.exit === 0 && r.json?.verdict === "UNDECIDED", "file with no theorems is UNDECIDED " + (useNode ? "(Node.js)" : "(native)"), r.text);
    }
  } else {
    console.log("NATIVE TESTS NOT RUN: native Metamath runner is not built. Node.js tests still run.");
    const empty = path.join(tmp, "empty-theorems.mm");
    fs.writeFileSync(empty, "$c term $.\n");
    const r = cli(ROOT, empty, true);
    ok(r.exit === 0 && r.json?.verdict === "UNDECIDED", "file with no theorems is UNDECIDED (Node.js)", r.text);
  }

  const copy = path.join(tmp, "copy");
  fs.cpSync(ROOT, copy, { recursive: true, filter: src => !/[\\/](\.lake|\.git|node_modules)([\\/]|$)/.test(src) });
  const copyDemo = path.join(copy, "examples", "demo-id.mm");
  const absent = inspect(copy);
  const jsCli = cli(copy, copyDemo);
  ok(absent.found === null && absent.native === false && jsCli.json?.verdict === "PROVEN",
    "without a built native runner the adapter uses Node.js", JSON.stringify({ absent, jsCli }));

  const recordRel = "rules/metamath/lean-host/metamath.proof-record.json";
  const originalRecord = fs.readFileSync(path.join(copy, recordRel));
  const mutations = [
    ["missing proof record", recordRel, null],
    ["sentence instead of a proof record", recordRel, () => Buffer.from(JSON.stringify({ sentence: "proved" }))],
    ["malformed proof record", recordRel, () => Buffer.from("{")],
    ["changed soundness source", "rules/metamath/lean-host/MmSoundness.lean", b => Buffer.concat([b, Buffer.from("\n")]), true],
    ...MM_PROOF_DEPENDENCIES.map(d => ["changed " + d, d, b => Buffer.concat([b, Buffer.from("\n")])]),
    ["record without dependencies", recordRel, b => { const x = JSON.parse(b); delete x.dependencies; return Buffer.from(JSON.stringify(x)); }],
    ["record naming another source", recordRel, b => { const x = JSON.parse(b); x.lean_source = "rules/metamath/lean-host/Main.lean"; return Buffer.from(JSON.stringify(x)); }],
    ["record omitting the main theorem", recordRel, b => { const x = JSON.parse(b); x.statements = x.statements.filter(s => s !== "checkDatabase_sound"); return Buffer.from(JSON.stringify(x)); }],
    ["record with a disallowed axiom", recordRel, b => { const x = JSON.parse(b); x.axioms.checkDatabase_sound = ["sorryAx"]; return Buffer.from(JSON.stringify(x)); }],
    ["record with a failed Lean exit", recordRel, b => { const x = JSON.parse(b); x.exit_code = 1; return Buffer.from(JSON.stringify(x)); }],
  ];
  for (const [name, rel, mutate] of mutations) {
    const p = path.join(copy, rel);
    const before = fs.readFileSync(p);
    try {
      if (mutate === null) fs.rmSync(p); else fs.writeFileSync(p, mutate(before, originalRecord));
      const r = cli(copy, copyDemo, true);
      let good = r.exit === 0 && r.json?.label === "tested" && r.json.verdict === "PROVEN";
      if (runner) {
        const n = cli(copy, copyDemo, false, { UOR_MM_RUNNER: runner });
        good = good && n.exit === 0 && n.json?.label === "tested" && n.json.verdict === "PROVEN";
      }
      ok(good, name + " leaves the Metamath label tested", r.text);
    } finally {
      fs.writeFileSync(p, before);
    }
  }
  const restored = cli(copy, copyDemo, true);
  ok(restored.json?.label === PROVED, "restoring the proof files restores the label", restored.text);

  if (runner) {
    const built = path.join(copy, "rules", "metamath", "lean-host", ".lake", "build", "bin",
      process.platform === "win32" ? "mm-runner.exe" : "mm-runner");
    fs.mkdirSync(path.dirname(built), { recursive: true });
    fs.copyFileSync(runner, built);
    fs.chmodSync(built, 0o755);
    const selected = inspect(copy);
    const binaryKappa = contentKappa(new Uint8Array(fs.readFileSync(built)));
    ok(selected.found === built && selected.native && selected.checker === binaryKappa,
      "built native runner is selected and its checker kappa is the kappa of the exact binary", JSON.stringify(selected));
    ok(findMmRunner(copy, { forceNode: true }) === null, "forcing Node.js does not select the native runner");

    const cacheEnv = { ...env, CI: "", UOR_PROOFS_CACHE_DIR: path.join(tmp, "cache") };
    const cached = () => {
      const r = spawnSync(process.execPath, [path.join(copy, "bin", "proofs.mjs"), copyDemo, "--json"], { cwd: copy, env: cacheEnv, encoding: "utf8" });
      try { return JSON.parse(r.stdout); } catch { return null; }
    };
    const first = cached();
    const second = cached();
    fs.appendFileSync(built, Buffer.from([0]));
    const changed = inspect(copy);
    const third = cached();
    const changedKappa = contentKappa(new Uint8Array(fs.readFileSync(built)));
    ok(changed.checker === changedKappa && changed.checker !== binaryKappa,
      "changing the native binary changes its checker kappa", JSON.stringify({ selected, changed }));
    ok(first?.verdict === "PROVEN" && second?.reused === true && third && third.reused === false,
      "saved native result is not reused after the binary changes", JSON.stringify({ first, second, third }));
  }
} catch (e) {
  failed++;
  console.log("FAIL unexpected error :: " + (e && e.stack || e));
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
console.log("METAMATH PREVIEW 2: " + passed + " passed, " + failed + " failed");
if (failed > 0 || passed === 0) process.exit(1);
