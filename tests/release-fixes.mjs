#!/usr/bin/env node
// Regression tests for the release fixes:
// 1 checker kappa is the kappa of the exact code that runs
// 2 "rule proved" needs a proof record of a Lean run
// 3 saved results: only this machine's own, rehashed before reuse
// 4 .mm files with Node.js only
// 5 README examples match real runs
// 6 no internal files or private paths
// plus canonical evidence bytes.
// Each check prints PASS or FAIL. Exit 1 on any failure or if the number of checks differs from the expected count.

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath, pathToFileURL } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, "..");
const CLI = path.join(ROOT, "bin", "proofs.mjs");
const EXPECTED_CHECKS = 29;

let passed = 0, failed = 0;
function ok(cond, name, detail = "") {
  if (cond) { passed++; console.log("PASS " + name); }
  else { failed++; console.log("FAIL " + name + (detail ? " :: " + detail : "")); }
}

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "uor-release-fixes-"));
function freshHome(name) {
  const h = path.join(tmp, name);
  fs.mkdirSync(h, { recursive: true });
  return h;
}
function cli(args, home, extraEnv = {}, cwd = ROOT) {
  const env = { ...process.env, HOME: home, USERPROFILE: home, CI: "", XDG_CACHE_HOME: "", UOR_PROOFS_CACHE_DIR: "", LOCALAPPDATA: "", ...extraEnv };
  for (const k of Object.keys(env)) if (env[k] === "") delete env[k];
  const r = spawnSync(process.execPath, [path.join(cwd, "bin", "proofs.mjs"), ...args, "--json"], { cwd, env, encoding: "utf8" });
  let json = null;
  try { json = JSON.parse(r.stdout); } catch {}
  return { status: r.status, json, stdout: r.stdout, stderr: r.stderr };
}
function cacheDir(home) {
  if (process.platform === "win32") return path.join(home, "AppData", "Local", "uor-proofs");
  return path.join(home, ".cache", "uor-proofs");
}
function copyRelease(name) {
  const dst = path.join(tmp, name);
  fs.cpSync(ROOT, dst, { recursive: true, filter: (src) => !/[\\/](\.lake|\.git|node_modules)([\\/]|$)/.test(src) });
  return dst;
}
function checkerKappaOf(root) {
  const code = "const core = await import(" + JSON.stringify(pathToFileURL(path.join(root, "core", "lib", "core.mjs")).href) + ");"
    + "const rule = await import(" + JSON.stringify(pathToFileURL(path.join(root, "core", "examples", "cnf-cert-rule.mjs")).href) + ");"
    + "const reg = new core.RuleRegistry(); console.log(rule.registerCnfCert(reg).checkerKappa);";
  const r = spawnSync(process.execPath, ["--input-type=module", "-e", code], { encoding: "utf8" });
  if (r.status !== 0) throw new Error("checker kappa failed: " + r.stderr);
  return r.stdout.trim();
}

try {
  // ---------- 1. checker identity ----------
  const h1 = freshHome("h1");
  const a1 = cli(["examples/unsat-3var.uor.json"], h1);
  const a2 = cli(["examples/unsat-3var.uor.json"], h1);
  ok(a1.json && a1.json.verdict === "PROVEN" && a1.json.reused === false, "1a first run fresh PROVEN", a1.stdout + a1.stderr);
  ok(a2.json && a2.json.reused === true, "1b second run reuses this machine's saved result", a2.stdout);

  const copyA = copyRelease("copyA");
  const kBefore = checkerKappaOf(copyA);
  const target = path.join(copyA, "core", "examples", "cnf-cert-rule.mjs");
  fs.appendFileSync(target, "\n// one byte changed\n");
  const kAfter = checkerKappaOf(copyA);
  ok(kBefore !== kAfter, "1c one byte changed in the checker module changes its kappa", kBefore + " vs " + kAfter);

  const copyB = copyRelease("copyB");
  const kB0 = checkerKappaOf(copyB);
  const dep = path.join(copyB, "core", "lib", "blake3.mjs");
  fs.appendFileSync(dep, "\n// one byte changed in an imported module\n");
  const kB1 = checkerKappaOf(copyB);
  ok(kB0 !== kB1, "1d one byte changed in an imported module changes the checker kappa");

  // Saved result made by the original code is not reused after the checker changes.
  const h2 = freshHome("h2");
  const copyC = copyRelease("copyC");
  const c1 = cli(["examples/unsat-3var.uor.json"], h2, {}, copyC);
  fs.appendFileSync(path.join(copyC, "core", "examples", "cnf-cert-rule.mjs"), "\n// changed\n");
  const c2 = cli(["examples/unsat-3var.uor.json"], h2, {}, copyC);
  ok(c1.json && c1.json.reused === false && c2.json && c2.json.verdict === "PROVEN" && c2.json.reused === false,
    "1e after changing the checker, the saved result is not reused", JSON.stringify(c2.json));

  const src = fs.readFileSync(path.join(ROOT, "core", "examples", "cnf-cert-rule.mjs"), "utf8");
  ok(!/checkerBytes:\s*new TextEncoder\(\)\.encode\(\s*"/.test(src), "1f checker bytes are not a sentence in cnf-cert-rule.mjs");
  for (const ad of ["rules/metamath/adapter.mjs", "rules/propositional-prism/adapter.mjs"]) {
    const s = fs.readFileSync(path.join(ROOT, ad), "utf8");
    ok(!/not-built"|awaiting-option-a-build"/.test(s) && /checker-id\.mjs/.test(s), "1g " + ad + " names its checker by code bytes");
  }

  // ---------- 2. proof record ----------
  ok(a1.json && a1.json.label === "rule proved, runner tested", "2a with a valid proof record the label is rule proved, runner tested", a1.json && a1.json.label);
  const copyD = copyRelease("copyD");
  fs.rmSync(path.join(copyD, "core", "lean-proofs", "cnf-cert.proof-record.json"));
  const d1 = cli(["examples/unsat-3var.uor.json"], freshHome("hD"), {}, copyD);
  ok(d1.json && d1.json.verdict === "PROVEN" && d1.json.label === "tested", "2b without a proof record the label is tested", JSON.stringify(d1.json));

  const copyE = copyRelease("copyE");
  fs.writeFileSync(path.join(copyE, "core", "lean-proofs", "cnf-cert.proof-record.json"),
    JSON.stringify({ sentence: "theorem checkResProof_sound (proved in lean-proofs/UniversalObject.lean)" }) + "\n");
  const e1 = cli(["examples/unsat-3var.uor.json"], freshHome("hE"), {}, copyE);
  ok(e1.json && e1.json.label === "tested", "2c a sentence in place of a proof record leaves the label tested", JSON.stringify(e1.json));

  const copyF = copyRelease("copyF");
  fs.appendFileSync(path.join(copyF, "core", "lean-proofs", "UniversalObject.lean"), "\n-- changed\n");
  const f1 = cli(["examples/unsat-3var.uor.json"], freshHome("hF"), {}, copyF);
  ok(f1.json && f1.json.label === "tested", "2d a changed Lean source leaves the label tested", JSON.stringify(f1.json));

  const copyG = copyRelease("copyG");
  const rp = path.join(copyG, "core", "lean-proofs", "cnf-cert.proof-record.json");
  const rec = JSON.parse(fs.readFileSync(rp, "utf8"));
  rec.axioms.checkResProof_sound = ["sorryAx"];
  fs.writeFileSync(rp, JSON.stringify(rec, null, 2) + "\n");
  const g1 = cli(["examples/unsat-3var.uor.json"], freshHome("hG"), {}, copyG);
  ok(g1.json && g1.json.label === "tested", "2e a record listing sorryAx leaves the label tested", JSON.stringify(g1.json));

  const copyH = copyRelease("copyH");
  const rp2 = path.join(copyH, "core", "lean-proofs", "cnf-cert.proof-record.json");
  const rec2 = JSON.parse(fs.readFileSync(rp2, "utf8"));
  rec2.exit_code = 1;
  fs.writeFileSync(rp2, JSON.stringify(rec2, null, 2) + "\n");
  const h1r = cli(["examples/unsat-3var.uor.json"], freshHome("hH"), {}, copyH);
  ok(h1r.json && h1r.json.label === "tested", "2f a record with a nonzero Lean exit code leaves the label tested", JSON.stringify(h1r.json));

  // ---------- 3. saved results ----------
  // Planted result: a saved file that claims PROVEN for a false proof, written by someone else.
  const h3 = freshHome("h3");
  const bad = cli(["1;-1,2;-2", "--proof", "RES|0,1,2;3,2,2"], h3);
  ok(bad.json && bad.json.verdict !== "PROVEN", "3a a bad proof is not PROVEN", JSON.stringify(bad.json));
  const rf = path.join(cacheDir(h3), "reuse-v1.json");
  const saved = JSON.parse(fs.readFileSync(rf, "utf8"));
  const keys = Object.keys(saved.entries);
  for (const k of keys) { saved.entries[k].verdict = "ACCEPTED"; saved.entries[k].label = "rule proved, runner tested"; }
  fs.writeFileSync(rf, JSON.stringify(saved));
  const planted = cli(["1;-1,2;-2", "--proof", "RES|0,1,2;3,2,2"], h3);
  ok(planted.json && planted.json.verdict !== "PROVEN" && planted.json.reused === false, "3b planted PROVEN in the saved file is not reused", JSON.stringify(planted.json));

  // Copied store from another machine: entries and secret from a different home.
  const hA = freshHome("machineA"), hB = freshHome("machineB");
  cli(["examples/unsat-3var.uor.json"], hA);
  cli(["examples/unsat-3var.uor.json"], hB);
  fs.copyFileSync(path.join(cacheDir(hA), "reuse-v1.json"), path.join(cacheDir(hB), "reuse-v1.json"));
  const foreign = cli(["examples/unsat-3var.uor.json"], hB);
  ok(foreign.json && foreign.json.verdict === "PROVEN" && foreign.json.reused === false, "3c saved results copied from another machine are not reused", JSON.stringify(foreign.json));
  fs.copyFileSync(path.join(cacheDir(hA), "device-secret.bin"), path.join(cacheDir(hB), "device-secret.bin"));
  // Copying the secret too makes B the same device by definition; not a check, recorded only.

  // Deleted secret: a new secret is made, old entries no longer verify.
  const h4 = freshHome("h4");
  cli(["examples/unsat-3var.uor.json"], h4);
  fs.rmSync(path.join(cacheDir(h4), "device-secret.bin"));
  const del = cli(["examples/unsat-3var.uor.json"], h4);
  ok(del.json && del.json.verdict === "PROVEN" && del.json.reused === false, "3d deleted secret: old saved results are not reused", JSON.stringify(del.json));

  // Replaced secret.
  const h5 = freshHome("h5");
  cli(["examples/unsat-3var.uor.json"], h5);
  fs.writeFileSync(path.join(cacheDir(h5), "device-secret.bin"), Buffer.alloc(32, 7), { mode: 0o600 });
  const rep = cli(["examples/unsat-3var.uor.json"], h5);
  ok(rep.json && rep.json.verdict === "PROVEN" && rep.json.reused === false, "3e replaced secret: old saved results are not reused", JSON.stringify(rep.json));

  // Wrong permissions.
  if (process.platform !== "win32") {
    const h6 = freshHome("h6");
    cli(["examples/unsat-3var.uor.json"], h6);
    fs.chmodSync(path.join(cacheDir(h6), "device-secret.bin"), 0o644);
    const perm = cli(["examples/unsat-3var.uor.json"], h6);
    const perm2 = cli(["examples/unsat-3var.uor.json"], h6);
    ok(perm.json && perm.json.reused === false && perm2.json && perm2.json.reused === false, "3f secret readable by others: saved results switched off", JSON.stringify(perm2.json));
  } else {
    ok(true, "3f secret permissions: not applicable on Windows (POSIX modes)");
  }

  // Edited claim file after saving: different claim, fresh check.
  const h7 = freshHome("h7");
  const claimCopy = path.join(tmp, "claim.uor.json");
  fs.copyFileSync(path.join(ROOT, "examples", "unsat-3var.uor.json"), claimCopy);
  cli([claimCopy], h7);
  const edited = JSON.parse(fs.readFileSync(claimCopy, "utf8"));
  edited.clauses = [[1], [-1, 2], [-2, 3]];
  edited.resolution_steps = [[0, 1, 1], [3, 2, 2]];
  fs.writeFileSync(claimCopy, JSON.stringify(edited));
  const ed = cli([claimCopy], h7);
  ok(ed.json && ed.json.reused === false && ed.json.verdict !== "PROVEN", "3g claim edited after saving is checked fresh and not PROVEN", JSON.stringify(ed.json));

  // In core: altered stored bytes before reuse.
  const core = await import(pathToFileURL(path.join(ROOT, "core", "lib", "core.mjs")).href);
  const obj = await import(pathToFileURL(path.join(ROOT, "core", "lib", "object.mjs")).href);
  const rule = await import(pathToFileURL(path.join(ROOT, "core", "examples", "cnf-cert-rule.mjs")).href);
  {
    const store = new core.ObjectStore();
    const reg = new core.RuleRegistry();
    rule.registerCnfCert(reg);
    const rs = new core.ReuseStore();
    const ck = store.putContent(rule.encodeCnf([[1], [-1]]));
    const rec = obj.makeObject(rule.RULE_NAME, [ck], "UNSAT");
    const ev = rule.makeResEvidence(ck, [[0, 1, 1]]);
    const r1 = core.check({ registry: reg, store, reuseStore: rs, record: rec, evidence: ev });
    const r2 = core.check({ registry: reg, store, reuseStore: rs, record: rec, evidence: ev });
    const bytes = store.contentByKappa.get(ck);
    bytes[0] = bytes[0] ^ 1;
    const r3 = core.check({ registry: reg, store, reuseStore: rs, record: rec, evidence: ev });
    ok(r1.verdict === "ACCEPTED" && r2.reused === true && r3.reused === false && r3.verdict !== "ACCEPTED",
      "3h claim bytes altered in the store after saving: saved PROVEN not returned", JSON.stringify({ r1: r1.verdict, r2: r2.reused, r3: r3.verdict, r3reused: r3.reused }));
  }
  {
    // Caller supplied store preloaded with PROVEN for a false proof.
    const store = new core.ObjectStore();
    const reg = new core.RuleRegistry();
    rule.registerCnfCert(reg);
    const rs = new core.ReuseStore();
    const sat = rule.buildSatChain(3);
    const ck = store.putContent(rule.encodeCnf(sat.clauses));
    const rec = obj.makeObject(rule.RULE_NAME, [ck], "UNSAT");
    const ev = rule.makeResEvidence(ck, [[0, 1, 1]]);
    const fresh = core.check({ registry: reg, store, reuseStore: null, record: rec, evidence: ev });
    const key = core.ReuseStore.computeKey(fresh.recordKappa, fresh.ruleContentKappa, fresh.checkerKappa, fresh.registryKappa);
    const evK = fresh.evidenceKappa;
    rs.map.set(key, { reuseKey: key, verdict: "ACCEPTED", label: "rule proved, runner tested", evidenceKappa: evK, mac: rs._mac(key, "ACCEPTED", "rule proved, runner tested", evK) });
    const r = core.check({ registry: reg, store, reuseStore: rs, record: rec, evidence: ev });
    ok(r.verdict !== "ACCEPTED" && r.reused === false, "3i caller planted PROVEN with a MAC from its own secret is a hint only", JSON.stringify({ v: r.verdict, reused: r.reused }));
  }

  // ---------- canonical evidence ----------
  {
    const h8 = freshHome("h8");
    const variants = ["RES|0,1,1;3,2,2 ", "RES| 0,1,1;3,2,2", "RES|+0,1,1;3,2,2", "RES|0x0,1,1;3,2,2", "RES|00,1,1;3,2,2"];
    let allRefused = true;
    const seen = [];
    for (const v of variants) {
      const pf = path.join(tmp, "p.txt");
      fs.writeFileSync(pf, v);
      const r = cli(["1;-1,2;-2", "--proof", pf, "--no-cache"], h8);
      seen.push(v + "=>" + (r.json && r.json.verdict));
      if (!r.json || r.json.verdict === "PROVEN") allRefused = false;
    }
    ok(allRefused, "3j non canonical proof text (spaces, plus, hex, leading zero) is refused", seen.join(" "));
    const good = cli(["1;-1,2;-2", "--proof", "RES|0,1,1;3,2,2", "--no-cache"], h8);
    ok(good.json && good.json.verdict === "PROVEN", "3k canonical proof text still PROVEN", JSON.stringify(good.json));
  }

  // ---------- 4. Metamath with Node.js only ----------
  {
    const h9 = freshHome("h9");
    const mm = cli(["examples/demo-id.mm", "--no-cache", "--node"], h9, { PATH: path.dirname(process.execPath), UOR_MM_RUNNER: "" });
    ok(mm.json && mm.json.verdict === "PROVEN" && mm.json.label === "rule proved, runner tested", "4a demo-id.mm PROVEN with Node.js only, label rule proved, runner tested", JSON.stringify(mm.json) + mm.stderr);
  }

  // ---------- 5. README ----------
  {
    const r = spawnSync(process.execPath, [path.join(ROOT, "scripts", "readme-examples.mjs"), "--check"], { cwd: ROOT, encoding: "utf8" });
    ok(r.status === 0, "5a README example outputs match a real run", (r.stdout || "") + (r.stderr || ""));
  }

  // ---------- 6. internal files ----------
  {
    const r = spawnSync(process.execPath, [path.join(ROOT, "scripts", "safety-check.mjs")], { cwd: ROOT, encoding: "utf8" });
    ok(r.status === 0, "6a safety check passes on the release", (r.stdout || "") + (r.stderr || ""));
    const copyI = copyRelease("copyI");
    fs.writeFileSync(path.join(copyI, "READ-FIRST-planted.md"), "internal note\n");
    fs.writeFileSync(path.join(copyI, "notes.txt"), "see " + "/work" + "space/somewhere and " + "/tm" + "p/x\n");
    const r2 = spawnSync(process.execPath, [path.join(copyI, "scripts", "safety-check.mjs")], { cwd: copyI, encoding: "utf8" });
    ok(r2.status !== 0 && /READ-FIRST-planted/.test(r2.stderr) && /notes\.txt/.test(r2.stderr), "6b safety check fails on a planted internal file and private paths", "exit " + r2.status + " " + r2.stderr);
  }
} catch (e) {
  failed++;
  console.log("FAIL unexpected error :: " + (e && e.stack || e));
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}

const ran = passed + failed;
console.log("RELEASE FIXES: " + passed + " passed, " + failed + " failed, " + ran + " checks ran (expected " + EXPECTED_CHECKS + ")");
if (failed > 0 || ran !== EXPECTED_CHECKS) process.exit(1);
