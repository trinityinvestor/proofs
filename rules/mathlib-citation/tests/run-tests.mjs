#!/usr/bin/env node
// Tests for the Mathlib citation plug in.
//   node tests/run-tests.mjs [--lean <path>] [--lexlean <path>]
// Tests without Lean always run. Tests that need Lean or LexLean print NOT RUN with the reason when the tool is absent.
// Uses only a fixed set of altered pieces. Temporary files go to a folder inside the system temp dir and are removed at the end.
import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { kappa } from "../lib/kappa.mjs";
import { loadClosure, reassemble, findLean } from "../cite.mjs";

const HERE = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const argv = process.argv.slice(2);
const flag = (n) => { const i = argv.indexOf(n); return i >= 0 ? argv[i + 1] : null; };
const results = [];
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "uor-mathlib-plugin-test-"));

function record(name, status, detail, secs) { results.push({ name, status, detail, secs }); console.log(`${status.padEnd(7)} ${name}: ${detail} (${secs}s)`); }
function test(name, fn) {
  const t0 = performance.now();
  try { const d = fn(); record(name, "PASS", d ?? "ok", ((performance.now() - t0) / 1000).toFixed(3)); }
  catch (e) { record(name, "FAIL", String(e.message || e).split("\n").slice(0, 3).join(" | "), ((performance.now() - t0) / 1000).toFixed(3)); }
}
function expectRefusal(fn, pattern) {
  try { fn(); } catch (e) { const m = String(e.message || e); if (pattern.test(m)) return m.split("\n")[0]; throw new Error("refused with unexpected message: " + m.split("\n")[0]); }
  throw new Error("UNEXPECTED ACCEPT");
}
function copyObjects(name) { const d = path.join(tmp, name); fs.cpSync(path.join(HERE, "objects"), d, { recursive: true }); return d; }
const catalog = JSON.parse(fs.readFileSync(path.join(HERE, "citations.json"), "utf8"));
const manifest = JSON.parse(fs.readFileSync(path.join(HERE, "manifest.json"), "utf8"));

// 1. Hash check: every shipped object matches its file name and the manifest.
test("hash check of all shipped objects", () => {
  const files = fs.readdirSync(path.join(HERE, "objects")).sort();
  let bytes = 0;
  for (const f of files) { const b = fs.readFileSync(path.join(HERE, "objects", f)); bytes += b.length; const k = kappa(b); if (k !== "blake3:" + f) throw new Error(`${f} hashes to ${k}`); }
  if (files.length !== manifest.objectCount) throw new Error(`${files.length} objects, manifest says ${manifest.objectCount}`);
  for (const o of manifest.objects) { const b = fs.readFileSync(path.join(HERE, "objects", o.kappa.slice(7))); if (b.length !== o.bytes || kappa(b) !== o.kappa) throw new Error("manifest entry differs " + o.kappa); }
  if (kappa(Buffer.from("abc")) !== "blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85") throw new Error("BLAKE3 test vector abc failed");
  return `${files.length} objects, ${bytes} bytes, all match; BLAKE3 vector for abc matches`;
});

// 2. Closure check: each theorem's closure is complete and matches the manifest.
test("closure check for the three theorems", () => {
  const { objs, stats } = loadClosure(path.join(HERE, "objects"), catalog);
  const parts = [];
  for (const c of catalog) {
    const one = loadClosure(path.join(HERE, "objects"), [c]);
    const got = [...one.objs.keys()].sort();
    if (JSON.stringify(got) !== JSON.stringify(manifest.closures[c.name])) throw new Error("closure differs from manifest for " + c.name);
    if (got.length !== c.closureObjects) throw new Error(`${c.name} closure ${got.length}, catalog says ${c.closureObjects}`);
    parts.push(`${c.name} ${got.length}`);
  }
  return `${parts.join(", ")}; ${objs.size} unique objects; ${stats.recomputed} kappas recomputed`;
});

// 3. Wrong kappa: a theorem requested under a kappa that no object has.
test("control: wrong proof kappa refused", () => {
  const bad = structuredClone(catalog[0]);
  bad.proofKappa = bad.proofKappa.slice(0, -1) + (bad.proofKappa.endsWith("0") ? "1" : "0");
  return expectRefusal(() => loadClosure(path.join(HERE, "objects"), [bad]), /MISSING piece/);
});

// 4. Altered object bytes: one fixed byte flip in one dependency object.
test("control: altered object bytes refused", () => {
  const d = copyObjects("altered-bytes");
  const roots = new Set(catalog.map(c => c.proofKappa.slice(7)));
  const victim = fs.readdirSync(d).sort().find(f => !roots.has(f));
  const b = fs.readFileSync(path.join(d, victim));
  const i = Math.floor(b.length / 2);
  b[i] = b[i] ^ 0x01;
  fs.writeFileSync(path.join(d, victim), b);
  return expectRefusal(() => loadClosure(d, catalog), /KAPPA MISMATCH/) + ` (object ${victim})`;
});

// 5. Altered statement: the root theorem object is swapped for a different object whose bytes are intact,
//    so its kappa matches its new name only if renamed; here the statement kappa recorded for the theorem is changed.
test("control: altered statement kappa refused", () => {
  const bad = structuredClone(catalog[0]);
  bad.stmtKappa = catalog[1].stmtKappa;
  return expectRefusal(() => loadClosure(path.join(HERE, "objects"), [bad]), /STATEMENT MISMATCH/);
});

// 6. Missing piece: one dependency object removed.
test("control: missing piece refused", () => {
  const d = copyObjects("missing");
  const roots = new Set(catalog.map(c => c.proofKappa.slice(7)));
  const victim = fs.readdirSync(d).sort().find(f => !roots.has(f));
  fs.rmSync(path.join(d, victim));
  return expectRefusal(() => loadClosure(d, catalog), /MISSING piece/) + ` (removed ${victim})`;
});

// Lean and LexLean tests
const tools = findLean(flag("--lean"));
function which(name) { for (const d of (process.env.PATH || "").split(path.delimiter)) { if (!d) continue; const p = path.join(d, name); try { fs.accessSync(p, fs.constants.X_OK); return p; } catch {} } return null; }
const lexlean = flag("--lexlean") || process.env.LEXLEAN || which("lexlean");
// A different program may also be called lexlean. The LexLean compiler lists a "lock" command in its help.
function isLexLeanCompiler(bin) {
  const h = spawnSync(bin, ["--help"], { encoding: "utf8", timeout: 20000 });
  return h.status === 0 && /^\s+lock\b/m.test((h.stdout || "") + (h.stderr || ""));
}
const lexleanIsCompiler = lexlean ? isLexLeanCompiler(lexlean) : false;
const leanOk = tools && tools.leanchecker;
const leanPath = leanOk ? path.dirname(fs.realpathSync(tools.lean)) : null;
const env = { ...process.env };
// LexLean finds the pinned Lean toolchain under ELAN_HOME/toolchains or HOME/.elan/toolchains.
// With an empty HOME, point ELAN_HOME at the elan folder that holds the chosen lean, unless already set.
if (leanOk && !env.ELAN_HOME) {
  const real = fs.realpathSync(tools.lean);
  const m = real.match(/^(.*)\/toolchains\/[^/]+\/bin\/lean$/);
  if (m) env.ELAN_HOME = m[1];
}
if (leanPath) env.PATH = leanPath + path.delimiter + (env.PATH || "");

function sh(cmd, args, opts = {}) {
  const t0 = performance.now();
  const r = spawnSync(cmd, args, { encoding: "utf8", env, maxBuffer: 64 * 1024 * 1024, ...opts });
  return { code: r.status, out: ((r.stdout || "") + (r.stderr || "")).trim(), secs: ((performance.now() - t0) / 1000).toFixed(3) };
}

let project = null;
if (!leanOk) {
  record("cite --all with Lean", "NOT RUN", "Lean or leanchecker not found on PATH and no --lean given", "0");
} else {
  project = path.join(tmp, "example");
  fs.cpSync(path.join(HERE, "example"), project, { recursive: true });
  const r = sh(process.execPath, [path.join(HERE, "cite.mjs"), "--all", "--project", project, "--lean", tools.lean]);
  const ok = r.code === 0 && /Verdict:   CHECKED/.test(r.out);
  record("cite --all with Lean", ok ? "PASS" : "FAIL", `exit ${r.code}; ${r.out.split("\n").filter(l => /^(Objects|Verdict|Timings):/.test(l)).join(" | ")}`, r.secs);
}

if (!leanOk) record("control: core mismatch refused by Lean", "NOT RUN", "Lean not found on PATH and no --lean given", "0");
else {
  const t0 = performance.now();
  try {
    const { objs } = loadClosure(path.join(HERE, "objects"), catalog);
    const nd = reassemble(catalog, objs).split("\n");
    let mutated = false;
    const bad = nd.map(l => { if (!mutated && l.startsWith('{"axiom":')) { const o = JSON.parse(l); o.axiom.type = o.axiom.type === 0 ? 1 : 0; mutated = true; return JSON.stringify(o); } return l; }).join("\n");
    if (!mutated) throw new Error("no axiom line found to alter");
    const ndp = path.join(tmp, "core-mismatch.ndjson");
    fs.writeFileSync(ndp, bad);
    const r = sh(tools.lean, ["-M", "5000", "--run", path.join(HERE, "lean", "SliceToOleanModule.lean"), ndp, path.join(tmp, "core-mismatch.olean")]);
    const line = r.out.split("\n").find(l => l.includes("CORE MISMATCH"));
    if (r.code !== 0 && line) record("control: core mismatch refused by Lean", "PASS", `exit ${r.code}; ${line.trim()}`, ((performance.now() - t0) / 1000).toFixed(3));
    else record("control: core mismatch refused by Lean", "FAIL", `exit ${r.code}; ${r.out.split("\n").slice(-2).join(" | ")}`, ((performance.now() - t0) / 1000).toFixed(3));
  } catch (e) { record("control: core mismatch refused by Lean", "FAIL", String(e.message || e), ((performance.now() - t0) / 1000).toFixed(3)); }
}

if (!leanOk) { record("lexlean lock and verify of the example", "NOT RUN", "Lean not found, so the cited modules cannot be built", "0"); record("control: verify without the cited modules fails", "NOT RUN", "Lean not found, so the cited modules cannot be built", "0"); }
else if (!lexlean) { record("lexlean lock and verify of the example", "NOT RUN", "lexlean not found on PATH and no --lexlean given", "0"); record("control: verify without the cited modules fails", "NOT RUN", "lexlean not found on PATH and no --lexlean given", "0"); }
else if (!lexleanIsCompiler) { record("lexlean lock and verify of the example", "NOT RUN", "the lexlean found is not the LexLean compiler (its help lists no lock command); give the compiler with --lexlean", "0"); record("control: verify without the cited modules fails", "NOT RUN", "the lexlean found is not the LexLean compiler", "0"); }
else if (!project) { record("lexlean lock and verify of the example", "NOT RUN", "cite --all did not run", "0"); record("control: verify without the cited modules fails", "NOT RUN", "cite --all did not run", "0"); }
else {
  const cited = results.find(r => r.name === "cite --all with Lean");
  if (cited.status !== "PASS") record("lexlean lock and verify of the example", "NOT RUN", "cite --all with Lean failed", "0");
  else {
    const l = sh(lexlean, ["lock"], { cwd: project });
    const v = l.code === 0 ? sh(lexlean, ["verify"], { cwd: project }) : null;
    const ok = l.code === 0 && v && v.code === 0;
    record("lexlean lock and verify of the example", ok ? "PASS" : "FAIL", `lock exit ${l.code}; verify exit ${v ? v.code : "not run"}; ${(v ? v.out : l.out).split("\n").slice(-3).join(" | ")}`, (Number(l.secs) + Number(v ? v.secs : 0)).toFixed(3));
    // Control: without the cited modules, verify must fail.
    const bare = path.join(tmp, "example-no-lake");
    fs.cpSync(project, bare, { recursive: true });
    fs.rmSync(path.join(bare, ".lake"), { recursive: true, force: true });
    const v2 = sh(lexlean, ["verify"], { cwd: bare });
    const msg = v2.out.split("\n").find(x => /unknown module prefix/.test(x)) || v2.out.split("\n").slice(-1)[0];
    record("control: verify without the cited modules fails", v2.code !== 0 && /unknown module prefix/.test(v2.out) ? "PASS" : "FAIL", `exit ${v2.code}; ${msg.trim().slice(0, 200)}`, v2.secs);
  }
}

fs.rmSync(tmp, { recursive: true, force: true });
const count = (s) => results.filter(r => r.status === s).length;
console.log(`Summary: ${count("PASS")} PASS, ${count("FAIL")} FAIL, ${count("NOT RUN")} NOT RUN, of ${results.length}`);
process.exit(count("FAIL") ? 1 : 0);
