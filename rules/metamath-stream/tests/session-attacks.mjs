// Attacks through the full library stream session (receiver + generated checker stdin mode).
// Seeded. Required: 0 false ACCEPTED, and no final PROVEN for a refused or undecided file.
import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { fileURLToPath } from "node:url";
import { checkerPath } from "../lib/checker.mjs";
import { checkMmFile } from "../../../rules/metamath/js/mm-loader.mjs";
// Oracle: the Node.js Metamath checker of this repository. status 0 means accepted.
function nodeCheck(file) { const r = checkMmFile(file); return { status: r.status === "ok" && r.theorems > 0 ? 0 : 1 }; }
const HERE = path.dirname(fileURLToPath(import.meta.url));
if (!fs.existsSync(checkerPath())) {
  console.log("NOT RUN session attacks: the streaming checker is not built. Build it with Lean 4 (v4.32.2): cd checker && lake build stream-checker");
  process.exit(0);
}
import { buildLibraryObjects, buildLibraryStreamBytes, encodePieceFrame, PIECE_KIND, STREAM_HEADER_BYTES, PIECE_HEADER_BYTES, readU32be } from "../lib/stream-format.mjs";
import { splitStatements, theoremLabels } from "../lib/mm-library.mjs";
import { LibraryStreamSession } from "../lib/library-stream.mjs";
import { contentKappa } from "../lib/core-bridge.mjs";

let seed = Number(process.argv[2] || 20261230);
const N = Number(process.argv[3] || 5000);
function rnd() { seed |= 0; seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }
const ri = (n) => Math.floor(rnd() * n);

const files = ["demo0", "hol"].map((f) => new Uint8Array(fs.readFileSync(path.join(HERE, "examples", f + ".mm"))));

function parseFrames(bytes) {
  const frames = [];
  let off = STREAM_HEADER_BYTES;
  while (off + PIECE_HEADER_BYTES <= bytes.length) {
    const len = readU32be(bytes, off + 33);
    frames.push({ start: off, end: off + PIECE_HEADER_BYTES + len, kind: bytes[off] });
    off += PIECE_HEADER_BYTES + len;
    if (len === 0) break;
  }
  return { frames, tail: off };
}
function join(parts) { const n = parts.reduce((a, p) => a + p.length, 0); const o = new Uint8Array(n); let k = 0; for (const p of parts) { o.set(p, k); k += p.length; } return o; }

function buildStream(src, labels) {
  const lib = buildLibraryObjects(src, labels);
  return { lib, bytes: buildLibraryStreamBytes(lib) };
}

async function run(bytes, rootKappa, opts = {}) {
  const early = [];
  const s = new LibraryStreamSession({ rootKappa, killCheckerAfter: opts.killAfter ?? null, onVerdict: (v) => early.push(v.verdict) });
  const step = 1 + ri(70000);
  for (let i = 0; i < bytes.length; i += step) s.feedBytes(bytes.subarray(i, Math.min(i + step, bytes.length)));
  const res = await s.finish();
  return { res, early };
}

const cats = {};
function rec(cat, ok, info) {
  cats[cat] ??= { cases: 0, ok: 0, falseAccepted: 0, finalProvenOnNotAccepted: 0, earlyProven: 0, examples: [] };
  const c = cats[cat];
  c.cases++;
  if (ok) c.ok++;
  else if (c.examples.length < 3) c.examples.push(info);
}

const t0 = Date.now();
// valid controls
for (const src of files) {
  const labels = theoremLabels(splitStatements(src).stmts);
  if (labels.length === 0) {
    // the edit destroyed every theorem statement; not a library stream, count and skip
    rec("skipped_no_theorems_after_edit", true, {});
    continue;
  }
  const { lib, bytes } = buildStream(src, labels);
  const { res, early } = await run(bytes, lib.rootKappa);
  rec("valid_control", res.verdict === "ACCEPTED" && res.proven === labels.length && early.every((e) => e !== "PROVEN"), { verdict: res.verdict, reason: res.reason });
}

const kinds = ["altered_piece", "missing_piece", "repeated_piece", "reordered_pieces", "child_before_parent", "oversized_piece", "cut_stream", "wrong_root", "theorem_list_differs", "checker_killed", "false_proof_correct_kappa"];
for (let i = 0; i < N; i++) {
  const cat = kinds[i % kinds.length];
  const src0 = files[ri(files.length)];
  const labels0 = theoremLabels(splitStatements(src0).stmts);
  let src = src0;
  let labels = labels0;
  let rootOverride = null;
  let killAfter = null;
  let expectNotAccepted = true;
  if (cat === "false_proof_correct_kappa") {
    // change one proof token to another label, rebuild all kappas honestly
    const txt = Buffer.from(src0).toString("latin1");
    const m = [...txt.matchAll(/\$=([\s\S]*?)\$\./g)];
    const pick = m[ri(m.length)];
    const toks = pick[1].trim().split(/\s+/);
    const j = ri(toks.length);
    toks[j] = toks[j] === "mp" ? "a1" : "mp";
    const altered = txt.slice(0, pick.index) + "$= " + toks.join(" ") + " $." + txt.slice(pick.index + pick[0].length);
    src = new Uint8Array(Buffer.from(altered, "latin1"));
    labels = theoremLabels(splitStatements(src).stmts);
  }
  if (cat === "theorem_list_differs") {
    labels = labels0.slice();
    const j = ri(labels.length);
    if (rnd() < 0.5 && labels.length > 1) labels.splice(j, 1);
    else labels[j] = labels[j] + "x";
  }
  if (labels.length === 0) {
    // the edit destroyed every theorem statement; not a library stream, count and skip
    rec("skipped_no_theorems_after_edit", true, {});
    continue;
  }
  const { lib, bytes } = buildStream(src, labels);
  const { frames } = parseFrames(bytes);
  const parts = frames.map((f) => bytes.subarray(f.start, f.end));
  const header = bytes.subarray(0, STREAM_HEADER_BYTES);
  let stream = bytes;
  let root = lib.rootKappa;
  const body = parts.length; // includes END
  if (cat === "altered_piece") {
    stream = bytes.slice();
    const p = ri(stream.length - STREAM_HEADER_BYTES) + STREAM_HEADER_BYTES;
    stream[p] ^= 1 << ri(8);
  } else if (cat === "missing_piece") {
    const j = 1 + ri(body - 1);
    stream = join([header, ...parts.filter((_, k) => k !== j)]);
  } else if (cat === "repeated_piece") {
    const j = ri(body - 1);
    stream = join([header, ...parts.slice(0, j + 1), parts[j], ...parts.slice(j + 1)]);
  } else if (cat === "reordered_pieces") {
    if (body < 3) continue;
    const a = 1 + ri(body - 2), b = 1 + ri(body - 2);
    if (a === b) continue;
    const q = parts.slice();
    [q[a], q[b]] = [q[b], q[a]];
    stream = join([header, ...q]);
  } else if (cat === "oversized_piece") {
    stream = bytes.slice();
    const f = frames[ri(frames.length)];
    const big = 262145 + ri(1000);
    stream[f.start + 33] = (big >>> 24) & 255; stream[f.start + 34] = (big >>> 16) & 255; stream[f.start + 35] = (big >>> 8) & 255; stream[f.start + 36] = big & 255;
  } else if (cat === "cut_stream") {
    const cut = STREAM_HEADER_BYTES + ri(bytes.length - STREAM_HEADER_BYTES);
    stream = bytes.subarray(0, cut);
  } else if (cat === "wrong_root") {
    const r = lib.rootKappa.split("");
    const p = 7 + ri(64);
    r[p] = r[p] === "0" ? "1" : "0";
    root = r.join("");
  } else if (cat === "checker_killed") {
    killAfter = 1 + ri(Math.max(1, labels.length));
  }
  if (cat === "child_before_parent") {
    // move the root piece after the piece that follows it
    const q = parts.slice();
    [q[0], q[1]] = [q[1], q[0]];
    stream = join([header, ...q]);
  }
  const { res, early } = await run(stream, root, { killAfter });
  const finalProven = res.theorems.filter((t) => t.verdict === "PROVEN").length;
  let note = null;
  if (cat === "reordered_pieces") {
    // Pieces of one parent may arrive in any order; the session puts source chunks back in file
    // order. So ACCEPTED is right only if the source fed equals the original file.
    note = res.verdict === "ACCEPTED" ? (res.sourceMatchesFileKappa ? "accepted_same_source" : "accepted_different_source") : res.verdict;
  }
  if (cat === "checker_killed") {
    const died = String(res.reason).startsWith("CHECKER_DIED");
    note = died ? "checker_died" : "kill_lost_race_checker_finished:" + res.verdict;
  }
  const earlyProven = early.filter((e) => e === "PROVEN").length;
  let ok;
  if (cat === "false_proof_correct_kappa") {
    // the altered proof may by chance still be valid; then ACCEPTED is correct only if the checker accepts the file
    ok = res.verdict !== "ACCEPTED" ? finalProven === 0 : true;
    if (res.verdict === "ACCEPTED") {
      const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "uor-stream-attack-"));
      const tmp = path.join(tmpDir, "check.mm");
      fs.writeFileSync(tmp, src);
      const { spawnSync } = await import("node:child_process");
      const c = nodeCheck(tmp);
      fs.rmSync(tmpDir, { recursive: true, force: true });
      ok = c.status === 0;
      cats.false_proof_accepted_and_mm_runner_ok = (cats.false_proof_accepted_and_mm_runner_ok ?? 0) + (c.status === 0 ? 1 : 0);
    }
  } else if (cat === "reordered_pieces") {
    ok = res.verdict === "ACCEPTED" ? res.sourceMatchesFileKappa === true : finalProven === 0;
  } else if (cat === "checker_killed") {
    ok = String(res.reason).startsWith("CHECKER_DIED") ? (res.verdict === "UNDECIDED" && finalProven === 0) : res.verdict === "ACCEPTED";
  } else ok = res.verdict !== "ACCEPTED" && finalProven === 0;
  rec(cat, ok && earlyProven === 0, { verdict: res.verdict, reason: res.reason, finalProven, earlyProven });
  const c = cats[cat];
  if (res.verdict === "ACCEPTED" && cat !== "false_proof_correct_kappa" && cat !== "reordered_pieces" && cat !== "checker_killed") c.falseAccepted++;
  if (res.verdict === "ACCEPTED" && cat === "reordered_pieces" && res.sourceMatchesFileKappa !== true) c.falseAccepted++;
  if (res.verdict === "ACCEPTED" && cat === "checker_killed" && String(res.reason).startsWith("CHECKER_DIED")) c.falseAccepted++;
  if (note) { c.notes ??= {}; c.notes[note] = (c.notes[note] ?? 0) + 1; }
  if (cat === "false_proof_correct_kappa" && res.verdict === "ACCEPTED" && !ok) c.falseAccepted++;
  if (res.verdict !== "ACCEPTED" && finalProven > 0) c.finalProvenOnNotAccepted++;
  c.earlyProven += earlyProven;
  c.verdicts ??= {};
  c.verdicts[res.verdict] = (c.verdicts[res.verdict] ?? 0) + 1;
}
let falseAccepted = 0, badFinal = 0, earlyProven = 0, cases = 0;
for (const [k, c] of Object.entries(cats)) {
  if (typeof c !== "object") continue;
  falseAccepted += c.falseAccepted; badFinal += c.finalProvenOnNotAccepted; earlyProven += c.earlyProven; cases += c.cases;
}
console.log(JSON.stringify({ seed: Number(process.argv[2] || 20261230), attacks: N, casesIncludingControls: cases, falseAccepted, finalProvenOnNotAccepted: badFinal, earlyProvenLines: earlyProven, seconds: (Date.now() - t0) / 1000, cats }, null, 1));
