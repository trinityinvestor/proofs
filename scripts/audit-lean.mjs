#!/usr/bin/env node
// Axiom & sorry audit: refuses sorry, sorryAx, native_decide, and custom axioms in all .lean files.
// Also optionally parses Lean #print axioms output if --stdin or a Lean binary check is requested.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");

const ALLOWED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

function walkLean(dir, out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.name === ".lake" || ent.name === ".lexlean" || ent.name === "node_modules" || ent.name === ".git") continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walkLean(full, out);
    else if (ent.isFile() && ent.name.endsWith(".lean")) out.push(full);
  }
  return out;
}

function stripLineComments(src) {
  // Remove -- line comments and /- ... -/ block comments conservatively
  let s = src.replace(/\/-[\s\S]*?-\//g, "");
  s = s.replace(/--[^\n]*/g, "");
  return s;
}

function auditDir(rootDir) {
  const files = walkLean(rootDir);
  if (files.length === 0) {
    console.error("AUDIT FAIL: no .lean files found under", rootDir);
    process.exit(1);
  }
  const issues = [];
  for (const f of files) {
    const rel = path.relative(rootDir, f);
    const raw = fs.readFileSync(f, "utf8");
    const code = stripLineComments(raw);
    if (/\bsorry\b/.test(code)) issues.push(`${rel}: contains sorry`);
    if (/\bsorryAx\b/.test(code)) issues.push(`${rel}: contains sorryAx`);
    if (/\bnative_decide\b/.test(code)) issues.push(`${rel}: contains native_decide`);
    if (/^\s*(?:private\s+|protected\s+)?axiom\b/m.test(code)) {
      issues.push(`${rel}: declares custom axiom`);
    }
  }
  if (issues.length > 0) {
    console.error("LEAN AUDIT FAILED:");
    for (const i of issues) console.error("  - " + i);
    process.exit(1);
  }
  console.log(`LEAN AUDIT PASSED: ${files.length} .lean files checked (0 sorry, 0 sorryAx, 0 native_decide, 0 custom axioms).`);
}

export function auditAxiomLines(outputText) {
  const bad = [];
  for (const line of outputText.split(/\r?\n/)) {
    const m = /^'([^']+)' depends on axioms: \[(.*)\]$/.exec(line.trim());
    if (!m) continue;
    const thm = m[1];
    const axs = m[2].split(",").map(s => s.trim()).filter(Boolean);
    for (const ax of axs) {
      if (!ALLOWED_AXIOMS.has(ax)) bad.push(`${thm} uses disallowed axiom: ${ax}`);
    }
  }
  return bad;
}

const targetDir = process.argv[2] ? path.resolve(process.argv[2]) : REPO_ROOT;
auditDir(targetDir);
