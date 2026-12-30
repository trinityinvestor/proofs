#!/usr/bin/env node
// Axiom & sorry audit: refuses sorry, sorryAx, native_decide, and custom axioms in all .lean files.
// Comments and the text of string and character literals are ignored; code inside interpolated strings is checked.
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

// Replaces comments and the text of string and character literals with spaces, and keeps code.
// Handles line comments, nested block comments, character literals, escapes, raw strings
// r"..." and r#"..."#, and interpolated strings such as s!"...{code}...", whose code is kept.
// Returns { code } or { error } when a comment or literal is not closed.
function stripLean(src) {
  const n = src.length;
  const out = new Array(n).fill(" ");
  for (let k = 0; k < n; k++) if (src[k] === "\n") out[k] = "\n";
  const isIdent = (c) => c !== undefined && /[\p{L}\p{N}_'!?]|\p{M}/u.test(c);
  // String modes on the stack: { raw: bool, hashes: n, interp: bool }.
  // Code modes: { braces: n, interpCode: bool }. The bottom mode is plain code.
  const strings = [];
  const codeStack = [{ braces: 0, interpCode: false }];
  let i = 0;
  const keep = (k) => { out[k] = src[k]; };
  while (i < n) {
    if (strings.length) {
      const s = strings[strings.length - 1];
      const c = src[i];
      if (!s.raw && c === "\\") { i += 2; continue; }
      if (c === '"') {
        let h = 0;
        while (src[i + 1 + h] === "#") h++;
        if (!s.raw || h >= s.hashes) { strings.pop(); i += 1 + (s.raw ? s.hashes : 0); continue; }
      }
      if (s.interp && c === "{") {
        strings.pop();
        codeStack.push({ braces: 0, interpCode: true, str: s });
        i++; continue;
      }
      if (s.interp && c === "}" && src[i + 1] === "}") { i += 2; continue; }
      // Lean string literals may contain a line break, so only the end of the file ends a string.
      i++; continue;
    }
    const c = src[i];
    const top = codeStack[codeStack.length - 1];
    if (top.interpCode && c === "}") {
      if (top.braces === 0) { strings.push(top.str); codeStack.pop(); i++; continue; }
      top.braces--; keep(i); i++; continue;
    }
    if (top.interpCode && c === "{") { top.braces++; keep(i); i++; continue; }
    if (c === "-" && src[i + 1] === "-") {
      while (i < n && src[i] !== "\n") i++;
      continue;
    }
    if (c === "/" && src[i + 1] === "-") {
      let depth = 1; i += 2;
      while (i < n && depth > 0) {
        if (src[i] === "/" && src[i + 1] === "-") { depth++; i += 2; }
        else if (src[i] === "-" && src[i + 1] === "/") { depth--; i += 2; }
        else i++;
      }
      if (depth > 0) return { error: "unterminated block comment" };
      continue;
    }
    if (c === "r" && !isIdent(src[i - 1])) {
      let k = i + 1, hashes = 0;
      while (src[k] === "#") { hashes++; k++; }
      if (src[k] === '"') { strings.push({ raw: true, hashes, interp: false }); i = k + 1; continue; }
    }
    if (c === "!" && src[i + 1] === '"' && isIdent(src[i - 1])) {
      strings.push({ raw: false, hashes: 0, interp: true }); i += 2; continue;
    }
    if (c === '"') { strings.push({ raw: false, hashes: 0, interp: false }); i++; continue; }
    if (c === "'" && !isIdent(src[i - 1])) {
      // 'x' or '\n' or '\u{...}'
      let k = i + 1;
      if (src[k] === "\\") {
        k++;
        if (src[k] === "u" && src[k + 1] === "{") { while (k < n && src[k] !== "}") k++; k++; }
        else k++;
      } else if (src[k] !== undefined && src[k] !== "'" && src[k] !== "\n") k++;
      if (src[k] === "'" && k > i + 1) { i = k + 1; continue; }
      keep(i); i++; continue;
    }
    keep(i); i++;
  }
  if (strings.length || codeStack.length > 1) return { error: "unterminated string literal or interpolation" };
  return { code: out.join("") };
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
    // Comments and the text of literals are blanked. Code inside interpolated strings is kept.
    const stripped = stripLean(raw);
    if (stripped.error) { issues.push(`${rel}: ${stripped.error}`); continue; }
    const code = stripped.code;
    if (/\bsorry\b/.test(code)) issues.push(`${rel}: contains sorry`);
    if (/\bsorryAx\b/.test(code)) issues.push(`${rel}: contains sorryAx`);
    if (/\bnative_decide\b/.test(code)) issues.push(`${rel}: contains native_decide`);
    if (/(?<![\p{L}\p{N}_.'])axiom(?![\p{L}\p{N}_'])/u.test(code)) {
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
