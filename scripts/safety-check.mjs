#!/usr/bin/env node
// Release safety check: looks for secrets, tokens, email addresses, private paths
// and internal notes anywhere in the release folder.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");

const PATTERNS = [
  { name: "private /workspace path", re: /(?<![A-Za-z0-9_.-])\/workspace\b/ },
  { name: "private /home/box path", re: /\/home\/box\b/ },
  { name: "private /tmp path", re: /\/tmp\b/ },
  { name: "email address", re: /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/ },
  { name: "GitHub token", re: /\b(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{20,}\b/ },
  { name: "generic secret key", re: /\b(?:sk-[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|nsec1[a-z0-9]{20,})\b/ },
  { name: "private key header", re: /BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY/ },
];

function walk(dir, out = []) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.name === ".git" || ent.name === ".lake" || ent.name === ".lexlean" || ent.name === "node_modules") continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walk(full, out);
    else if (ent.isFile()) out.push(full);
  }
  return out;
}

const files = walk(REPO_ROOT);
const findings = [];
for (const f of files) {
  const rel = path.relative(REPO_ROOT, f);
  if (/^READ-FIRST/i.test(path.basename(f))) findings.push(`${rel}: internal READ-FIRST file`);
  // Skip self (this script defines the regexes)
  if (rel === path.join("scripts", "safety-check.mjs")) continue;
  const text = fs.readFileSync(f, "utf8");
  for (const p of PATTERNS) {
    if (p.name === "email address") {
      // Lean internal names such as "x._@.LexLeanRuntime.Portable" look like email addresses.
      // Only a match that is not such a name is reported.
      const hits = text.match(new RegExp(p.re.source, "g")) || [];
      if (hits.some((h) => !h.includes("._@."))) findings.push(`${rel}: matched ${p.name}`);
      continue;
    }
    if (p.re.test(text)) {
      findings.push(`${rel}: matched ${p.name}`);
    }
  }
}

if (findings.length > 0) {
  console.error("SAFETY CHECK FAILED:");
  for (const x of findings) console.error("  - " + x);
  process.exit(1);
}
console.log(`SAFETY CHECK PASSED: ${files.length} files scanned, 0 issues.`);
