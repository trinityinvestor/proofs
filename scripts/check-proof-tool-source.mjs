#!/usr/bin/env node
// Checks the shipped everyday logic proof tool against the readable source shipped with it.
// Needs Node.js only. It does not rebuild; rebuilding is described in
// rules/propositional-prism/source/REBUILD.md.
//
// 1. The checker file is a valid container, and it has no browser page.
// 2. Every source file embedded in the checker file is byte for byte the same as the file in source/.
// 3. Every LexLean source in source/app/src is embedded in the checker file.
// 4. The checker record computed from the embedded sources and guest has the expected kappa.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { contentKappa } from "../core/lib/object.mjs";
import { readHolo, checkerObject } from "../rules/propositional-prism/holo-reader.mjs";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const DIR = path.join(ROOT, "rules", "propositional-prism");
const HOLO = path.join(DIR, "proof-tool-prism.holo");
const SOURCE = path.join(DIR, "source");
const EXPECTED_CHECKER = "blake3:11eeaf73df20301f8f4a689fde8a2a2e879bb109733ca7d9a01c98a7a9170d8d";

let failures = 0;
function ok(cond, msg) {
  console.log((cond ? "ok   " : "FAIL ") + msg);
  if (!cond) failures++;
}

const bytes = fs.readFileSync(HOLO);
let holo;
try {
  holo = readHolo(bytes, contentKappa);
  ok(true, "checker file is a valid container: " + contentKappa(bytes));
} catch (e) {
  ok(false, "checker file is not valid: " + e.message);
  process.exit(1);
}
ok(!Object.hasOwn(holo.parts, "view"), "checker file has no browser page");

let same = 0;
for (const [name, embedded] of holo.sources) {
  const p = path.join(SOURCE, ...name.split("/"));
  if (fs.existsSync(p) && fs.readFileSync(p).equals(embedded)) same++;
  else ok(false, "embedded source differs from source/" + name);
}
ok(same === holo.sources.size, same + " of " + holo.sources.size + " embedded source files match source/");

function walk(dir, out = []) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walk(full, out);
    else if (ent.isFile()) out.push(full);
  }
  return out;
}
const lex = walk(path.join(SOURCE, "app", "src"));
const missing = lex.filter((f) => {
  const rel = "app/src/" + path.relative(path.join(SOURCE, "app", "src"), f).split(path.sep).join("/");
  return !holo.sources.has(rel);
});
ok(missing.length === 0, lex.length + " LexLean source files in source/app/src, " + missing.length + " missing from the checker file");

const checker = checkerObject(holo.sources, holo.guest, contentKappa).kappa;
ok(checker === EXPECTED_CHECKER, "checker record " + checker);

if (failures) {
  console.error("PROOF TOOL SOURCE CHECK FAILED: " + failures);
  process.exit(1);
}
console.log("PROOF TOOL SOURCE CHECK PASSED");
