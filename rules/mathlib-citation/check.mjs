#!/usr/bin/env node
// Checks the shipped objects without Lean: rehashes every object, compares with manifest.json,
// and checks that the closure of each of the three theorems is complete.
// Usage: node check.mjs [--objects <dir>]
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { kappa } from "./lib/kappa.mjs";
import { loadClosure } from "./cite.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const i = process.argv.indexOf("--objects");
const objectsDir = i >= 0 ? path.resolve(process.argv[i + 1]) : path.join(HERE, "objects");
const manifest = JSON.parse(fs.readFileSync(path.join(HERE, "manifest.json"), "utf8"));
const catalog = JSON.parse(fs.readFileSync(path.join(HERE, "citations.json"), "utf8"));
const t0 = performance.now();
try {
  const files = fs.readdirSync(objectsDir).sort();
  let bytes = 0;
  for (const f of files) {
    const b = fs.readFileSync(path.join(objectsDir, f));
    bytes += b.length;
    const k = kappa(b);
    if (k !== "blake3:" + f) throw new Error(`KAPPA MISMATCH: ${f} hashes to ${k}`);
  }
  if (files.length !== manifest.objectCount) throw new Error(`COUNT MISMATCH: ${files.length} objects, manifest lists ${manifest.objectCount}`);
  for (const o of manifest.objects) {
    const p = path.join(objectsDir, o.kappa.slice(7));
    if (!fs.existsSync(p)) throw new Error(`MISSING piece ${o.kappa} listed in manifest`);
  }
  const { objs, stats } = loadClosure(objectsDir, catalog);
  for (const c of catalog) {
    const got = [...loadClosure(objectsDir, [c]).objs.keys()].sort();
    if (JSON.stringify(got) !== JSON.stringify(manifest.closures[c.name])) throw new Error(`CLOSURE MISMATCH for ${c.name}`);
    console.log(`Closure:   ${c.name}: ${got.length} objects, complete`);
  }
  console.log(`Objects:   ${files.length} objects, ${bytes} bytes, every kappa recomputed and matched; ${objs.size} reachable from the three theorems; ${stats.recomputed} closure reads rehashed`);
  console.log(`Verdict:   CHECKED (hashes and closures only; this does not run Lean)`);
  console.log(`Time:      ${((performance.now() - t0) / 1000).toFixed(3)}s`);
} catch (e) {
  console.error("Verdict:   REFUSED (" + (e.message || e) + ")");
  process.exit(1);
}
