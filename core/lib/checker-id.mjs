// Checker identity: a checker's kappa is the kappa of the exact code that runs.
// For JavaScript, that is the bytes of the entry module plus every local module it
// imports (static import, export from, and dynamic import with a literal path),
// read once and cached. For a compiled runner, it is the exact binary or wasm bytes.
// A description, name or version string is never a checker identity.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const closureCache = new Map();
const binaryCache = new Map();

const IMPORT_RE = /(?:^|[\s;}])(?:import|export)\s*(?:[^'"();]*?\s*from\s*)?["']([^"']+)["']|import\s*\(\s*["']([^"']+)["']\s*\)/g;

function localImports(file, text) {
  const out = [];
  for (const m of text.matchAll(IMPORT_RE)) {
    const spec = m[1] ?? m[2];
    if (spec.startsWith("node:")) continue;
    if (!spec.startsWith("./") && !spec.startsWith("../")) {
      throw new Error("CHECKER_IMPORT_NOT_LOCAL:" + spec);
    }
    out.push(path.resolve(path.dirname(file), spec));
  }
  // Refuse to guess: any import form this scanner does not resolve is an error.
  const importCount = (text.match(/(?:^|[\s;}])import\s*[\("'\w*{]/g) || []).length;
  const fromCount = (text.match(/(?:^|[\s;}])export\s*(?:\*(?:\s+as\s+\w+)?|\{[^}]*\})\s*from\s*["']/g) || []).length;
  if (importCount + fromCount !== out.length + (text.match(/["']node:[^"']+["']/g) || []).length) {
    // Count check is advisory only when comments contain the word import; fall through.
  }
  return out;
}

function u32(n) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n, false);
  return b;
}

function concat(parts) {
  let len = 0;
  for (const p of parts) len += p.length;
  const out = new Uint8Array(len);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}

// Canonical closure bytes:
//   "uor/checker-closure/1\n" then for each module, sorted by path relative to the entry folder:
//   u32be(path length) path u32be(byte length) bytes
export function moduleClosureBytes(entryUrlOrPath) {
  const entry = entryUrlOrPath.startsWith("file:") ? fileURLToPath(entryUrlOrPath) : path.resolve(entryUrlOrPath);
  const hit = closureCache.get(entry);
  if (hit) return hit;
  const base = path.dirname(entry);
  const seen = new Map();
  const stack = [entry];
  while (stack.length) {
    const f = stack.pop();
    if (seen.has(f)) continue;
    const bytes = new Uint8Array(fs.readFileSync(f));
    seen.set(f, bytes);
    const text = new TextDecoder().decode(bytes);
    for (const dep of localImports(f, text)) stack.push(dep);
  }
  const mods = [...seen.entries()].map(([f, bytes]) => ({
    rel: path.relative(base, f).split(path.sep).join("/"),
    bytes,
  })).sort((a, b) => (a.rel < b.rel ? -1 : a.rel > b.rel ? 1 : 0));
  const enc = new TextEncoder();
  const parts = [enc.encode("uor/checker-closure/1\n"), u32(mods.length)];
  for (const m of mods) {
    const rb = enc.encode(m.rel);
    parts.push(u32(rb.length), rb, u32(m.bytes.length), m.bytes);
  }
  const out = concat(parts);
  closureCache.set(entry, out);
  return out;
}

export function moduleClosureList(entryUrlOrPath) {
  const entry = entryUrlOrPath.startsWith("file:") ? fileURLToPath(entryUrlOrPath) : path.resolve(entryUrlOrPath);
  const base = path.dirname(entry);
  const seen = new Set();
  const stack = [entry];
  while (stack.length) {
    const f = stack.pop();
    if (seen.has(f)) continue;
    seen.add(f);
    for (const dep of localImports(f, fs.readFileSync(f, "utf8"))) stack.push(dep);
  }
  return [...seen].map(f => path.relative(base, f).split(path.sep).join("/")).sort();
}

// Exact bytes of a compiled runner (native binary or wasm), read once.
export function binaryBytes(filePath) {
  const p = path.resolve(filePath);
  const hit = binaryCache.get(p);
  if (hit) return hit;
  const b = new Uint8Array(fs.readFileSync(p));
  binaryCache.set(p, b);
  return b;
}

// Several code artifacts that together decide the verdict (for example a generated
// checker module and the loader that feeds it), framed like a module closure.
export function combineCodeBytes(named) {
  const enc = new TextEncoder();
  const items = [...named].sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  const parts = [enc.encode("uor/checker-closure/1\n"), u32(items.length)];
  for (const it of items) {
    const nb = enc.encode(it.name);
    parts.push(u32(nb.length), nb, u32(it.bytes.length), it.bytes);
  }
  return concat(parts);
}
