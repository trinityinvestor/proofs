#!/usr/bin/env node
// Prints the JavaScript Metamath checker from the LexLean model.
//   node scripts/generate-metamath-js.mjs [path to lexlean]          write the generated file
//   node scripts/generate-metamath-js.mjs [path to lexlean] --check  compare, write nothing
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { contentKappa } from "../core/lib/object.mjs";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const MODEL = path.join(ROOT, "rules", "metamath", "mm-lexlean");
const OUTPUT = path.join(ROOT, "rules", "metamath", "js", "mm-kernel.generated.js");
const args = process.argv.slice(2);
const check = args.includes("--check");
const given = args.find(a => !a.startsWith("--"));
const lexlean = given && (given.includes("/") || given.includes(path.sep)) ? path.resolve(given) : (given || "lexlean");
const request = {"spec":"lexlean/production-request/2","roots":[{"root":"UniversalKernel.MmKernel.checkDatabase","package":{"name":"mm_kernel","version":"1.0.0"},"targets":[{"id":"js-std","digest":"blake3:86b5bfcec234512fcd7745c5e28b04856c5b561c9ceb3db70cedc8f46906a8bb"}]}]};

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "uor-generate-mm-"));
function run(a) {
  const r = spawnSync(lexlean, a, { cwd: tmp, encoding: "utf8", maxBuffer: 256 * 1024 * 1024 });
  if (r.status !== 0) throw new Error("lexlean " + a.join(" ") + " failed (exit " + r.status + "): " + (r.stderr || "") + (r.error ? r.error.message : "") + (r.stdout || "").slice(0, 2000));
  return r.stdout;
}
try {
  for (const name of ["lexlean.toml", "glossary"]) fs.cpSync(path.join(MODEL, name), path.join(tmp, name), { recursive: true });
  for (const name of ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]) fs.copyFileSync(path.join(MODEL, name), path.join(tmp, name));
  fs.mkdirSync(path.join(tmp, "src"));
  const src = fs.readFileSync(path.join(MODEL, "src", "MmKernel.lex.tex"), "utf8");
  const marker = "definition{\n  name: checkDatabase,\n  parameters: [stmts : (List Stmt)],\n  result: DbRes,\n  body: (checkDatabaseAux stmts (initDbState)),\n  executable: true\n}";
  if (src.split(marker).length !== 2) throw new Error("checkDatabase definition not found exactly once");
  const modified = src.replace(marker, marker.replace("  executable: true\n}", "  executable: true,\n  production: {effects: [allocation, overflow, recursion], targets: [js-std]}\n}"));
  fs.writeFileSync(path.join(tmp, "src", "MmKernel.lex.tex"), modified);
  fs.writeFileSync(path.join(tmp, "req.json"), JSON.stringify(request));
  run(["lock"]);
  const projection = JSON.parse(run(["production", "project", "--request", "req.json"]));
  const file = projection.files.find(f => f.path === "packages/js-std/mm_kernel/src/index.js");
  if (!file || typeof file.text !== "string") throw new Error("compiler output has no JavaScript checker");
  const bytes = Buffer.from(file.text, "utf8");
  if (bytes.length !== file.byte_length || contentKappa(new Uint8Array(bytes)) !== file.kappa) throw new Error("compiler output does not match its reported kappa");
  if (check) {
    if (!fs.readFileSync(OUTPUT).equals(bytes)) throw new Error("generated JavaScript differs from the shipped file");
    console.log("GENERATED JAVASCRIPT MATCHES " + file.kappa);
  } else {
    fs.writeFileSync(OUTPUT, bytes);
    console.log("GENERATED JAVASCRIPT WRITTEN " + file.kappa);
  }
} catch (e) {
  console.error(e.message || String(e));
  process.exitCode = 1;
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
