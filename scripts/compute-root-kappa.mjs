#!/usr/bin/env node
// Computes deterministic cross-platform root kappas for CI matrix comparison.
// Uses plain contentKappa(exact LF-normalized bytes) for text files and canonical uor/obj/1 records.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { contentKappa, makeObject, kappaOf } from "../core/lib/object.mjs";
import { encodeCnf, makeResEvidence, buildUnsatChain } from "../core/examples/cnf-cert-rule.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");

function readNormalizedBytes(relPath) {
  const raw = fs.readFileSync(path.join(REPO_ROOT, relPath));
  // Normalize CRLF -> LF on Windows checkouts so Git autocrlf never alters text kappas.
  const str = raw.toString("utf8").replace(/\r\n/g, "\n");
  return new TextEncoder().encode(str);
}

const coreFiles = [
  "core/lib/blake3.mjs",
  "core/lib/object.mjs",
  "core/lib/core.mjs",
  "core/lib/split.mjs",
];
const coreFileKappas = coreFiles.map(f => contentKappa(readNormalizedBytes(f)));
const coreRootKappa = kappaOf(makeObject("uor/obj/core/1", coreFileKappas, "lexlean-core/1"));

const u100 = buildUnsatChain(100);
const cnf100K = contentKappa(encodeCnf(u100.clauses));
const ev100K = kappaOf(makeResEvidence(cnf100K, u100.steps));
const rec100K = kappaOf(makeObject("uor/rule/cnf_cert/1", [cnf100K], "UNSAT"));

const out = {
  platform: process.platform,
  arch: process.arch,
  node: process.version,
  abc_kappa: contentKappa("abc"),
  core_root_kappa: coreRootKappa,
  cnf100_claim_kappa: cnf100K,
  cnf100_evidence_kappa: ev100K,
  cnf100_record_kappa: rec100K,
};

const outPath = process.argv[2];
if (outPath) {
  fs.writeFileSync(outPath, JSON.stringify(out, null, 2) + "\n");
}
console.log(JSON.stringify(out, null, 2));
