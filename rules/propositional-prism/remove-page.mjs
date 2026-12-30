#!/usr/bin/env node
// Makes the command line checker file from a full build of the propositional proof tool.
//
//   node rules/propositional-prism/remove-page.mjs <full-build.holo> <output.holo>
//
// The full build also carries the browser page. The command line tool never uses the page,
// so this script writes a copy of the container without the page object and without the
// page entry in the header, and seals the copy again. The compiled guest and the LexLean
// sources stay byte for byte the same, so the checker record stays the same.
// With --check, the output path is compared instead of written:
//
//   node rules/propositional-prism/remove-page.mjs --check <full-build.holo> <shipped.holo>

import fs from "node:fs";
import { blake3 } from "../../core/lib/blake3.mjs";
import { contentKappa, kappaOfBytes } from "../../core/lib/object.mjs";
import { readContainer, readHolo } from "./holo-reader.mjs";

const args = process.argv.slice(2);
const check = args[0] === "--check";
if (check) args.shift();
if (args.length !== 2) {
  console.error("Usage: node rules/propositional-prism/remove-page.mjs [--check] <full-build.holo> <output.holo>");
  process.exit(2);
}

function uleb(n) {
  const out = [];
  do {
    let c = n % 128;
    n = Math.floor(n / 128);
    if (n) c |= 128;
    out.push(c);
  } while (n);
  return Buffer.from(out);
}

function encodeContainer(magic, objects) {
  const body = Buffer.concat(objects);
  const pre = Buffer.concat([magic, uleb(objects.length), ...objects.map((o) => uleb(o.length)), uleb(body.length), body]);
  return Buffer.concat([pre, Buffer.from(blake3(pre))]);
}

const input = fs.readFileSync(args[0]);
const objects = readContainer(input, kappaOfBytes);
const before = readHolo(input, kappaOfBytes);
if (!encodeContainer(input.subarray(0, 8), objects).equals(input)) {
  console.error("REMOVE PAGE FAILED: the input container is not in the expected form");
  process.exit(1);
}
const head = JSON.parse(objects[0].toString("utf8"));
const view = head.objects.find((o) => o.role === "view");
if (!view) {
  console.error("REMOVE PAGE FAILED: the input has no page object");
  process.exit(1);
}
const viewIndex = objects.findIndex((o, i) => i > 0 && o.length === view.length && kappaOfBytes(o) === view.kappa);
const newHead = {
  ...head,
  layers: head.layers.filter((l) => l.kind !== "view"),
  objects: head.objects.filter((o) => o.role !== "view"),
};
const kept = [Buffer.from(JSON.stringify(newHead), "utf8"), ...objects.slice(1).filter((o, i) => i + 1 !== viewIndex)];
const output = encodeContainer(input.subarray(0, 8), kept);
const after = readHolo(output, kappaOfBytes);
if (!after.guest.equals(before.guest)) {
  console.error("REMOVE PAGE FAILED: the compiled guest changed");
  process.exit(1);
}
for (const [name, bytes] of before.sources) {
  const other = after.sources.get(name);
  if (!other || !other.equals(bytes)) {
    console.error("REMOVE PAGE FAILED: source changed: " + name);
    process.exit(1);
  }
}

if (check) {
  const shipped = fs.readFileSync(args[1]);
  if (!shipped.equals(output)) {
    console.error("REMOVE PAGE CHECK FAILED: " + args[1] + " is not the full build without its page");
    process.exit(1);
  }
  console.log("REMOVE PAGE CHECK PASSED: " + args[1] + " " + contentKappa(shipped));
} else {
  fs.writeFileSync(args[1], output);
  console.log("WROTE " + args[1] + " " + output.length + " bytes " + contentKappa(output));
}
console.log("Full build: " + contentKappa(input));
console.log("Guest:      " + contentKappa(after.guest));
