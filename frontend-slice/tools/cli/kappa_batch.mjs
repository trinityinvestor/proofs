// Computes kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x)) for a batch of inputs.
// Reads a JSON list [{id, file} or {id, utf8}] on standard input and writes {id: kappa}.
// Uses the one address rule implementation of this repository, core/lib/blake3.mjs.
import fs from "node:fs";
import { blake3Hex } from "../../../core/lib/blake3.mjs";

const input = JSON.parse(fs.readFileSync(0, "utf8"));
const out = {};
for (const item of input) {
  if (item.file !== undefined) {
    out[item.id] = "blake3:" + blake3Hex(new Uint8Array(fs.readFileSync(item.file)));
  } else if (item.utf8 !== undefined) {
    out[item.id] = "blake3:" + blake3Hex(new TextEncoder().encode(item.utf8));
  }
}
process.stdout.write(JSON.stringify(out));
