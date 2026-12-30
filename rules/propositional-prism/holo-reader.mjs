// Reads the objects of a holo v6 container and checks every object against its BLAKE3 kappa.
// SPDX-License-Identifier: Apache-2.0
import { encodeRecord, RULES } from "./object-form.mjs";

export const CHECKER_SOURCES = [
  "app/src/App.lex.tex",
  "app/src/Codec.lex.tex",
  "app/src/Descriptor.lex.tex",
  "app/src/Kappa.lex.tex",
  "app/src/PropLogic.lex.tex",
  "app/src/StepVerify.lex.tex",
  "app/src/Verdict.lex.tex",
  "app/src/Foundation/Bytes.lex.tex",
  "app/src/Foundation/View/Text/V1/Model.lex.tex",
];

export function readContainer(input, kappa) {
  const b = Buffer.isBuffer(input) ? input : Buffer.from(input);
  const fail = (m) => { throw new Error("HOLO_INVALID: " + m); };
  if (b.length < 40 || !b.subarray(0, 8).equals(Buffer.from([0x55,0x4f,0x52,0x43,2,2,0,0]))) fail("not a holo v6 container");
  let at = 8;
  const uleb = () => {
    let v = 0, scale = 1;
    for (let i = 0; i < 8; i++) {
      if (at >= b.length) fail("truncated header");
      const c = b[at++];
      v += (c & 127) * scale;
      if (!Number.isSafeInteger(v)) fail("length too large");
      if (c < 128) return v;
      scale *= 128;
    }
    return fail("bad length");
  };
  const count = uleb();
  if (count < 1 || count > 4097) fail("bad object count");
  const lengths = [];
  for (let i = 0; i < count; i++) lengths.push(uleb());
  const bodyLength = uleb();
  const end = b.length - 32;
  if (at + bodyLength !== end || lengths.reduce((a, x) => a + x, 0) !== bodyLength) fail("bad body length");
  const seal = kappa(b.subarray(0, end)).slice(7);
  if (seal !== b.subarray(end).toString("hex")) fail("container seal does not match its bytes");
  const objects = [];
  for (const n of lengths) { objects.push(b.subarray(at, at + n)); at += n; }
  return objects;
}

export function readHolo(input, kappa) {
  const objects = readContainer(input, kappa);
  let head;
  try { head = JSON.parse(objects[0].toString("utf8")); } catch { throw new Error("HOLO_INVALID: header is not JSON"); }
  if (head.schema !== "prism/holo/6" || !Array.isArray(head.objects)) throw new Error("HOLO_INVALID: bad header");
  const parts = {};
  let cursor = 1;
  for (const o of head.objects) {
    while (cursor < objects.length && !(objects[cursor].length === o.length && kappa(objects[cursor]) === o.kappa)) cursor++;
    if (cursor >= objects.length) throw new Error("HOLO_INVALID: " + o.role + " does not match its kappa");
    if (Object.hasOwn(parts, o.role)) throw new Error("HOLO_INVALID: duplicate " + o.role);
    parts[o.role] = objects[cursor++];
  }
  if (!parts.guest || !parts.sources) throw new Error("HOLO_INVALID: guest or sources missing");
  const src = readContainer(parts.sources, kappa);
  let index;
  try { index = JSON.parse(src[0].toString("utf8")); } catch { throw new Error("HOLO_INVALID: source index is not JSON"); }
  if (index.schema !== "prism/model-sources/1" || !Array.isArray(index.files) || index.files.length !== src.length - 1) throw new Error("HOLO_INVALID: bad source index");
  const sources = new Map();
  index.files.forEach((f, i) => {
    const bytes = src[i + 1];
    if (sources.has("app/" + f.path) || bytes.length !== f.length || kappa(bytes) !== f.kappa) throw new Error("HOLO_INVALID: source " + f.path + " does not match its kappa");
    sources.set("app/" + f.path, bytes);
  });
  const guest = parts.guest;
  if (head.layers?.[0]?.kappa !== kappa(guest)) throw new Error("HOLO_INVALID: entry layer is not the guest");
  return { header: head, guest, sources, parts };
}

// The checker record: BLAKE3 of the encoded record over the decision sources and the compiled guest.
export function checkerObject(sourceMap, guestBytes, kappa) {
  const lines = [
    "uor/checker/proof-tool-prism/1",
    "covers: the LexLean sources that decide every verdict, and the compiled guest made from them. The page is not covered, because it carries this record",
    "note: this manifest is computed outside the checker; the checker kappa is never written into the sources or the built holo",
    "sources: blake3 of the exact file bytes, byte length, path",
  ];
  const inputs = [];
  const guestKappa = kappa(guestBytes);
  for (const rel of [...CHECKER_SOURCES].sort()) {
    const raw = sourceMap.get(rel);
    if (!raw) throw new Error("CHECKER_SOURCE_MISSING: " + rel);
    const h = kappa(raw);
    lines.push(h + " " + raw.length + " " + rel);
    inputs.push(h);
  }
  lines.push("artifacts: blake3, byte length, artifact");
  lines.push(guestKappa + " " + guestBytes.length + " guest (BLAKE3 of the guest bytes in the holo, equal to the kappa recorded in the header)");
  inputs.push(guestKappa);
  const manifest = Buffer.from(lines.join(String.fromCharCode(10)) + String.fromCharCode(10), "utf8");
  const block = encodeRecord(RULES.checker, inputs, manifest);
  return { block, payload: manifest, inputs, kappa: kappa(block) };
}

export function compileGuest(guestBytes) {
  const module = new WebAssembly.Module(guestBytes);
  if (WebAssembly.Module.imports(module).length) throw new Error("HOLO_INVALID: guest requires imports");
  return function run(request) {
    const bytes = typeof request === "string" ? new TextEncoder().encode(request) : request;
    const { exports } = new WebAssembly.Instance(module, {});
    const at = exports.holo_alloc(bytes.length) >>> 0;
    new Uint8Array(exports.memory.buffer, at, bytes.length).set(bytes);
    const packed = BigInt.asUintN(64, exports.holo_run(at, bytes.length));
    const offset = Number(packed >> 32n);
    const length = Number(packed & 0xffffffffn);
    if (offset + length > exports.memory.buffer.byteLength) throw new Error("HOLO_INVALID: guest response is outside memory");
    return new TextDecoder("utf-8", { fatal: true }).decode(new Uint8Array(exports.memory.buffer, offset, length));
  };
}
