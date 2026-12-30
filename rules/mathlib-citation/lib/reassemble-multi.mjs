import fs from "node:fs";
import path from "node:path";
import { kappa } from "./kappa.mjs";

export const FORMAT_DECL = "uor/lean-decl-block/2";
export const FORMAT_STMT = "uor/lean-stmt/2";
export const FORMAT_MANIFEST = "uor/proof-manifest/2";
export const FORMAT_PACK = "uor/kappa-pack/1";

export function canonicalJson(val) {
  if (val === null || typeof val !== "object") return JSON.stringify(val);
  if (Array.isArray(val)) return "[" + val.map(canonicalJson).join(",") + "]";
  const keys = Object.keys(val).filter((k) => val[k] !== undefined).sort();
  return "{" + keys.map((k) => JSON.stringify(k) + ":" + canonicalJson(val[k])).join(",") + "}";
}


// Unified canonical byte form shared across kappa-server, afflom/containers, and IPFS CIDv1 (dag-cbor + blake3):
// Canonical DAG-CBOR map {"data": <utf8 canonical JSON bytes>} (0xa1 0x64 "data" <cbor byte-string header> <payload>).
export function encodeDagCborDataEnvelope(payloadBuf) {
  const n = payloadBuf.length;
  let hdr;
  if (n < 24) hdr = Buffer.from([0x40 + n]);
  else if (n < 256) hdr = Buffer.from([0x58, n]);
  else if (n < 65536) { hdr = Buffer.alloc(3); hdr[0] = 0x59; hdr.writeUInt16BE(n, 1); }
  else { hdr = Buffer.alloc(5); hdr[0] = 0x5a; hdr.writeUInt32BE(n, 1); }
  return Buffer.concat([Buffer.from([0xa1, 0x64, 0x64, 0x61, 0x74, 0x61]), hdr, payloadBuf]);
}

export function decodeDagCborDataEnvelope(envBuf) {
  if (envBuf[0] !== 0xa1 || envBuf[1] !== 0x64 || envBuf.subarray(2, 6).toString("utf8") !== "data") {
    throw new Error("Not a canonical DAG-CBOR {data: bytes} envelope");
  }
  const b = envBuf[6];
  let off = 7, len = 0;
  if (b >= 0x40 && b <= 0x57) { len = b - 0x40; }
  else if (b === 0x58) { len = envBuf[7]; off = 8; }
  else if (b === 0x59) { len = envBuf.readUInt16BE(7); off = 9; }
  else if (b === 0x5a) { len = envBuf.readUInt32BE(7); off = 11; }
  else throw new Error("Unsupported CBOR byte string header: 0x" + b.toString(16));
  if (off + len !== envBuf.length) throw new Error(`Envelope length mismatch: ${off + len} != ${envBuf.length}`);
  return envBuf.subarray(off, off + len);
}

export function kappaToCidV1DagCbor(kappaStr) {
  const digest = Buffer.from(kappaStr.replace(/^blake3:/, ""), "hex");
  const raw = Buffer.concat([Buffer.from([0x01, 0x71, 0x1e, 0x20]), digest]);
  const alphabet = "abcdefghijklmnopqrstuvwxyz234567";
  let bits = 0, val = 0, out = "b";
  for (const byte of raw) {
    val = (val << 8) | byte;
    bits += 8;
    while (bits >= 5) { out += alphabet[(val >>> (bits - 5)) & 31]; bits -= 5; }
  }
  if (bits > 0) out += alphabet[(val << (5 - bits)) & 31];
  return out;
}

export function hashObject(obj) {
  const jsonBytes = Buffer.from(canonicalJson(obj), "utf8");
  const envBytes = encodeDagCborDataEnvelope(jsonBytes);
  return { kappa: kappa(envBytes), bytes: jsonBytes, envBytes };
}

// RFC 6962 style Merkle tree over sorted leaf hashes (avoids odd-leaf duplication defect UP-01)
export function rfc6962MerkleRoot(leafKappas) {
  if (leafKappas.length === 0) return kappa(Buffer.from(""));
  let level = leafKappas.map((k) => kappa(Buffer.concat([Buffer.from([0x00]), Buffer.from(k, "utf8")])));
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += 2) {
      if (i + 1 < level.length) {
        next.push(kappa(Buffer.concat([Buffer.from([0x01]), Buffer.from(level[i], "utf8"), Buffer.from(level[i + 1], "utf8")])));
      } else {
        // RFC 6962: odd trailing node is promoted unchanged, NEVER hashed with itself
        next.push(level[i]);
      }
    }
    level = next;
  }
  return level[0];
}

export function parseNdjson(text) {
  const names = new Map([[0, null]]);
  const levels = new Map([[0, { zero: true }]]);
  const exprs = new Map();
  const rawDecls = [];
  let meta = null;

  let start = 0;
  const len = text.length;
  while (start < len) {
    let end = text.indexOf("\n", start);
    if (end === -1) end = len;
    const line = text.slice(start, end).trim();
    start = end + 1;
    if (!line) continue;
    const obj = JSON.parse(line);
    if ("meta" in obj) {
      meta = obj.meta;
    } else if ("in" in obj) {
      const { in: id, ...rest } = obj;
      names.set(id, rest);
    } else if ("il" in obj) {
      const { il: id, ...rest } = obj;
      levels.set(id, rest);
    } else if ("ie" in obj) {
      const { ie: id, ...rest } = obj;
      exprs.set(id, rest);
    } else {
      rawDecls.push(obj);
    }
  }

  const nameStrCache = new Map([[0, ""]]);
  function nameToString(id) {
    if (nameStrCache.has(id)) return nameStrCache.get(id);
    const chain = [];
    let cur = id;
    while (!nameStrCache.has(cur)) {
      const n = names.get(cur);
      if (!n) throw new Error("Missing name id " + cur);
      chain.push([cur, n]);
      cur = n.str ? n.str.pre : n.num ? n.num.pre : -1;
      if (cur === -1) throw new Error("Unknown name form: " + JSON.stringify(n));
    }
    let acc = nameStrCache.get(cur);
    for (let i = chain.length - 1; i >= 0; i--) {
      const [nid, n] = chain[i];
      const seg = n.str ? n.str.str : String(n.num.i);
      acc = acc ? acc + "." + seg : seg;
      nameStrCache.set(nid, acc);
    }
    return acc;
  }

  return { meta, names, levels, exprs, rawDecls, nameToString };
}

export function groupDecls(rawDecls, nameToString) {
  const blocks = [];
  let quotBuf = [];
  const flushQuot = () => {
    if (quotBuf.length > 0) {
      blocks.push({
        kind: "quot_group",
        primary: "Quot",
        provides: ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"],
        items: quotBuf,
      });
      quotBuf = [];
    }
  };

  for (const d of rawDecls) {
    const kind = Object.keys(d)[0];
    if (kind === "quot") {
      quotBuf.push(d);
      continue;
    }
    flushQuot();
    const body = d[kind];
    if (kind === "inductive") {
      const provides = [];
      for (const t of body.types) provides.push(nameToString(t.name));
      for (const c of body.ctors) provides.push(nameToString(c.name));
      for (const r of body.recs) provides.push(nameToString(r.name));
      blocks.push({
        kind,
        primary: nameToString(body.types[0].name),
        provides,
        items: [d],
      });
    } else {
      const nm = nameToString(body.name);
      blocks.push({
        kind,
        primary: nm,
        provides: [nm],
        items: [d],
      });
    }
  }
  flushQuot();
  return blocks;
}

// Iterative local table normalizer.
// Alpha-canonical by default (stripBinderNames=true): strips binder names to 0 and normalizes
// binderInfo to "default", matching LexLean §9.1 and eliminating lean4export's visitedExprs
// export-order binder-name collision.
function createLocalNormalizer(parsed, opts = {}) {
  const { names, levels, exprs, nameToString } = parsed;
  const stripBinderNames = opts.stripBinderNames !== false;
  const levelParamRename = opts.levelParamRename || null;

  const localNames = [];
  const nameMap = new Map([[0, 0]]);
  const localLevels = [];
  const levelMap = new Map([[0, 0]]);
  const localExprs = [];
  const exprMap = new Map();
  const referencedSymbols = new Set();

  function mapName(rootId) {
    if (nameMap.has(rootId)) return nameMap.get(rootId);
    const chain = [];
    let cur = rootId;
    while (!nameMap.has(cur)) {
      const n = names.get(cur);
      if (!n) throw new Error("Missing name " + cur);
      chain.push([cur, n]);
      cur = n.str ? n.str.pre : n.num ? n.num.pre : -1;
      if (cur === -1) throw new Error("Unknown name node " + JSON.stringify(n));
    }
    for (let i = chain.length - 1; i >= 0; i--) {
      const [oid, n] = chain[i];
      if (nameMap.has(oid)) continue;
      const mapped = n.str
        ? { str: { pre: nameMap.get(n.str.pre), str: n.str.str } }
        : { num: { i: n.num.i, pre: nameMap.get(n.num.pre) } };
      const newId = localNames.length + 1;
      localNames.push(mapped);
      nameMap.set(oid, newId);
    }
    return nameMap.get(rootId);
  }

  function mapLevel(rootId) {
    if (levelMap.has(rootId)) return levelMap.get(rootId);
    const stack = [[rootId, false]];
    while (stack.length > 0) {
      const top = stack[stack.length - 1];
      const oid = top[0];
      if (levelMap.has(oid)) {
        stack.pop();
        continue;
      }
      const l = levels.get(oid);
      if (!l) throw new Error("Missing level " + oid);
      if (!top[1]) {
        top[1] = true;
        if ("succ" in l) {
          if (!levelMap.has(l.succ)) stack.push([l.succ, false]);
        } else if ("max" in l) {
          if (!levelMap.has(l.max[1])) stack.push([l.max[1], false]);
          if (!levelMap.has(l.max[0])) stack.push([l.max[0], false]);
        } else if ("imax" in l) {
          if (!levelMap.has(l.imax[1])) stack.push([l.imax[1], false]);
          if (!levelMap.has(l.imax[0])) stack.push([l.imax[0], false]);
        }
      } else {
        stack.pop();
        let mapped;
        if ("succ" in l) mapped = { succ: levelMap.get(l.succ) };
        else if ("max" in l) mapped = { max: [levelMap.get(l.max[0]), levelMap.get(l.max[1])] };
        else if ("imax" in l) mapped = { imax: [levelMap.get(l.imax[0]), levelMap.get(l.imax[1])] };
        else if ("param" in l) {
          if (levelParamRename) {
            const pname = nameToString(l.param);
            if (!levelParamRename.has(pname)) {
              throw new Error("Undeclared level param in statement: " + pname);
            }
            mapped = { paramIdx: levelParamRename.get(pname) };
          } else {
            mapped = { param: mapName(l.param) };
          }
        } else {
          throw new Error("Unknown level node " + JSON.stringify(l));
        }
        const newId = localLevels.length + 1;
        localLevels.push(mapped);
        levelMap.set(oid, newId);
      }
    }
    return levelMap.get(rootId);
  }

  function mapExpr(rootId) {
    if (exprMap.has(rootId)) return exprMap.get(rootId);
    const stack = [[rootId, false]];
    while (stack.length > 0) {
      const top = stack[stack.length - 1];
      const oid = top[0];
      if (exprMap.has(oid)) {
        stack.pop();
        continue;
      }
      const e = exprs.get(oid);
      if (!e) throw new Error("Missing expr " + oid);
      if (!top[1]) {
        top[1] = true;
        if ("app" in e) {
          if (!exprMap.has(e.app.arg)) stack.push([e.app.arg, false]);
          if (!exprMap.has(e.app.fn)) stack.push([e.app.fn, false]);
        } else if ("lam" in e) {
          if (!exprMap.has(e.lam.body)) stack.push([e.lam.body, false]);
          if (!exprMap.has(e.lam.type)) stack.push([e.lam.type, false]);
        } else if ("forallE" in e) {
          if (!exprMap.has(e.forallE.body)) stack.push([e.forallE.body, false]);
          if (!exprMap.has(e.forallE.type)) stack.push([e.forallE.type, false]);
        } else if ("letE" in e) {
          if (!exprMap.has(e.letE.body)) stack.push([e.letE.body, false]);
          if (!exprMap.has(e.letE.value)) stack.push([e.letE.value, false]);
          if (!exprMap.has(e.letE.type)) stack.push([e.letE.type, false]);
        } else if ("proj" in e) {
          if (!exprMap.has(e.proj.struct)) stack.push([e.proj.struct, false]);
        } else if ("mdata" in e) {
          if (!exprMap.has(e.mdata.expr)) stack.push([e.mdata.expr, false]);
        }
      } else {
        stack.pop();
        let mapped;
        if ("bvar" in e) {
          mapped = { bvar: e.bvar };
        } else if ("sort" in e) {
          mapped = { sort: mapLevel(e.sort) };
        } else if ("const" in e) {
          referencedSymbols.add(nameToString(e.const.name));
          mapped = { const: { name: mapName(e.const.name), us: e.const.us.map(mapLevel) } };
        } else if ("app" in e) {
          mapped = { app: { arg: exprMap.get(e.app.arg), fn: exprMap.get(e.app.fn) } };
        } else if ("lam" in e) {
          mapped = {
            lam: {
              binderInfo: stripBinderNames ? "default" : e.lam.binderInfo,
              body: exprMap.get(e.lam.body),
              name: stripBinderNames ? 0 : mapName(e.lam.name),
              type: exprMap.get(e.lam.type),
            },
          };
        } else if ("forallE" in e) {
          mapped = {
            forallE: {
              binderInfo: stripBinderNames ? "default" : e.forallE.binderInfo,
              body: exprMap.get(e.forallE.body),
              name: stripBinderNames ? 0 : mapName(e.forallE.name),
              type: exprMap.get(e.forallE.type),
            },
          };
        } else if ("letE" in e) {
          mapped = {
            letE: {
              body: exprMap.get(e.letE.body),
              name: stripBinderNames ? 0 : mapName(e.letE.name),
              nondep: e.letE.nondep,
              type: exprMap.get(e.letE.type),
              value: exprMap.get(e.letE.value),
            },
          };
        } else if ("natVal" in e) {
          referencedSymbols.add("Nat");
          mapped = { natVal: e.natVal };
        } else if ("strVal" in e) {
          referencedSymbols.add("Char.ofNat");
          referencedSymbols.add("String.ofList");
          mapped = { strVal: e.strVal };
        } else if ("proj" in e) {
          referencedSymbols.add(nameToString(e.proj.typeName));
          mapped = {
            proj: {
              idx: e.proj.idx,
              struct: exprMap.get(e.proj.struct),
              typeName: mapName(e.proj.typeName),
            },
          };
        } else if ("mdata" in e) {
          mapped = { mdata: { data: e.mdata.data, expr: exprMap.get(e.mdata.expr) } };
        } else {
          throw new Error("Unknown expr node " + JSON.stringify(e));
        }
        const newId = localExprs.length;
        localExprs.push(mapped);
        exprMap.set(oid, newId);
      }
    }
    return exprMap.get(rootId);
  }

  return { localNames, localLevels, localExprs, referencedSymbols, mapName, mapLevel, mapExpr };
}

function buildDepsMap(referencedSymbols, providesSet, symbolToKappa) {
  const deps = {};
  const missing = [];
  for (const sym of Array.from(referencedSymbols).sort()) {
    if (providesSet.has(sym)) continue;
    const k = symbolToKappa.get(sym);
    if (!k) {
      missing.push(sym);
    } else {
      deps[sym] = k;
    }
  }
  return { deps, missing };
}

export function buildStmtObject(body, providesSet, parsed, symbolToKappa) {
  const levelParamRename = new Map();
  const lps = body.levelParams || [];
  for (let i = 0; i < lps.length; i++) {
    levelParamRename.set(parsed.nameToString(lps[i]), i);
  }
  const norm = createLocalNormalizer(parsed, {
    stripBinderNames: true,
    levelParamRename,
  });
  const type = norm.mapExpr(body.type);
  const { deps: typeDeps, missing } = buildDepsMap(norm.referencedSymbols, providesSet, symbolToKappa);
  if (missing.length > 0) {
    throw new Error(`Unresolved type dependencies for ${parsed.nameToString(body.name)}: ${missing.join(", ")}`);
  }
  const stmtObj = {
    format: FORMAT_STMT,
    levelParamCount: lps.length,
    type,
    typeDeps,
    names: norm.localNames,
    levels: norm.localLevels,
    exprs: norm.localExprs,
  };
  return { stmtObj, ...hashObject(stmtObj) };
}

export function buildV2Block(block, parsed, symbolToKappa) {
  const providesSet = new Set(block.provides);

  if (block.kind === "thm") {
    const b = block.items[0].thm;
    const stmt = buildStmtObject(b, providesSet, parsed, symbolToKappa);

    const pNorm = createLocalNormalizer(parsed, { stripBinderNames: true });
    const name = pNorm.mapName(b.name);
    const levelParams = (b.levelParams || []).map(pNorm.mapName);
    const all = (b.all || [b.name]).map(pNorm.mapName);
    const value = pNorm.mapExpr(b.value);
    const { deps: proofDeps, missing } = buildDepsMap(pNorm.referencedSymbols, providesSet, symbolToKappa);
    if (missing.length > 0) {
      throw new Error(`Unresolved proof dependencies for ${block.primary}: ${missing.join(", ")}`);
    }
    const declObj = {
      format: FORMAT_DECL,
      kind: "thm",
      primary: block.primary,
      provides: block.provides,
      name,
      all,
      levelParams,
      statementKappa: stmt.kappa,
      proofDeps,
      names: pNorm.localNames,
      levels: pNorm.localLevels,
      exprs: pNorm.localExprs,
      value,
    };
    const declHashed = hashObject(declObj);
    for (const sym of block.provides) symbolToKappa.set(sym, declHashed.kappa);
    return {
      decl: { ...declHashed, obj: declObj, primary: block.primary, provides: block.provides, kind: "thm", statementKappa: stmt.kappa },
      stmt: { ...stmt, obj: stmt.stmtObj, primary: block.primary, kind: "thm" },
    };
  }

  const norm = createLocalNormalizer(parsed, { stripBinderNames: true });
  const payload = block.items.map((item) => {
    const kind = Object.keys(item)[0];
    const b = item[kind];
    if (kind === "quot") {
      return {
        quot: {
          kind: b.kind,
          levelParams: b.levelParams.map(norm.mapName),
          name: norm.mapName(b.name),
          type: norm.mapExpr(b.type),
        },
      };
    }
    if (kind === "axiom") {
      return {
        axiom: {
          isUnsafe: b.isUnsafe,
          levelParams: b.levelParams.map(norm.mapName),
          name: norm.mapName(b.name),
          type: norm.mapExpr(b.type),
        },
      };
    }
    if (kind === "def") {
      return {
        def: {
          all: b.all.map(norm.mapName),
          hints: b.hints,
          levelParams: b.levelParams.map(norm.mapName),
          name: norm.mapName(b.name),
          safety: b.safety,
          type: norm.mapExpr(b.type),
          value: norm.mapExpr(b.value),
        },
      };
    }
    if (kind === "opaque") {
      return {
        opaque: {
          all: b.all.map(norm.mapName),
          isUnsafe: b.isUnsafe,
          levelParams: b.levelParams.map(norm.mapName),
          name: norm.mapName(b.name),
          type: norm.mapExpr(b.type),
          value: norm.mapExpr(b.value),
        },
      };
    }
    if (kind === "inductive") {
      return {
        inductive: {
          ctors: b.ctors.map((c) => ({
            cidx: c.cidx,
            induct: norm.mapName(c.induct),
            isUnsafe: c.isUnsafe,
            levelParams: c.levelParams.map(norm.mapName),
            name: norm.mapName(c.name),
            numFields: c.numFields,
            numParams: c.numParams,
            type: norm.mapExpr(c.type),
          })),
          recs: b.recs.map((r) => ({
            all: r.all.map(norm.mapName),
            isUnsafe: r.isUnsafe,
            k: r.k,
            levelParams: r.levelParams.map(norm.mapName),
            name: norm.mapName(r.name),
            numIndices: r.numIndices,
            numMinors: r.numMinors,
            numMotives: r.numMotives,
            numParams: r.numParams,
            rules: r.rules.map((rl) => ({
              ctor: norm.mapName(rl.ctor),
              nfields: rl.nfields,
              rhs: norm.mapExpr(rl.rhs),
            })),
            type: norm.mapExpr(r.type),
          })),
          types: b.types.map((t) => ({
            all: t.all.map(norm.mapName),
            ctors: t.ctors.map(norm.mapName),
            isNested: t.isNested,
            isRec: t.isRec,
            isReflexive: t.isReflexive,
            isUnsafe: t.isUnsafe,
            levelParams: t.levelParams.map(norm.mapName),
            name: norm.mapName(t.name),
            numIndices: t.numIndices,
            numNested: t.numNested,
            numParams: t.numParams,
            type: norm.mapExpr(t.type),
          })),
        },
      };
    }
    throw new Error("Unsupported decl kind: " + kind);
  });

  if (block.kind === "quot_group") {
    norm.referencedSymbols.add("Eq");
  }

  const { deps, missing } = buildDepsMap(norm.referencedSymbols, providesSet, symbolToKappa);
  if (missing.length > 0) {
    throw new Error(`Unresolved dependencies for ${block.primary}: ${missing.join(", ")}`);
  }

  let statementKappa = null;
  if (block.kind === "def" || block.kind === "axiom" || block.kind === "opaque") {
    const b = block.items[0][block.kind];
    statementKappa = buildStmtObject(b, providesSet, parsed, symbolToKappa).kappa;
  }

  const declObj = {
    format: FORMAT_DECL,
    kind: block.kind,
    primary: block.primary,
    provides: block.provides,
    ...(statementKappa ? { statementKappa } : {}),
    deps,
    names: norm.localNames,
    levels: norm.localLevels,
    exprs: norm.localExprs,
    payload,
  };
  const declHashed = hashObject(declObj);
  for (const sym of block.provides) symbolToKappa.set(sym, declHashed.kappa);
  return {
    decl: { ...declHashed, obj: declObj, primary: block.primary, provides: block.provides, kind: block.kind, statementKappa },
    stmt: null,
  };
}

export function reassembleV2ToNdjson(rootKappa, objectsByKappa, metaOverride = null) {
  const roots = Array.isArray(rootKappa) ? rootKappa : [rootKappa];
  const visited = new Set();
  const ordered = [];

  const stack = roots.map((r) => [r, false]).reverse();
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const k = top[0];
    if (visited.has(k)) {
      stack.pop();
      continue;
    }
    const obj = objectsByKappa.get(k);
    if (!obj) throw new Error("Missing object in closure: " + k);
    if (obj.format !== FORMAT_DECL) {
      throw new Error(`Expected ${FORMAT_DECL} for ${k}, got ${obj.format}`);
    }
    if (!top[1]) {
      top[1] = true;
      const depKappas = [];
      if (obj.kind === "thm") {
        const stmt = objectsByKappa.get(obj.statementKappa);
        if (!stmt || stmt.format !== FORMAT_STMT) {
          throw new Error(`Missing or invalid statement object ${obj.statementKappa} for ${k}`);
        }
        for (const sym of Object.keys(stmt.typeDeps).sort()) depKappas.push(stmt.typeDeps[sym]);
        for (const sym of Object.keys(obj.proofDeps).sort()) depKappas.push(obj.proofDeps[sym]);
      } else {
        for (const sym of Object.keys(obj.deps).sort()) depKappas.push(obj.deps[sym]);
      }
      for (let i = depKappas.length - 1; i >= 0; i--) {
        if (!visited.has(depKappas[i])) stack.push([depKappas[i], false]);
      }
    } else {
      stack.pop();
      if (!visited.has(k)) {
        visited.add(k);
        ordered.push(obj);
      }
    }
  }

  const lines = [];
  lines.push(JSON.stringify({
    meta: metaOverride || {
      exporter: { name: "lean4export", version: "3.1.0" },
      format: { version: "3.1.0" },
      lean: { githash: "f054605aea4b840552cca2e725580bffd1e1b704", version: "4.32.1" },
    },
  }));

  const globalNames = new Map();
  let nextNameId = 1;
  const globalLevels = new Map();
  let nextLevelId = 1;
  const globalExprs = new Map();
  let nextExprId = 0;

  function internName(key, node) {
    let id = globalNames.get(key);
    if (id !== undefined) return id;
    id = nextNameId++;
    globalNames.set(key, id);
    lines.push(JSON.stringify({ in: id, ...node }));
    return id;
  }

  function internLevel(key, node) {
    let id = globalLevels.get(key);
    if (id !== undefined) return id;
    id = nextLevelId++;
    globalLevels.set(key, id);
    lines.push(JSON.stringify({ il: id, ...node }));
    return id;
  }

  function internExpr(key, node) {
    let id = globalExprs.get(key);
    if (id !== undefined) return id;
    id = nextExprId++;
    globalExprs.set(key, id);
    lines.push(JSON.stringify({ ie: id, ...node }));
    return id;
  }

  function internTables(tbl, levelParamGlobalIds = null) {
    const localNameMap = new Map([[0, 0]]);
    for (let i = 0; i < tbl.names.length; i++) {
      const n = tbl.names[i];
      let gid;
      if (n.str) {
        const pre = localNameMap.get(n.str.pre);
        gid = internName("s:" + pre + ":" + n.str.str, { str: { pre, str: n.str.str } });
      } else {
        const pre = localNameMap.get(n.num.pre);
        gid = internName("n:" + pre + ":" + n.num.i, { num: { i: n.num.i, pre } });
      }
      localNameMap.set(i + 1, gid);
    }

    const localLevelMap = new Map([[0, 0]]);
    for (let i = 0; i < tbl.levels.length; i++) {
      const l = tbl.levels[i];
      let gid;
      if ("succ" in l) {
        const s = localLevelMap.get(l.succ);
        gid = internLevel("s:" + s, { succ: s });
      } else if ("max" in l) {
        const a = localLevelMap.get(l.max[0]);
        const b = localLevelMap.get(l.max[1]);
        gid = internLevel("m:" + a + ":" + b, { max: [a, b] });
      } else if ("imax" in l) {
        const a = localLevelMap.get(l.imax[0]);
        const b = localLevelMap.get(l.imax[1]);
        gid = internLevel("i:" + a + ":" + b, { imax: [a, b] });
      } else if ("paramIdx" in l) {
        if (!levelParamGlobalIds || l.paramIdx >= levelParamGlobalIds.length) {
          throw new Error("Missing levelParamGlobalIds for paramIdx " + l.paramIdx);
        }
        const p = levelParamGlobalIds[l.paramIdx];
        gid = internLevel("p:" + p, { param: p });
      } else {
        const p = localNameMap.get(l.param);
        gid = internLevel("p:" + p, { param: p });
      }
      localLevelMap.set(i + 1, gid);
    }

    const localExprMap = new Map();
    for (let i = 0; i < tbl.exprs.length; i++) {
      const e = tbl.exprs[i];
      let gid;
      if ("bvar" in e) {
        gid = internExpr("bv:" + e.bvar, { bvar: e.bvar });
      } else if ("sort" in e) {
        const u = localLevelMap.get(e.sort);
        gid = internExpr("so:" + u, { sort: u });
      } else if ("const" in e) {
        const nm = localNameMap.get(e.const.name);
        const us = e.const.us.map((u) => localLevelMap.get(u));
        gid = internExpr("c:" + nm + ":" + us.join(","), { const: { name: nm, us } });
      } else if ("app" in e) {
        const fn = localExprMap.get(e.app.fn);
        const arg = localExprMap.get(e.app.arg);
        gid = internExpr("a:" + fn + ":" + arg, { app: { arg, fn } });
      } else if ("lam" in e) {
        const nm = localNameMap.get(e.lam.name);
        const ty = localExprMap.get(e.lam.type);
        const bo = localExprMap.get(e.lam.body);
        gid = internExpr("l:" + nm + ":" + ty + ":" + bo + ":" + e.lam.binderInfo, {
          lam: { binderInfo: e.lam.binderInfo, body: bo, name: nm, type: ty },
        });
      } else if ("forallE" in e) {
        const nm = localNameMap.get(e.forallE.name);
        const ty = localExprMap.get(e.forallE.type);
        const bo = localExprMap.get(e.forallE.body);
        gid = internExpr("f:" + nm + ":" + ty + ":" + bo + ":" + e.forallE.binderInfo, {
          forallE: { binderInfo: e.forallE.binderInfo, body: bo, name: nm, type: ty },
        });
      } else if ("letE" in e) {
        const nm = localNameMap.get(e.letE.name);
        const ty = localExprMap.get(e.letE.type);
        const va = localExprMap.get(e.letE.value);
        const bo = localExprMap.get(e.letE.body);
        gid = internExpr("le:" + nm + ":" + ty + ":" + va + ":" + bo + ":" + e.letE.nondep, {
          letE: { body: bo, name: nm, nondep: e.letE.nondep, type: ty, value: va },
        });
      } else if ("natVal" in e) {
        gid = internExpr("nv:" + e.natVal, { natVal: e.natVal });
      } else if ("strVal" in e) {
        gid = internExpr("sv:" + JSON.stringify(e.strVal), { strVal: e.strVal });
      } else if ("proj" in e) {
        const tn = localNameMap.get(e.proj.typeName);
        const st = localExprMap.get(e.proj.struct);
        gid = internExpr("p:" + tn + ":" + e.proj.idx + ":" + st, {
          proj: { idx: e.proj.idx, struct: st, typeName: tn },
        });
      } else if ("mdata" in e) {
        const ex = localExprMap.get(e.mdata.expr);
        gid = internExpr("md:" + ex + ":" + canonicalJson(e.mdata.data), {
          mdata: { data: e.mdata.data, expr: ex },
        });
      } else {
        throw new Error("Unknown expr in reassemble: " + JSON.stringify(e));
      }
      localExprMap.set(i, gid);
    }
    return { rn: (id) => localNameMap.get(id), re: (id) => localExprMap.get(id) };
  }

  for (const obj of ordered) {
    if (obj.kind === "thm") {
      const stmt = objectsByKappa.get(obj.statementKappa);
      const pMap = internTables(obj);
      const lpGlobalIds = obj.levelParams.map(pMap.rn);
      for (const lpGid of lpGlobalIds) {
        internLevel("p:" + lpGid, { param: lpGid });
      }
      const sMap = internTables(stmt, lpGlobalIds);
      lines.push(JSON.stringify({
        thm: {
          all: obj.all.map(pMap.rn),
          levelParams: lpGlobalIds,
          name: pMap.rn(obj.name),
          type: sMap.re(stmt.type),
          value: pMap.re(obj.value),
        },
      }));
      continue;
    }

    const { rn, re } = internTables(obj);
    for (const item of obj.payload) {
      const kind = Object.keys(item)[0];
      const b = item[kind];
      if (kind === "quot") {
        lines.push(JSON.stringify({ quot: { kind: b.kind, levelParams: b.levelParams.map(rn), name: rn(b.name), type: re(b.type) } }));
      } else if (kind === "axiom") {
        lines.push(JSON.stringify({ axiom: { isUnsafe: b.isUnsafe, levelParams: b.levelParams.map(rn), name: rn(b.name), type: re(b.type) } }));
      } else if (kind === "def") {
        lines.push(JSON.stringify({ def: { all: b.all.map(rn), hints: b.hints, levelParams: b.levelParams.map(rn), name: rn(b.name), safety: b.safety, type: re(b.type), value: re(b.value) } }));
      } else if (kind === "opaque") {
        lines.push(JSON.stringify({ opaque: { all: b.all.map(rn), isUnsafe: b.isUnsafe, levelParams: b.levelParams.map(rn), name: rn(b.name), type: re(b.type), value: re(b.value) } }));
      } else if (kind === "inductive") {
        lines.push(JSON.stringify({
          inductive: {
            ctors: b.ctors.map((c) => ({ cidx: c.cidx, induct: rn(c.induct), isUnsafe: c.isUnsafe, levelParams: c.levelParams.map(rn), name: rn(c.name), numFields: c.numFields, numParams: c.numParams, type: re(c.type) })),
            recs: b.recs.map((r) => ({ all: r.all.map(rn), isUnsafe: r.isUnsafe, k: r.k, levelParams: r.levelParams.map(rn), name: rn(r.name), numIndices: r.numIndices, numMinors: r.numMinors, numMotives: r.numMotives, numParams: r.numParams, rules: r.rules.map((rl) => ({ ctor: rn(rl.ctor), nfields: rl.nfields, rhs: re(rl.rhs) })), type: re(r.type) })),
            types: b.types.map((t) => ({ all: t.all.map(rn), ctors: t.ctors.map(rn), isNested: t.isNested, isRec: t.isRec, isReflexive: t.isReflexive, isUnsafe: t.isUnsafe, levelParams: t.levelParams.map(rn), name: rn(t.name), numIndices: t.numIndices, numNested: t.numNested, numParams: t.numParams, type: re(t.type) })),
          },
        }));
      }
    }
  }

  return { ndjson: lines.join("\n") + "\n", lineCount: lines.length, declBlockCount: ordered.length };
}
