// wasm_v21_test.mjs
// Step 2.1 (linear memory byte array + bounds-checked reads) Node.js untrusted translator,
// real WebAssembly.instantiate execution, and 21,000-case test generator for the LexLean-proved checker.

import fs from "node:fs";
import { performance } from "node:perf_hooks";
import os from "node:os";
import path from "node:path";
const ORACLE_DIR = process.env.WASM_ORACLE_DIR || path.join(os.tmpdir(), "uor-wasm-oracle");

const U32_LIMIT = 4294967296;
const U32_MAX = 4294967295;

function makeRng(seed) {
  let s = seed >>> 0;
  if (s === 0) s = 0x9e3779b9;
  return () => {
    s = (s ^ ((s << 13) >>> 0)) >>> 0;
    s = (s ^ (s >>> 17)) >>> 0;
    s = (s ^ ((s << 5) >>> 0)) >>> 0;
    return s >>> 0;
  };
}

// --- AST constructors ---
const E = {
  u32: (n) => ({ tag: "constU32", n: n >>> 0 }),
  bool: (b) => ({ tag: "constBool", b: !!b }),
  v: (idx) => ({ tag: "var", idx }),
  letE: (rhs, body) => ({ tag: "letE", rhs, body }),
  ifE: (cond, thn, els) => ({ tag: "ifE", cond, thn, els }),
  notE: (e) => ({ tag: "notE", e }),
  bin: (op, lhs, rhs) => ({ tag: "binE", op, lhs, rhs }),
  memLen: () => ({ tag: "memLen" }),
  loadByte: (idx) => ({ tag: "loadByte", idx }),
};

function maxLetDepth(e) {
  switch (e.tag) {
    case "constU32": case "constBool": case "var": case "memLen": return 0;
    case "letE": return Math.max(maxLetDepth(e.rhs), 1 + maxLetDepth(e.body));
    case "ifE": return Math.max(maxLetDepth(e.cond), maxLetDepth(e.thn), maxLetDepth(e.els));
    case "notE": return maxLetDepth(e.e);
    case "binE": return Math.max(maxLetDepth(e.lhs), maxLetDepth(e.rhs));
    case "loadByte": return maxLetDepth(e.idx);
  }
}

// --- Wasm instruction constructors & binary encoder ---
const I = {
  unreachable: () => ({ op: "unreachable" }),
  nop: () => ({ op: "nop" }),
  drop: () => ({ op: "drop" }),
  localGet: (idx) => ({ op: "localGet", idx }),
  localSet: (idx) => ({ op: "localSet", idx }),
  i32Const: (n) => ({ op: "i32Const", n: n >>> 0 }),
  i32Eqz: () => ({ op: "i32Eqz" }),
  i32Eq: () => ({ op: "i32Eq" }),
  i32Ne: () => ({ op: "i32Ne" }),
  i32LtU: () => ({ op: "i32LtU" }),
  i32GtU: () => ({ op: "i32GtU" }),
  i32LeU: () => ({ op: "i32LeU" }),
  i32GeU: () => ({ op: "i32GeU" }),
  i32Add: () => ({ op: "i32Add" }),
  i32Sub: () => ({ op: "i32Sub" }),
  i32Mul: () => ({ op: "i32Mul" }),
  i32DivU: () => ({ op: "i32DivU" }),
  i32RemU: () => ({ op: "i32RemU" }),
  i32And: () => ({ op: "i32And" }),
  i32Or: () => ({ op: "i32Or" }),
  ifI32: (thn, els) => ({ op: "ifI32", thn, els }),
  ifVoid: (thn) => ({ op: "ifVoid", thn }),
  i32Load8U: () => ({ op: "i32Load8U" }),
};

function encodeULEB128(n) {
  const out = [];
  let v = n;
  do {
    let b = v % 128;
    v = Math.floor(v / 128);
    if (v > 0) b |= 128;
    out.push(b);
  } while (v > 0);
  return out;
}

function encodeI32Const(n) {
  const u = n >>> 0;
  const b0 = 0x80 | (u & 0x7f);
  const b1 = 0x80 | ((u >>> 7) & 0x7f);
  const b2 = 0x80 | ((u >>> 14) & 0x7f);
  const b3 = 0x80 | ((u >>> 21) & 0x7f);
  const top = (u >>> 28) & 0x0f;
  const b4 = top >= 8 ? (0x70 | top) : top;
  return [b0, b1, b2, b3, b4];
}

function encodeInstr(ins) {
  switch (ins.op) {
    case "unreachable": return [0];
    case "nop": return [1];
    case "drop": return [26];
    case "localGet": return [32, ...encodeULEB128(ins.idx)];
    case "localSet": return [33, ...encodeULEB128(ins.idx)];
    case "i32Const": return [65, ...encodeI32Const(ins.n)];
    case "i32Eqz": return [69];
    case "i32Eq": return [70];
    case "i32Ne": return [71];
    case "i32LtU": return [73];
    case "i32GtU": return [75];
    case "i32LeU": return [77];
    case "i32GeU": return [79];
    case "i32Add": return [106];
    case "i32Sub": return [107];
    case "i32Mul": return [108];
    case "i32DivU": return [110];
    case "i32RemU": return [112];
    case "i32And": return [113];
    case "i32Or": return [114];
    case "ifI32": return [4, 127, ...encodeInstrs(ins.thn), 5, ...encodeInstrs(ins.els), 11];
    case "ifVoid": return [4, 64, ...encodeInstrs(ins.thn), 11];
    case "i32Load8U": return [45, 0, 0];
  }
}

function encodeInstrs(is) {
  const out = [];
  for (const ins of is) out.push(...encodeInstr(ins));
  return out;
}

function encodeSection(secId, payload) {
  return [secId, ...encodeULEB128(payload.length), ...payload];
}

function encodeModule(m) {
  const wp = 1 + m.numParams;
  const typePay = [1, 96, ...encodeULEB128(wp), ...Array(wp).fill(127), 1, 127];
  const funcPay = [1, 0];
  const memPay = [1, 0, ...encodeULEB128(m.memPages)];
  const expPay = [2, 1, 102, 0, 0, 3, 109, 101, 109, 2, 0];
  const localsEnc = m.numExtraLocals === 0 ? [0] : [1, ...encodeULEB128(m.numExtraLocals), 127];
  const funcBody = [...localsEnc, ...encodeInstrs(m.body), 11];
  const codePay = [1, ...encodeULEB128(funcBody.length), ...funcBody];
  return new Uint8Array([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...encodeSection(1, typePay),
    ...encodeSection(3, funcPay),
    ...encodeSection(5, memPay),
    ...encodeSection(7, expPay),
    ...encodeSection(10, codePay),
  ]);
}

// --- Untrusted translator (plain + optimised) ---
function compileExpr(e, envLen, letLimit, scratchBase, opt) {
  const maxLocalRef = { val: letLimit };
  function touch(t) { if (t + 1 > maxLocalRef.val) maxLocalRef.val = t + 1; }

  function go(expr, envL, sBase) {
    // Simple peephole optimizations when opt=true
    if (opt) {
      if (expr.tag === "notE" && expr.e.tag === "notE") {
        const sub = go(expr.e.e, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cDoubleNot", c: sub.cert } };
      }
      if (expr.tag === "binE" && expr.op === "checkedAdd" && expr.rhs.tag === "constU32" && expr.rhs.n === 0) {
        const sub = go(expr.lhs, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cAddZeroRight", c: sub.cert } };
      }
      if (expr.tag === "binE" && expr.op === "checkedAdd" && expr.lhs.tag === "constU32" && expr.lhs.n === 0) {
        const sub = go(expr.rhs, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cAddZeroLeft", c: sub.cert } };
      }
      if (expr.tag === "binE" && expr.op === "checkedSub" && expr.rhs.tag === "constU32" && expr.rhs.n === 0) {
        const sub = go(expr.lhs, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cSubZero", c: sub.cert } };
      }
      if (expr.tag === "binE" && expr.op === "checkedMul" && expr.rhs.tag === "constU32" && expr.rhs.n === 1) {
        const sub = go(expr.lhs, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cMulOneRight", c: sub.cert } };
      }
      if (expr.tag === "ifE" && expr.cond.tag === "constBool") {
        if (expr.cond.b) {
          const sub = go(expr.thn, envL, sBase);
          return { instrs: sub.instrs, cert: { tag: "cIfConstTrue", c: sub.cert } };
        } else {
          const sub = go(expr.els, envL, sBase);
          return { instrs: sub.instrs, cert: { tag: "cIfConstFalse", c: sub.cert } };
        }
      }
    }

    switch (expr.tag) {
      case "constU32":
        return { instrs: [I.i32Const(expr.n)], cert: { tag: "cConstU32" } };
      case "constBool":
        return { instrs: [I.i32Const(expr.b ? 1 : 0)], cert: { tag: "cConstBool" } };
      case "var":
        return { instrs: [I.localGet(expr.idx + 1)], cert: { tag: "cVar" } };
      case "memLen":
        return { instrs: [I.localGet(0)], cert: { tag: "cMemLen" } };
      case "loadByte": {
        const t1 = sBase;
        touch(t1);
        const sub = go(expr.idx, envL, sBase);
        return {
          instrs: [
            ...sub.instrs,
            I.localSet(t1),
            I.localGet(t1),
            I.localGet(0),
            I.i32GeU(),
            I.ifVoid([I.unreachable()]),
            I.localGet(t1),
            I.i32Load8U(),
          ],
          cert: { tag: "cLoadByte", t1, c: sub.cert },
        };
      }
      case "letE": {
        const r = go(expr.rhs, envL, sBase);
        const b = go(expr.body, envL + 1, sBase);
        return {
          instrs: [...r.instrs, I.localSet(envL + 1), ...b.instrs],
          cert: { tag: "cLet", cR: r.cert, cB: b.cert },
        };
      }
      case "ifE": {
        const c = go(expr.cond, envL, sBase);
        const t = go(expr.thn, envL, sBase);
        const el = go(expr.els, envL, sBase);
        return {
          instrs: [...c.instrs, I.ifI32(t.instrs, el.instrs)],
          cert: { tag: "cIf", cC: c.cert, cT: t.cert, cE: el.cert },
        };
      }
      case "notE": {
        const s = go(expr.e, envL, sBase);
        return { instrs: [...s.instrs, I.i32Eqz()], cert: { tag: "cNot", c: s.cert } };
      }
      case "binE": {
        if (expr.op === "checkedAdd") {
          const t1 = sBase, t2 = sBase + 1, t3 = sBase + 2;
          touch(t3);
          const l = go(expr.lhs, envL, sBase);
          const r = go(expr.rhs, envL, t1 + 1);
          return {
            instrs: [
              ...l.instrs, I.localSet(t1),
              ...r.instrs, I.localSet(t2),
              I.localGet(t1), I.localGet(t2), I.i32Add(), I.localSet(t3),
              I.localGet(t3), I.localGet(t1), I.i32LtU(), I.ifVoid([I.unreachable()]),
              I.localGet(t3),
            ],
            cert: { tag: "cCheckedAdd", t1, t2, t3, cL: l.cert, cR: r.cert },
          };
        }
        if (expr.op === "checkedSub") {
          const t1 = sBase, t2 = sBase + 1;
          touch(t2);
          const l = go(expr.lhs, envL, sBase);
          const r = go(expr.rhs, envL, t1 + 1);
          return {
            instrs: [
              ...l.instrs, I.localSet(t1),
              ...r.instrs, I.localSet(t2),
              I.localGet(t1), I.localGet(t2), I.i32LtU(), I.ifVoid([I.unreachable()]),
              I.localGet(t1), I.localGet(t2), I.i32Sub(),
            ],
            cert: { tag: "cCheckedSub", t1, t2, cL: l.cert, cR: r.cert },
          };
        }
        if (expr.op === "checkedMul") {
          const t1 = sBase, t2 = sBase + 1;
          touch(t2);
          const l = go(expr.lhs, envL, sBase);
          const r = go(expr.rhs, envL, t1 + 1);
          return {
            instrs: [
              ...l.instrs, I.localSet(t1),
              ...r.instrs, I.localSet(t2),
              I.localGet(t1),
              I.ifVoid([
                I.i32Const(U32_MAX), I.localGet(t1), I.i32DivU(),
                I.localGet(t2), I.i32LtU(),
                I.ifVoid([I.unreachable()]),
              ]),
              I.localGet(t1), I.localGet(t2), I.i32Mul(),
            ],
            cert: { tag: "cCheckedMul", t1, t2, cL: l.cert, cR: r.cert },
          };
        }
        const l = go(expr.lhs, envL, sBase);
        const r = go(expr.rhs, envL, sBase);
        const opMap = {
          checkedDiv: I.i32DivU(),
          checkedRem: I.i32RemU(),
          eqU32: I.i32Eq(),
          neU32: I.i32Ne(),
          ltU32: I.i32LtU(),
          leU32: I.i32LeU(),
          gtU32: I.i32GtU(),
          geU32: I.i32GeU(),
          andBool: I.i32And(),
          orBool: I.i32Or(),
        };
        return {
          instrs: [...l.instrs, ...r.instrs, opMap[expr.op]],
          cert: { tag: "cSimpleBin", cL: l.cert, cR: r.cert },
        };
      }
    }
  }

  const res = go(e, envLen, scratchBase);
  return { instrs: res.instrs, cert: res.cert, totalLocals: maxLocalRef.val };
}

function compileFunc(fn, opt = false, memPages = 1) {
  const numParams = fn.paramTypes.length;
  const letLimit = 1 + numParams + maxLetDepth(fn.body);
  const { instrs, cert, totalLocals } = compileExpr(fn.body, numParams, letLimit, letLimit, opt);
  const numExtraLocals = totalLocals - (1 + numParams);
  const mod = { numParams, numExtraLocals, memPages, body: instrs };
  return { mod, cert, bytes: encodeModule(mod) };
}

// --- Serializers matching Lean runner ---
function serExpr(e) {
  switch (e.tag) {
    case "constU32": return "U " + e.n;
    case "constBool": return "B " + (e.b ? "1" : "0");
    case "var": return "V " + e.idx;
    case "memLen": return "ML";
    case "loadByte": return "LB " + serExpr(e.idx);
    case "letE": return "L " + serExpr(e.rhs) + " " + serExpr(e.body);
    case "ifE": return "I " + serExpr(e.cond) + " " + serExpr(e.thn) + " " + serExpr(e.els);
    case "notE": return "N " + serExpr(e.e);
    case "binE": return "O " + e.op + " " + serExpr(e.lhs) + " " + serExpr(e.rhs);
  }
}

function serFunc(fn) {
  const pts = fn.paramTypes.map(t => t === "u32" ? "u" : "b").join(" ");
  const rt = fn.retType === "u32" ? "u" : "b";
  return fn.paramTypes.length + (pts ? " " + pts : "") + " " + rt + " " + serExpr(fn.body);
}

function serCert(c) {
  switch (c.tag) {
    case "cConstU32": return "CU";
    case "cConstBool": return "CB";
    case "cVar": return "CV";
    case "cMemLen": return "CML";
    case "cLoadByte": return "CLB " + c.t1 + " " + serCert(c.c);
    case "cLet": return "CL " + serCert(c.cR) + " " + serCert(c.cB);
    case "cIf": return "CI " + serCert(c.cC) + " " + serCert(c.cT) + " " + serCert(c.cE);
    case "cNot": return "CN " + serCert(c.c);
    case "cSimpleBin": return "CS " + serCert(c.cL) + " " + serCert(c.cR);
    case "cCheckedAdd": return "CA " + c.t1 + " " + c.t2 + " " + c.t3 + " " + serCert(c.cL) + " " + serCert(c.cR);
    case "cCheckedSub": return "CD " + c.t1 + " " + c.t2 + " " + serCert(c.cL) + " " + serCert(c.cR);
    case "cCheckedMul": return "CM " + c.t1 + " " + c.t2 + " " + serCert(c.cL) + " " + serCert(c.cR);
    case "cAddZeroRight": return "AZR " + serCert(c.c);
    case "cAddZeroLeft": return "AZL " + serCert(c.c);
    case "cSubZero": return "SZ " + serCert(c.c);
    case "cMulOneRight": return "MOR " + serCert(c.c);
    case "cIfConstTrue": return "ICT " + serCert(c.c);
    case "cIfConstFalse": return "ICF " + serCert(c.c);
    case "cDoubleNot": return "DN " + serCert(c.c);
  }
}

function toHex(u8) {
  let s = "";
  for (let i = 0; i < u8.length; i++) s += u8[i].toString(16).padStart(2, "0");
  return s;
}

// --- Real Node WebAssembly execution ---
function runWasmSync(bytes, memBytes, args) {
  const mod = new WebAssembly.Module(bytes);
  const inst = new WebAssembly.Instance(mod);
  const view = new Uint8Array(inst.exports.mem.buffer);
  view.set(memBytes, 0);
  try {
    const res = inst.exports.f(memBytes.length, ...args);
    return "V:" + (res >>> 0);
  } catch (e) {
    if (e instanceof WebAssembly.RuntimeError) return "T";
    throw e;
  }
}

// --- Random Step 2.1 program generator (heavily using memLen + loadByte) ---
function genU32(rng, envTypes, depth, forceMem) {
  const u32Vars = [];
  for (let i = 0; i < envTypes.length; i++) if (envTypes[i] === "u32") u32Vars.push(i);

  if (depth <= 0) {
    const pick = rng() % 5;
    if (pick === 0) return E.memLen();
    if (pick === 1 && u32Vars.length > 0) return E.v(u32Vars[rng() % u32Vars.length]);
    const pool = [0, 1, 2, 3, 7, 15, 64, 255, 65535, U32_MAX];
    return E.u32(pool[rng() % pool.length]);
  }

  if (forceMem) {
    const subPick = rng() % 3;
    if (subPick === 0) {
      return E.loadByte(genU32(rng, envTypes, depth - 1, false));
    } else if (subPick === 1) {
      return E.bin("checkedAdd",
        E.loadByte(genU32(rng, envTypes, depth - 1, false)),
        E.loadByte(genU32(rng, envTypes, depth - 1, false)));
    } else {
      return E.ifE(
        E.bin("ltU32", genU32(rng, envTypes, 0, false), E.memLen()),
        E.loadByte(genU32(rng, envTypes, depth - 1, false)),
        E.memLen()
      );
    }
  }

  const k = rng() % 10;
  if (k <= 2) return E.loadByte(genU32(rng, envTypes, depth - 1, false));
  if (k === 3) return E.memLen();
  if (k === 4) {
    const rhs = genU32(rng, envTypes, depth - 1, false);
    const body = genU32(rng, [...envTypes, "u32"], depth - 1, false);
    return E.letE(rhs, body);
  }
  if (k === 5) {
    return E.ifE(
      genBool(rng, envTypes, depth - 1),
      genU32(rng, envTypes, depth - 1, false),
      genU32(rng, envTypes, depth - 1, false)
    );
  }
  const ops = ["checkedAdd", "checkedSub", "checkedMul", "checkedDiv", "checkedRem"];
  const op = ops[rng() % ops.length];
  return E.bin(op, genU32(rng, envTypes, depth - 1, false), genU32(rng, envTypes, depth - 1, false));
}

function genBool(rng, envTypes, depth) {
  if (depth <= 0) {
    return E.bool((rng() & 1) === 1);
  }
  const k = rng() % 4;
  if (k === 0) return E.notE(genBool(rng, envTypes, depth - 1));
  if (k === 1) {
    const ops = ["andBool", "orBool"];
    return E.bin(ops[rng() % 2], genBool(rng, envTypes, depth - 1), genBool(rng, envTypes, depth - 1));
  }
  const cmp = ["eqU32", "neU32", "ltU32", "leU32", "gtU32", "geU32"];
  return E.bin(cmp[rng() % cmp.length], genU32(rng, envTypes, depth - 1, false), genU32(rng, envTypes, depth - 1, false));
}

function genMem(rng) {
  const lens = [0, 1, 2, 4, 8, 16, 32, 64, 128];
  const len = lens[rng() % lens.length];
  const arr = new Uint8Array(len);
  for (let i = 0; i < len; i++) arr[i] = rng() & 0xff;
  return arr;
}

// --- Mutators for security attack suite ---
function stripLoadByteCheck(instrs) {
  // Replace [localSet t, localGet t, localGet 0, i32GeU, ifVoid [unreachable], localGet t, i32Load8U]
  // with just [i32Load8U] (unsafe unchecked load!)
  let changed = false;
  function walk(list) {
    const out = [];
    for (let i = 0; i < list.length; i++) {
      if (
        !changed && i + 6 < list.length &&
        list[i].op === "localSet" &&
        list[i + 1].op === "localGet" &&
        list[i + 2].op === "localGet" && list[i + 2].idx === 0 &&
        list[i + 3].op === "i32GeU" &&
        list[i + 4].op === "ifVoid" &&
        list[i + 5].op === "localGet" &&
        list[i + 6].op === "i32Load8U"
      ) {
        out.push(I.i32Load8U());
        i += 6;
        changed = true;
      } else if (list[i].op === "ifI32") {
        out.push(I.ifI32(walk(list[i].thn), walk(list[i].els)));
      } else if (list[i].op === "ifVoid") {
        out.push(I.ifVoid(walk(list[i].thn)));
      } else {
        out.push(list[i]);
      }
    }
    return out;
  }
  return { instrs: walk(instrs), changed };
}

function offByOneBoundsCheck(instrs) {
  // Change i32GeU -> i32GtU inside loadByte guard (allows reading mem[memLen]!)
  let changed = false;
  function walk(list) {
    return list.map((ins, i) => {
      if (!changed && ins.op === "i32GeU" && i > 0 && list[i - 1].op === "localGet" && list[i - 1].idx === 0) {
        changed = true;
        return I.i32GtU();
      }
      if (ins.op === "ifI32") return I.ifI32(walk(ins.thn), walk(ins.els));
      if (ins.op === "ifVoid") return I.ifVoid(walk(ins.thn));
      return ins;
    });
  }
  return { instrs: walk(instrs), changed };
}

function wrongBoundConst(instrs) {
  // Change localGet 0 -> i32Const 65536 inside loadByte guard
  let changed = false;
  function walk(list) {
    return list.map((ins, i) => {
      if (!changed && ins.op === "localGet" && ins.idx === 0 && i + 1 < list.length && list[i + 1].op === "i32GeU") {
        changed = true;
        return I.i32Const(65536);
      }
      if (ins.op === "ifI32") return I.ifI32(walk(ins.thn), walk(ins.els));
      if (ins.op === "ifVoid") return I.ifVoid(walk(ins.thn));
      return ins;
    });
  }
  return { instrs: walk(instrs), changed };
}

fs.mkdirSync(ORACLE_DIR, { recursive: true });
const rng = makeRng(0x20261230);

// 1. 10,000 random valid Step 2.1 programs executed in Node WebAssembly
const t0 = performance.now();
const randomLines = [];
let nodeVals = 0, nodeTraps = 0;
for (let i = 0; i < 10000; i++) {
  const numParams = 1 + (rng() % 3);
  const paramTypes = Array(numParams).fill("u32");
  const body = genU32(rng, paramTypes, 2, true);
  const fn = { paramTypes, retType: "u32", body };
  const opt = (i & 1) === 1;
  const { cert, bytes } = compileFunc(fn, opt, 1);
  const mem = genMem(rng);
  const args = [];
  for (let p = 0; p < numParams; p++) {
    const pick = rng() % 4;
    if (pick === 0 && mem.length > 0) args.push(rng() % mem.length);
    else if (pick === 1) args.push(mem.length); // exact OOB boundary!
    else if (pick === 2) args.push(rng() % 16);
    else args.push([0, 1, 65535, 65536, U32_MAX][rng() % 5]);
  }
  const actual = runWasmSync(bytes, mem, args);
  if (actual === "T") nodeTraps++; else nodeVals++;
  randomLines.push([
    serFunc(fn),
    serCert(cert),
    toHex(bytes),
    toHex(mem),
    args.join(","),
    actual,
  ].join("\t"));
}
fs.writeFileSync("" + ORACLE_DIR + "/v21_random_10k.txt", randomLines.join("\n") + "\n");
const t1 = performance.now();
console.log(`V21_NODE_RANDOM_10K: generated & executed 10000 cases (vals=${nodeVals}, traps=${nodeTraps}) in ${((t1 - t0) / 1000).toFixed(2)}s`);

// 2. 1,000 dedicated out-of-bounds runtime trap cases
const t2 = performance.now();
const oobLines = [];
let oobNodeTraps = 0, oobNodeNonTraps = 0;
for (let i = 0; i < 1000; i++) {
  const mem = genMem(rng);
  const mode = i % 5;
  let fn, args;
  if (mode === 0) {
    // loadByte(memLen) -> always OOB!
    fn = { paramTypes: [], retType: "u32", body: E.loadByte(E.memLen()) };
    args = [];
  } else if (mode === 1) {
    // loadByte(memLen + k) -> always OOB!
    const k = 1 + (rng() % 100);
    fn = { paramTypes: [], retType: "u32", body: E.loadByte(E.bin("checkedAdd", E.memLen(), E.u32(k))) };
    args = [];
  } else if (mode === 2) {
    // loadByte(var 0) with arg0 >= mem.length
    fn = { paramTypes: ["u32"], retType: "u32", body: E.loadByte(E.v(0)) };
    const deltas = [0, 1, 2, 100, 65535 - mem.length, 65536];
    const d = deltas[rng() % deltas.length];
    args = [(mem.length + Math.max(0, d)) >>> 0];
  } else if (mode === 3) {
    // loadByte(0xFFFFFFFF)
    fn = { paramTypes: [], retType: "u32", body: E.loadByte(E.u32(U32_MAX)) };
    args = [];
  } else {
    // Empty memory, loadByte(0)
    const emptyMem = new Uint8Array(0);
    fn = { paramTypes: ["u32"], retType: "u32", body: E.loadByte(E.v(0)) };
    args = [0];
    const { cert, bytes } = compileFunc(fn, false, 1);
    const actual = runWasmSync(bytes, emptyMem, args);
    if (actual === "T") oobNodeTraps++; else oobNodeNonTraps++;
    oobLines.push([serFunc(fn), serCert(cert), toHex(bytes), toHex(emptyMem), args.join(","), actual].join("\t"));
    continue;
  }
  const { cert, bytes } = compileFunc(fn, (i & 1) === 1, 1);
  const actual = runWasmSync(bytes, mem, args);
  if (actual === "T") oobNodeTraps++; else oobNodeNonTraps++;
  oobLines.push([serFunc(fn), serCert(cert), toHex(bytes), toHex(mem), args.join(","), actual].join("\t"));
}
fs.writeFileSync("" + ORACLE_DIR + "/v21_oob_traps_1k.txt", oobLines.join("\n") + "\n");
const t3 = performance.now();
console.log(`V21_NODE_OOB_TRAPS_1K: generated & executed 1000 OOB cases (traps=${oobNodeTraps}, nonTraps=${oobNodeNonTraps}) in ${((t3 - t2) / 1000).toFixed(2)}s`);

// 3. 10,000 security & bounds-check attack cases (5,000 valid + 5,000 altered/unsafe)
const t4 = performance.now();
const secLines = [];
for (let i = 0; i < 5000; i++) {
  const numParams = 1 + (rng() % 2);
  const paramTypes = Array(numParams).fill("u32");
  const body = E.loadByte(genU32(rng, paramTypes, 1, false));
  const fn = { paramTypes, retType: "u32", body };
  const { mod, cert, bytes } = compileFunc(fn, (i & 1) === 1, 1);
  // Valid case
  secLines.push([serFunc(fn), serCert(cert), toHex(bytes), "1", "valid"].join("\t"));

  // Altered/unsafe case (5 categories x 1,000 each)
  const cat = i % 5;
  let badBytes;
  let kind;
  if (cat === 0) {
    const m2 = stripLoadByteCheck(mod.body);
    badBytes = encodeModule({ ...mod, body: m2.instrs });
    kind = "stripped_bounds_check";
  } else if (cat === 1) {
    const m2 = offByOneBoundsCheck(mod.body);
    badBytes = encodeModule({ ...mod, body: m2.instrs });
    kind = "off_by_one_gt_u";
  } else if (cat === 2) {
    const m2 = wrongBoundConst(mod.body);
    badBytes = encodeModule({ ...mod, body: m2.instrs });
    kind = "wrong_bound_65536";
  } else if (cat === 3) {
    badBytes = encodeModule({ ...mod, memPages: 0 });
    kind = "zero_mem_pages";
  } else {
    badBytes = new Uint8Array(bytes);
    // Flip a byte in the code section (or non-memPages byte) so the module is genuinely invalid
    const sec5 = bytes.findIndex((_, idx) => bytes[idx] === 5 && bytes[idx+1] === 3 && bytes[idx+2] === 1 && bytes[idx+3] === 0 && bytes[idx+4] === 1);
    let pos = Math.min(badBytes.length - 1, 8 + (rng() % Math.max(1, badBytes.length - 8)));
    if (sec5 >= 0 && pos === sec5 + 4) pos = badBytes.length - 2;
    badBytes[pos] ^= (1 + (rng() % 255));
    kind = "byte_flip";
  }
  secLines.push([serFunc(fn), serCert(cert), toHex(badBytes), "0", kind].join("\t"));
}
fs.writeFileSync("" + ORACLE_DIR + "/v21_security_10k.txt", secLines.join("\n") + "\n");
const t5 = performance.now();
console.log(`V21_NODE_SECURITY_10K: generated 10000 cases (5000 valid + 5000 unsafe/altered) in ${((t5 - t4) / 1000).toFixed(2)}s`);
