// wasm_v22_test.mjs
// Step 2.2 (bounded loops with explicit fuel + linear memory byte arrays)
// Node.js untrusted translator, real WebAssembly.instantiate execution, and 21,000-case test generator.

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
  forLoop: (init, fuel, cond, step) => ({ tag: "forLoop", init, fuel, cond, step }),
};

function maxLetDepth(e) {
  switch (e.tag) {
    case "constU32": case "constBool": case "var": case "memLen": return 0;
    case "letE": return Math.max(maxLetDepth(e.rhs), 1 + maxLetDepth(e.body));
    case "ifE": return Math.max(maxLetDepth(e.cond), maxLetDepth(e.thn), maxLetDepth(e.els));
    case "notE": return maxLetDepth(e.e);
    case "binE": return Math.max(maxLetDepth(e.lhs), maxLetDepth(e.rhs));
    case "loadByte": return maxLetDepth(e.idx);
    case "forLoop": return Math.max(
      maxLetDepth(e.init),
      maxLetDepth(e.fuel),
      1 + maxLetDepth(e.cond),
      1 + maxLetDepth(e.step)
    );
  }
}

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
  blockVoid: (body) => ({ op: "blockVoid", body }),
  loopVoid: (body) => ({ op: "loopVoid", body }),
  br: (d) => ({ op: "br", d }),
  brIf: (d) => ({ op: "brIf", d }),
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
    case "blockVoid": return [2, 64, ...encodeInstrs(ins.body), 11];
    case "loopVoid": return [3, 64, ...encodeInstrs(ins.body), 11];
    case "br": return [12, ...encodeULEB128(ins.d)];
    case "brIf": return [13, ...encodeULEB128(ins.d)];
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

function compileExpr(e, envLen, letLimit, scratchBase, opt) {
  const maxLocalRef = { val: letLimit };
  function touch(t) { if (t + 1 > maxLocalRef.val) maxLocalRef.val = t + 1; }

  function go(expr, envL, sBase) {
    if (opt) {
      if (expr.tag === "notE" && expr.e.tag === "notE") {
        const sub = go(expr.e.e, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cDoubleNot", c: sub.cert } };
      }
      if (expr.tag === "binE" && expr.op === "checkedAdd" && expr.rhs.tag === "constU32" && expr.rhs.n === 0) {
        const sub = go(expr.lhs, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cAddZeroRight", c: sub.cert } };
      }
      if (expr.tag === "binE" && expr.op === "checkedSub" && expr.rhs.tag === "constU32" && expr.rhs.n === 0) {
        const sub = go(expr.lhs, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: "cSubZero", c: sub.cert } };
      }
      if (expr.tag === "ifE" && expr.cond.tag === "constBool") {
        const sub = go(expr.cond.b ? expr.thn : expr.els, envL, sBase);
        return { instrs: sub.instrs, cert: { tag: expr.cond.b ? "cIfConstTrue" : "cIfConstFalse", c: sub.cert } };
      }
    }

    switch (expr.tag) {
      case "constU32": return { instrs: [I.i32Const(expr.n)], cert: { tag: "cConstU32" } };
      case "constBool": return { instrs: [I.i32Const(expr.b ? 1 : 0)], cert: { tag: "cConstBool" } };
      case "var": return { instrs: [I.localGet(expr.idx + 1)], cert: { tag: "cVar" } };
      case "memLen": return { instrs: [I.localGet(0)], cert: { tag: "cMemLen" } };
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
      case "forLoop": {
        const tFuel = sBase;
        touch(tFuel);
        const wInit = go(expr.init, envL, sBase);
        const wFuel = go(expr.fuel, envL, sBase);
        const wCond = go(expr.cond, envL + 1, tFuel + 1);
        const wStep = go(expr.step, envL + 1, tFuel + 1);
        const loopBody = [
          I.localGet(tFuel),
          I.i32Eqz(),
          I.brIf(1),
          ...wCond.instrs,
          I.i32Eqz(),
          I.brIf(1),
          ...wStep.instrs,
          I.localSet(envL + 1),
          I.localGet(tFuel),
          I.i32Const(1),
          I.i32Sub(),
          I.localSet(tFuel),
          I.br(0),
        ];
        return {
          instrs: [
            ...wInit.instrs,
            ...wFuel.instrs,
            I.localSet(tFuel),
            I.localSet(envL + 1),
            I.blockVoid([I.loopVoid(loopBody)]),
            I.localGet(envL + 1),
          ],
          cert: { tag: "cForLoop", tFuel, cInit: wInit.cert, cFuel: wFuel.cert, cCond: wCond.cert, cStep: wStep.cert },
        };
      }
      case "letE": {
        const r = go(expr.rhs, envL, sBase);
        const b = go(expr.body, envL + 1, sBase);
        return { instrs: [...r.instrs, I.localSet(envL + 1), ...b.instrs], cert: { tag: "cLet", cR: r.cert, cB: b.cert } };
      }
      case "ifE": {
        const c = go(expr.cond, envL, sBase);
        const t = go(expr.thn, envL, sBase);
        const el = go(expr.els, envL, sBase);
        return { instrs: [...c.instrs, I.ifI32(t.instrs, el.instrs)], cert: { tag: "cIf", cC: c.cert, cT: t.cert, cE: el.cert } };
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
          checkedDiv: I.i32DivU(), checkedRem: I.i32RemU(),
          eqU32: I.i32Eq(), neU32: I.i32Ne(),
          ltU32: I.i32LtU(), leU32: I.i32LeU(), gtU32: I.i32GtU(), geU32: I.i32GeU(),
          andBool: I.i32And(), orBool: I.i32Or(),
        };
        return { instrs: [...l.instrs, ...r.instrs, opMap[expr.op]], cert: { tag: "cSimpleBin", cL: l.cert, cR: r.cert } };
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

function serExpr(e) {
  switch (e.tag) {
    case "constU32": return "U " + e.n;
    case "constBool": return "B " + (e.b ? "1" : "0");
    case "var": return "V " + e.idx;
    case "memLen": return "ML";
    case "loadByte": return "LB " + serExpr(e.idx);
    case "forLoop": return "FL " + serExpr(e.init) + " " + serExpr(e.fuel) + " " + serExpr(e.cond) + " " + serExpr(e.step);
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
    case "cForLoop": return "CFL " + c.tFuel + " " + serCert(c.cInit) + " " + serCert(c.cFuel) + " " + serCert(c.cCond) + " " + serCert(c.cStep);
    case "cLet": return "CL " + serCert(c.cR) + " " + serCert(c.cB);
    case "cIf": return "CI " + serCert(c.cC) + " " + serCert(c.cT) + " " + serCert(c.cE);
    case "cNot": return "CN " + serCert(c.c);
    case "cSimpleBin": return "CS " + serCert(c.cL) + " " + serCert(c.cR);
    case "cCheckedAdd": return "CA " + c.t1 + " " + c.t2 + " " + c.t3 + " " + serCert(c.cL) + " " + serCert(c.cR);
    case "cCheckedSub": return "CD " + c.t1 + " " + c.t2 + " " + serCert(c.cL) + " " + serCert(c.cR);
    case "cCheckedMul": return "CM " + c.t1 + " " + c.t2 + " " + serCert(c.cL) + " " + serCert(c.cR);
    case "cAddZeroRight": return "AZR " + serCert(c.c);
    case "cSubZero": return "SZ " + serCert(c.c);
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

function genMem(rng) {
  const lens = [0, 1, 2, 4, 8, 16, 32, 64];
  const len = lens[rng() % lens.length];
  const arr = new Uint8Array(len);
  for (let i = 0; i < len; i++) arr[i] = rng() & 0xff;
  return arr;
}

// Generate diverse bounded-loop + byte-array programs (keep fuel <= 64 so both Lean and Node stay fast!)
function genLoopProgram(rng) {
  const mode = rng() % 6;
  if (mode === 0) {
    // Byte scanner: advance index while idx < memLen && mem[idx] != targetByte
    // params: [startIdx, targetByte, fuel]
    const acc = 3; // env has 3 params, so loop acc is var 3
    const body = E.forLoop(
      E.v(0),
      E.v(2),
      E.ifE(
        E.bin("ltU32", E.v(acc), E.memLen()),
        E.bin("neU32", E.loadByte(E.v(acc)), E.v(1)),
        E.bool(false)
      ),
      E.bin("checkedAdd", E.v(acc), E.u32(1))
    );
    return { fn: { paramTypes: ["u32", "u32", "u32"], retType: "u32", body } };
  } else if (mode === 1) {
    // Checked accumulator loop reading bytes: acc starts at p0, while acc < p1, acc = acc + loadByte(acc % memLen_or_raw)
    const acc = 2;
    const body = E.forLoop(
      E.v(0),
      E.v(1),
      E.bin("ltU32", E.v(acc), E.memLen()),
      E.bin("checkedAdd", E.v(acc), E.bin("checkedAdd", E.loadByte(E.v(acc)), E.u32(1)))
    );
    return { fn: { paramTypes: ["u32", "u32"], retType: "u32", body } };
  } else if (mode === 2) {
    // Arithmetic loop that may overflow or divide by zero inside step
    const acc = 2;
    const stepOps = ["checkedAdd", "checkedSub", "checkedMul"];
    const op = stepOps[rng() % stepOps.length];
    const k = [0, 1, 2, 3, 7, 100000, 1000000000][rng() % 7];
    const body = E.forLoop(
      E.v(0),
      E.v(1),
      E.bin("ltU32", E.v(acc), E.u32(1000000)),
      E.bin(op, E.v(acc), E.u32(k))
    );
    return { fn: { paramTypes: ["u32", "u32"], retType: "u32", body } };
  } else if (mode === 3) {
    // Nested bounded loop (outer fuel <= 6, inner fuel <= 6)
    const outerAcc = 2;
    const innerAcc = 3;
    const inner = E.forLoop(
      E.v(outerAcc),
      E.u32(1 + (rng() % 5)),
      E.bin("ltU32", E.v(innerAcc), E.memLen()),
      E.bin("checkedAdd", E.v(innerAcc), E.u32(1))
    );
    const body = E.forLoop(
      E.v(0),
      E.v(1),
      E.bin("ltU32", E.v(outerAcc), E.memLen()),
      E.bin("checkedAdd", inner, E.u32(1))
    );
    return { fn: { paramTypes: ["u32", "u32"], retType: "u32", body } };
  } else if (mode === 4) {
    // Loop with OOB possibility in step: loadByte(acc) without checking acc < memLen
    const acc = 2;
    const body = E.forLoop(
      E.v(0),
      E.v(1),
      E.bool(true),
      E.bin("checkedAdd", E.loadByte(E.v(acc)), E.u32(1))
    );
    return { fn: { paramTypes: ["u32", "u32"], retType: "u32", body } };
  } else {
    // Let-wrapped loop + byte load after loop
    const acc = 3;
    const loop = E.forLoop(
      E.v(0),
      E.v(1),
      E.bin("ltU32", E.v(acc), E.v(2)),
      E.bin("checkedAdd", E.v(acc), E.u32(1))
    );
    const body = E.letE(E.memLen(), E.ifE(E.bin("ltU32", loop, E.v(2)), E.loadByte(loop), E.v(2)));
    return { fn: { paramTypes: ["u32", "u32"], retType: "u32", body } };
  }
}

// --- Mutators for Step 2.2 loop + memory security attacks ---
function mutateLoop(instrs, kind) {
  let changed = false;
  function walk(list) {
    const out = [];
    for (let i = 0; i < list.length; i++) {
      const ins = list[i];
      if (!changed && ins.op === "loopVoid") {
        const b = ins.body;
        if (kind === "removed_fuel_guard" && b.length >= 3 && b[0].op === "localGet" && b[1].op === "i32Eqz" && b[2].op === "brIf") {
          out.push(I.loopVoid(b.slice(3)));
          changed = true;
          continue;
        }
        if (kind === "removed_fuel_decrement" && b.length >= 6 && b[b.length - 1].op === "br") {
          // Drop [localGet tFuel, i32Const 1, i32Sub, localSet tFuel] right before br 0
          out.push(I.loopVoid([...b.slice(0, b.length - 5), b[b.length - 1]]));
          changed = true;
          continue;
        }
        if (kind === "wrong_br_depth" && b.length >= 3 && b[2].op === "brIf") {
          const nb = b.slice();
          nb[2] = I.brIf(0);
          out.push(I.loopVoid(nb));
          changed = true;
          continue;
        }
        out.push(I.loopVoid(walk(b)));
      } else if (
        !changed && kind === "stripped_bounds_check" && i + 6 < list.length &&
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
      } else if (ins.op === "blockVoid") {
        out.push(I.blockVoid(walk(ins.body)));
      } else if (ins.op === "ifI32") {
        out.push(I.ifI32(walk(ins.thn), walk(ins.els)));
      } else if (ins.op === "ifVoid") {
        out.push(I.ifVoid(walk(ins.thn)));
      } else {
        out.push(ins);
      }
    }
    return out;
  }
  return { instrs: walk(instrs), changed };
}

fs.mkdirSync(ORACLE_DIR, { recursive: true });
const rng = makeRng(0x20262201);

// 1. 10,000 random valid Step 2.2 bounded-loop + byte-array programs
const t0 = performance.now();
const randLines = [];
let nVals = 0, nTraps = 0;
for (let i = 0; i < 10000; i++) {
  const { fn } = genLoopProgram(rng);
  const { cert, bytes } = compileFunc(fn, (i & 1) === 1, 1);
  const mem = genMem(rng);
  const args = fn.paramTypes.map((_, pIdx) => {
    if (pIdx === fn.paramTypes.length - 1) return rng() % 20; // fuel 0..19
    if (pIdx === 0) return rng() % 10;
    return rng() % 256;
  });
  const actual = runWasmSync(bytes, mem, args);
  if (actual === "T") nTraps++; else nVals++;
  randLines.push([serFunc(fn), serCert(cert), toHex(bytes), toHex(mem), args.join(","), actual].join("\t"));
}
fs.writeFileSync("" + ORACLE_DIR + "/v22_random_10k.txt", randLines.join("\n") + "\n");
const t1 = performance.now();
console.log(`V22_NODE_RANDOM_10K: generated & executed 10000 loop+mem cases (vals=${nVals}, traps=${nTraps}) in ${((t1 - t0) / 1000).toFixed(2)}s`);

// 2. 1,000 dedicated OOB-in-loop & fuel-boundary cases
const t2 = performance.now();
const edgeLines = [];
let edgeVals = 0, edgeTraps = 0;
for (let i = 0; i < 1000; i++) {
  const mem = genMem(rng);
  let fn, args;
  if (i < 500) {
    // Loop reads loadByte(acc) where acc reaches memLen -> MUST TRAP!
    const acc = 1;
    fn = {
      paramTypes: ["u32"],
      retType: "u32",
      body: E.forLoop(E.u32(0), E.v(0), E.bool(true), E.bin("checkedAdd", E.u32(1), E.bin("checkedSub", E.bin("checkedAdd", E.v(acc), E.loadByte(E.v(acc))), E.loadByte(E.v(acc))))),
    };
    args = [mem.length + 1 + (rng() % 5)]; // fuel > mem.length so it definitely hits mem[mem.length]
  } else {
    // Fuel exhaustion boundary: cond is always true, step is acc + 1, fuel in {0, 1, 2, 10, 32}
    const acc = 1;
    fn = {
      paramTypes: ["u32"],
      retType: "u32",
      body: E.forLoop(E.u32(0), E.v(0), E.bool(true), E.bin("checkedAdd", E.v(acc), E.u32(1))),
    };
    args = [[0, 1, 2, 10, 32][i % 5]];
  }
  const { cert, bytes } = compileFunc(fn, (i & 1) === 1, 1);
  const actual = runWasmSync(bytes, mem, args);
  if (actual === "T") edgeTraps++; else edgeVals++;
  edgeLines.push([serFunc(fn), serCert(cert), toHex(bytes), toHex(mem), args.join(","), actual].join("\t"));
}
fs.writeFileSync("" + ORACLE_DIR + "/v22_oob_fuel_1k.txt", edgeLines.join("\n") + "\n");
const t3 = performance.now();
console.log(`V22_NODE_OOB_FUEL_1K: generated & executed 1000 edge cases (vals=${edgeVals}, traps=${edgeTraps}) in ${((t3 - t2) / 1000).toFixed(2)}s`);

// 3. 10,000 security & loop-safety attack cases (5,000 valid + 5,000 unsafe/altered)
const t4 = performance.now();
const secLines = [];
const kinds = ["removed_fuel_guard", "removed_fuel_decrement", "wrong_br_depth", "stripped_bounds_check", "byte_flip"];
for (let i = 0; i < 5000; i++) {
  // Always use mode 0 (has BOTH forLoop AND loadByte) so all 4 structural mutators always apply!
  const acc = 3;
  const body = E.forLoop(
    E.v(0),
    E.v(2),
    E.ifE(
      E.bin("ltU32", E.v(acc), E.memLen()),
      E.bin("neU32", E.loadByte(E.v(acc)), E.v(1)),
      E.bool(false)
    ),
    E.bin("checkedAdd", E.v(acc), E.u32(1 + (rng() % 3)))
  );
  const fn = { paramTypes: ["u32", "u32", "u32"], retType: "u32", body };
  const { mod, cert, bytes } = compileFunc(fn, (i & 1) === 1, 1);
  secLines.push([serFunc(fn), serCert(cert), toHex(bytes), "1", "valid"].join("\t"));

  const kind = kinds[i % 5];
  let badBytes;
  if (kind === "byte_flip") {
    badBytes = new Uint8Array(bytes);
    const sec5 = bytes.findIndex((_, idx) => bytes[idx] === 5 && bytes[idx + 1] === 3 && bytes[idx + 2] === 1 && bytes[idx + 3] === 0 && bytes[idx + 4] === 1);
    let pos = Math.min(badBytes.length - 1, 8 + (rng() % Math.max(1, badBytes.length - 8)));
    if (sec5 >= 0 && pos === sec5 + 4) pos = badBytes.length - 2;
    badBytes[pos] ^= (1 + (rng() % 255));
  } else {
    const m2 = mutateLoop(mod.body, kind);
    if (!m2.changed) throw new Error("Mutator did not fire for " + kind);
    badBytes = encodeModule({ ...mod, body: m2.instrs });
  }
  secLines.push([serFunc(fn), serCert(cert), toHex(badBytes), "0", kind].join("\t"));
}
fs.writeFileSync("" + ORACLE_DIR + "/v22_security_10k.txt", secLines.join("\n") + "\n");
const t5 = performance.now();
console.log(`V22_NODE_SECURITY_10K: generated 10000 cases (5000 valid + 5000 unsafe/altered) in ${((t5 - t4) / 1000).toFixed(2)}s`);
