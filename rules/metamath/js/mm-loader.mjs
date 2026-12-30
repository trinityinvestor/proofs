// Metamath text loader for the generated checker mm-kernel.generated.js.
//
// This file turns the text of a .mm file into the list of statements that the
// generated checker takes, then calls that checker. It decides no proof step itself.
// It refuses files that break the source language rules checked below.
// Proof steps are checked by mm-kernel.generated.js, which the LexLean compiler
// (js-std target, uncertified) printed from the LexLean model MmKernel.lex.tex.
//
// The translation from text to statements follows the Lean host Main.lean: tokenizing
// on Metamath whitespace, stripping comments, resolving includes, and interning symbols
// and labels as numbers. It is tested against the native Lean runner, not proved.
// Includes are read only from the folder of the including file (no absolute paths, no parent folder).

import fs from "node:fs";
import path from "node:path";
import { run as runGeneratedChecker } from "./mm-kernel.generated.js";

const WS = new Set([9, 10, 12, 13, 32]);

function invalidByte(bytes) {
  for (let i = 0; i < bytes.length; i++) {
    const b = bytes[i];
    if (!(WS.has(b) || (b >= 33 && b <= 126))) return { pos: i, b };
  }
  return null;
}

function splitTokens(bytes) {
  const out = [];
  let i = 0;
  const n = bytes.length;
  while (i < n) {
    while (i < n && WS.has(bytes[i])) i++;
    const s = i;
    while (i < n && !WS.has(bytes[i])) i++;
    if (s < i) {
      let t = "";
      for (let j = s; j < i; j++) t += String.fromCharCode(bytes[j]);
      out.push(t);
    }
  }
  return out;
}

class LoaderError extends Error {}

function loadTokens(file, included, depth = 0) {
  if (depth > 64) throw new LoaderError("include depth over 64");
  const key = path.resolve(file);
  if (included.has(key)) return [];
  included.add(key);
  let bytes;
  try {
    bytes = new Uint8Array(fs.readFileSync(key));
  } catch {
    throw new LoaderError("cannot read " + path.basename(key));
  }
  const bad = invalidByte(bytes);
  if (bad) throw new LoaderError("invalid non-ASCII or control byte " + bad.b + " at offset " + bad.pos);
  const toks = splitTokens(bytes);
  const out = [];
  let inComment = false;
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (inComment) {
      if (t === "$)") inComment = false;
      else if (t.includes("$(")) throw new LoaderError("nested comment $(");
      else if (t.includes("$)")) throw new LoaderError("comment end $) inside a token");
    } else if (t === "$(") {
      inComment = true;
    } else if (t === "$)") {
      throw new LoaderError("unmatched $)");
    } else if (t === "$[") {
      if (i + 2 >= toks.length || toks[i + 2] !== "$]") throw new LoaderError("malformed $[ include");
      const name = toks[i + 1];
      if (path.isAbsolute(name) || name.split(/[\\/]/).includes("..") || /^[A-Za-z]:/.test(name)) {
        throw new LoaderError("include outside the file folder refused: " + name);
      }
      out.push(...loadTokens(path.join(path.dirname(key), name), included, depth + 1));
      i += 2;
    } else {
      out.push(t);
    }
  }
  if (inComment) throw new LoaderError("unclosed comment $(");
  return out;
}

// Lean List representation used by the generated js-std code: null for [], {h, t} for cons.
function list(arr) {
  let l = null;
  for (let i = arr.length - 1; i >= 0; i--) l = { h: arr[i], t: l };
  return l;
}
function stmt(c, ...fields) {
  const o = { c };
  fields.forEach((f, i) => { o["f" + i] = f; });
  return o;
}

// Metamath labels may contain only letters, digits, underscore, hyphen and period.
const LABEL_RE = /^[A-Za-z0-9_.\-]+$/;
function checkLabelSyntax(s) {
  if (!LABEL_RE.test(s)) throw new LoaderError("invalid label " + s);
}

// Math symbols may not contain the character $.
function checkMathSymbol(s) {
  if (s.includes("$")) throw new LoaderError("invalid math symbol " + s + ": $ is not allowed");
}

class Interner {
  constructor() { this.sym = new Map(); this.lbl = new Map(); this.nextSym = 1; this.nextLbl = 1; }
  internSym(s) {
    if (this.sym.has(s)) return this.sym.get(s);
    checkMathSymbol(s);
    const id = this.nextSym++;
    this.sym.set(s, id);
    return id;
  }
  internLbl(s) {
    if (s === "?") return 0;
    if (this.lbl.has(s)) return this.lbl.get(s);
    const id = this.nextLbl++;
    this.lbl.set(s, id);
    return id;
  }
}

// Returns { status: "ok" | "rejected" | "load_error", theorems, axioms, code, message }.
export function checkMmFile(file) {
  let toks;
  try {
    toks = loadTokens(file, new Set());
  } catch (e) {
    if (e instanceof LoaderError) return { status: "load_error", theorems: 0, axioms: 0, code: 99, message: e.message };
    throw e;
  }
  const it = new Interner();
  const stmts = [];
  let thm = 0, ax = 0;
  // Source language rules of the Metamath book, section 4.1.3.
  const declaredSymbols = new Set();
  const declaredLabels = new Set();
  const declaredVariables = new Set();
  const variableTypes = new Map(); // variable -> typecode, global for the whole database
  const activeFloats = new Map(); // variable -> number of active $f statements
  const floatScopes = [[]];
  const requireTypedVariables = (syms, lblStr) => {
    for (const sym of syms) {
      if (declaredVariables.has(sym) && !activeFloats.has(sym)) {
        throw new LoaderError("variable " + sym + " in " + lblStr + " has no active $f statement");
      }
    }
  };
  let i = 0;
  const err = (message) => ({ status: "load_error", theorems: thm, axioms: ax, code: 99, message });
  const readUntil = (stop, kw) => {
    const syms = [];
    while (i < toks.length && toks[i] !== stop) {
      if (toks[i].startsWith("$")) throw new LoaderError("unexpected keyword " + toks[i] + " inside " + kw);
      syms.push(toks[i]);
      i++;
    }
    if (i >= toks.length) throw new LoaderError("missing " + stop + " for " + kw);
    i++;
    return syms;
  };
  try {
    while (i < toks.length) {
      const t = toks[i];
      if (t === "${") { stmts.push(stmt(0)); floatScopes.push([]); i++; continue; }
      if (t === "$}") {
        stmts.push(stmt(1));
        if (floatScopes.length > 1) {
          for (const v of floatScopes.pop()) {
            const n = activeFloats.get(v) - 1;
            if (n === 0) activeFloats.delete(v);
            else activeFloats.set(v, n);
          }
        }
        i++;
        continue;
      }
      if (t === "$c" || t === "$v" || t === "$d") {
        const kw = t;
        i++;
        const syms = readUntil("$.", kw);
        if (syms.length === 0) throw new LoaderError("empty " + kw + " statement");
        for (const sym of syms) {
          checkMathSymbol(sym);
          if (kw === "$c" || kw === "$v") declaredSymbols.add(sym);
          if (kw === "$v") declaredVariables.add(sym);
        }
        const ids = list(syms.map(s => BigInt(it.internSym(s))));
        stmts.push(stmt(kw === "$c" ? 2 : kw === "$v" ? 3 : 4, ids));
        continue;
      }
      if (t.startsWith("$")) throw new LoaderError("unexpected keyword " + t);
      if (i + 1 >= toks.length) throw new LoaderError("dangling label " + t);
      const lblStr = t;
      checkLabelSyntax(lblStr);
      const kw = toks[i + 1];
      if (lblStr === "?") throw new LoaderError("label cannot be ?");
      declaredLabels.add(lblStr);
      const lbl = BigInt(it.internLbl(lblStr));
      i += 2;
      if (kw === "$f") {
        if (i + 2 >= toks.length || toks[i + 2] !== "$.") throw new LoaderError("malformed $f " + lblStr);
        const typecode = toks[i];
        const variable = toks[i + 1];
        checkMathSymbol(typecode);
        checkMathSymbol(variable);
        if (variableTypes.has(variable) && variableTypes.get(variable) !== typecode) {
          throw new LoaderError("variable " + variable + " has type " + variableTypes.get(variable) + " in an earlier $f but type " + typecode + " in " + lblStr);
        }
        variableTypes.set(variable, typecode);
        activeFloats.set(variable, (activeFloats.get(variable) || 0) + 1);
        floatScopes[floatScopes.length - 1].push(variable);
        const tc = BigInt(it.internSym(toks[i]));
        const v = BigInt(it.internSym(toks[i + 1]));
        stmts.push(stmt(5, lbl, tc, v));
        i += 3;
      } else if (kw === "$e" || kw === "$a") {
        const syms = readUntil("$.", kw + " " + lblStr);
        requireTypedVariables(syms, lblStr);
        const ids = list(syms.map(s => BigInt(it.internSym(s))));
        if (kw === "$a") ax++;
        stmts.push(stmt(kw === "$e" ? 6 : 7, lbl, ids));
      } else if (kw === "$p") {
        const syms = readUntil("$=", "$p " + lblStr + " statement");
        requireTypedVariables(syms, lblStr);
        const expr = list(syms.map(s => BigInt(it.internSym(s))));
        if (i >= toks.length) throw new LoaderError("missing proof for $p " + lblStr);
        let proof;
        if (toks[i] === "(") {
          i++;
          const plbls = [];
          while (i < toks.length && toks[i] !== ")") {
            if (toks[i].startsWith("$")) throw new LoaderError("unexpected keyword " + toks[i] + " inside compressed labels of " + lblStr);
            if (toks[i] !== "?") checkLabelSyntax(toks[i]);
            plbls.push(toks[i]);
            i++;
          }
          if (i >= toks.length) throw new LoaderError("missing ) in compressed proof of " + lblStr);
          i++;
          const codeToks = readUntil("$.", "compressed code of " + lblStr);
          const bytes = [];
          for (const c of codeToks) for (let j = 0; j < c.length; j++) bytes.push(BigInt(c.charCodeAt(j)));
          proof = stmt(1, list(plbls.map(s => BigInt(it.internLbl(s)))), list(bytes));
        } else {
          const steps = readUntil("$.", "normal proof of " + lblStr);
          for (const st of steps) if (st !== "?") checkLabelSyntax(st);
          proof = stmt(0, list(steps.map(s => BigInt(it.internLbl(s)))));
        }
        thm++;
        stmts.push(stmt(8, lbl, expr, proof));
      } else {
        throw new LoaderError("unknown statement keyword " + kw + " after label " + lblStr);
      }
    }
    // Check after reading the whole database: a math symbol may be declared after the label.
    for (const l of declaredLabels) {
      if (declaredSymbols.has(l)) throw new LoaderError("label " + l + " is also a math symbol");
    }
  } catch (e) {
    if (e instanceof LoaderError) return err(e.message);
    throw e;
  }

  let res;
  try {
    res = runGeneratedChecker(list(stmts));
  } catch (e) {
    return { status: "load_error", theorems: thm, axioms: ax, code: 98, message: "generated checker stopped: " + e.message };
  }
  if (res && res.c === 0) return { status: "ok", theorems: thm, axioms: ax, code: 0, message: "" };
  if (res && res.c === 1) return { status: "rejected", theorems: Number(res.f1), axioms: ax, code: Number(res.f0), message: "kernel rejected with code " + res.f0 };
  return { status: "load_error", theorems: thm, axioms: ax, code: 97, message: "unexpected checker result" };
}
