// LexLean js-std rendering (uncertified) of the program blake3:c23d877cdb70006a45e4b32344b6f94ba9a80f0f256379093166633ba550a8ab.
// LexLean js-std runtime: the calculus primitives over the js-std representation, the type erasure of ts-std's.
export const OVERFLOW = Symbol.for("lexlean.overflow");
const kind = (big, bits, signed) =>
  Object.freeze({ big, bits, signed, lo: signed ? -(1n << BigInt(bits - 1)) : 0n, hi: signed ? (1n << BigInt(bits - 1)) - 1n : (1n << BigInt(bits)) - 1n });
const K_U8 = kind(false, 8, false);
const K_U16 = kind(false, 16, false);
const K_U32 = kind(false, 32, false);
const K_U64 = kind(true, 64, false);
const K_I8 = kind(false, 8, true);
const K_I16 = kind(false, 16, true);
const K_I32 = kind(false, 32, true);
const K_I64 = kind(true, 64, true);
const NAT_END = 1n << 64n;
const INT_LO = -(1n << 63n);
const INT_HI = (1n << 63n) - 1n;
const NONE = Object.freeze({ c: 0 });
const some = (f0) => Object.freeze({ c: 1, f0 });
const ok = (f0) => Object.freeze({ c: 0, f0 });
const err = (f0) => Object.freeze({ c: 1, f0 });
const cons = (h, t) => Object.freeze({ h, t });
const pair = (a, b) => Object.freeze([a, b]);
const nat = (x) => (x >= 0n && x < NAT_END ? x : OVERFLOW);
const int = (x) => (x >= INT_LO && x <= INT_HI ? x : OVERFLOW);
const natAdd = (a, b) => nat(a + b);
const natSub = (a, b) => (a < b ? 0n : a - b);
const natMul = (a, b) => nat(a * b);
const natQuot = (a, b, z) => (b === 0n ? z : a / b);
const natRem = (a, b, z) => (b === 0n ? z : a % b);
const intAdd = (a, b) => int(a + b);
const intSub = (a, b) => int(a - b);
const intMul = (a, b) => int(a * b);
const intNeg = (a) => int(-a);
const intQuot = (a, b, z) => int(b === 0n ? z : a / b);
const intRem = (a, b, z) => int(b === 0n ? z : a % b);
const big = (x) => (typeof x === "bigint" ? x : BigInt(x));
const out = (k, x) => (k.big ? x : Number(x));
const fits = (k, x) => x >= k.lo && x <= k.hi;
const fixed = (k, x) => (fits(k, x) ? some(out(k, x)) : NONE);
const wrap = (k, x) => out(k, k.signed ? BigInt.asIntN(k.bits, x) : BigInt.asUintN(k.bits, x));
const fxAdd = (k, a, b) => fixed(k, big(a) + big(b));
const fxSub = (k, a, b) => fixed(k, big(a) - big(b));
const fxMul = (k, a, b) => fixed(k, big(a) * big(b));
const fxQuot = (k, a, b) => (big(b) === 0n ? NONE : fixed(k, big(a) / big(b)));
const fxNeg = (k, a) => fixed(k, -big(a));
const fxAnd = (k, a, b) => wrap(k, big(a) & big(b));
const fxOr = (k, a, b) => wrap(k, big(a) | big(b));
const fxXor = (k, a, b) => wrap(k, big(a) ^ big(b));
const fxNot = (k, a) => wrap(k, ~big(a));
const fxShl = (k, a, s) => (s < k.bits ? some(wrap(k, big(a) << BigInt(s))) : NONE);
const fxShr = (k, a, s) => (s < k.bits ? some(wrap(k, big(a) >> BigInt(s))) : NONE);
const convert = (k, a) => fixed(k, big(a));
const eq = (a, b) => {
  if (a instanceof Uint8Array && b instanceof Uint8Array) return compareBytes(a, b) === 0;
  return a === b;
};
const cmpStr = (a, b) => {
  const x = a[Symbol.iterator](), y = b[Symbol.iterator]();
  for (;;) {
    const p = x.next(), q = y.next();
    if (p.done) return q.done ? 0 : -1;
    if (q.done) return 1;
    const c = p.value.codePointAt(0), d = q.value.codePointAt(0);
    if (c !== d) return c < d ? -1 : 1;
  }
};
const compare = (a, b) => {
  if (typeof a === "bigint" || typeof a === "number") return a < b ? -1 : a > b ? 1 : 0;
  if (typeof a === "boolean") return a === b ? 0 : a ? 1 : -1;
  if (typeof a === "string") return cmpStr(a, b);
  if (Array.isArray(a)) { const c = compare(a[0], b[0]); return c !== 0 ? c : compare(a[1], b[1]); }
  let x = a, y = b;
  while (x !== null && y !== null) { const c = compare(x.h, y.h); if (c !== 0) return c; x = x.t; y = y.t; }
  return x === null ? (y === null ? 0 : -1) : 1;
};
const compareBytes = (a, b) => {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
  return a.length === b.length ? 0 : a.length < b.length ? -1 : 1;
};
const listAppend = (a, b) => {
  const items = [];
  for (let x = a; x !== null; x = x.t) items.push(x.h);
  let outList = b;
  for (let i = items.length - 1; i >= 0; i--) outList = cons(items[i], outList);
  return outList;
};
const bytesAppend = (a, b) => { const o = new Uint8Array(a.length + b.length); o.set(a, 0); o.set(b, a.length); return o; };
const listLen = (a) => { let n = 0n; for (let x = a; x !== null; x = x.t) n++; return n; };
const strLen = (a) => { let n = 0n; for (const _ of a) n++; return n; };
const listIndex = (a, i) => { let x = a; for (let j = 0n; x !== null; j++, x = x.t) if (j === i) return some(x.h); return NONE; };
const bytesIndex = (a, i) => (i < BigInt(a.length) ? some(a[Number(i)]) : NONE);
const listSlice = (a, s, n) => {
  const items = [];
  for (let x = a; x !== null; x = x.t) items.push(x.h);
  if (s + n > BigInt(items.length)) return NONE;
  let o = null;
  for (let i = Number(s + n) - 1; i >= Number(s); i--) o = cons(items[i], o);
  return some(o);
};
const bytesSlice = (a, s, n) => (s + n > BigInt(a.length) ? NONE : some(a.slice(Number(s), Number(s + n))));
const utf8Encode = (a) => new TextEncoder().encode(a);
const utf8Decode = (a) => { try { return some(new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(a)); } catch { return NONE; } };
const update = (a, i, v) => { if (i >= BigInt(a.length)) return NONE; const o = a.slice(); o[Number(i)] = v; return some(o); };
const splitExact = (t, d, max) => {
  if (d === "") return NONE;
  const fields = t.split(d);
  if (fields.length > max) return NONE;
  let o = null;
  for (let i = fields.length - 1; i >= 0; i--) o = cons(fields[i], o);
  return some(o);
};
const join = (a, d) => { const items = []; for (let x = a; x !== null; x = x.t) items.push(x.h); return items.join(d); };
const formatDecimal = (a) => String(a);
const canonicalDecimal = (t) => /^-?(0|[1-9][0-9]*)$/.test(t) && t !== "-0";
const parseInt64 = (t) => { if (!canonicalDecimal(t)) return NONE; const v = int(BigInt(t)); return v === OVERFLOW ? OVERFLOW : some(v); };
const parseFixed = (k, t) => (canonicalDecimal(t) ? fixed(k, BigInt(t)) : NONE);
const bytesOf = (hex) => { const o = new Uint8Array(hex.length / 2); for (let i = 0; i < o.length; i++) o[i] = parseInt(hex.slice(2 * i, 2 * i + 2), 16); return o; };
const unreachable = () => { throw new Error("lexlean: unreachable"); };
const refuse = (what) => { throw new TypeError("lexlean: " + what); };
const isNat = (x) => typeof x === "bigint" && x >= 0n && x < NAT_END;
const isInt = (x) => typeof x === "bigint" && x >= INT_LO && x <= INT_HI;
const isFixed = (k, x) => (k.big ? typeof x === "bigint" : typeof x === "number" && Number.isInteger(x)) && fits(k, big(x));
const isText = (x) => typeof x === "string" && x.isWellFormed();
const isTag = (x, c, n) => typeof x === "object" && x !== null && x.c === c && Object.keys(x).length === n + 1;

function f0(v0) {
  const v1 = f2();
  const v2 = f1(v0, v1);
  if (v2 === OVERFLOW) return OVERFLOW;
  return v2;
}
function f1(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      {
        const v2 = v1.f0;
        const v3 = v1.f1;
        const v4 = v1.f2;
        const v5 = v1.f3;
        const v6 = v1.f4;
        if (v3 === null) {
          const v16 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
          return v16;
        } else {
          const v7 = v3.h;
          const v8 = v3.t;
          if (v8 === null) {
            const v17 = Object.freeze({ c: 0, f0: v1 });
            return v17;
          } else {
            const v9 = v8.h;
            const v10 = v8.t;
            const v18 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
            return v18;
          }
        }
      }
    } else {
      const v11 = v0.h;
      const v12 = v0.t;
      const v19 = f3(v1, v11);
      if (v19 === OVERFLOW) return OVERFLOW;
      if (v19.c === 1) {
        const v13 = v19.f0;
        const v14 = v19.f1;
        const v20 = Object.freeze({ c: 1, f0: v13, f1: v14 });
        return v20;
      } else {
        const v15 = v19.f0;
        const n1 = v12;
        const n2 = v15;
        v0 = n1;
        v1 = n2;
        continue;
      }
    }
  }
}
function f2() {
  const v1 = f4();
  const v2 = null;
  const v3 = null;
  const v4 = null;
  const v5 = Object.freeze({ c: 0, f0: v2, f1: v3, f2: v4 });
  const v6 = null;
  const v7 = cons(v5, v6);
  const v8 = f5();
  const v9 = f4();
  const v10 = Object.freeze({ c: 0, f0: v1, f1: v7, f2: v8, f3: v9, f4: 0n });
  return v10;
}
function f3(v0, v1) {
  {
    const v2 = v0.f0;
    const v3 = v0.f1;
    const v4 = v0.f2;
    const v5 = v0.f3;
    const v6 = v0.f4;
    if (v1.c === 0) {
      const v71 = null;
      const v72 = null;
      const v73 = null;
      const v74 = Object.freeze({ c: 0, f0: v71, f1: v72, f2: v73 });
      const v75 = cons(v74, v3);
      const v76 = Object.freeze({ c: 0, f0: v2, f1: v75, f2: v4, f3: v5, f4: v6 });
      const v77 = Object.freeze({ c: 0, f0: v76 });
      return v77;
    } else if (v1.c === 1) {
      if (v3 === null) {
        const v78 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v78;
      } else {
        const v7 = v3.h;
        const v8 = v3.t;
        if (v8 === null) {
          const v79 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
          return v79;
        } else {
          const v9 = v8.h;
          const v10 = v8.t;
          const v80 = Object.freeze({ c: 0, f0: v2, f1: v8, f2: v4, f3: v5, f4: v6 });
          const v81 = Object.freeze({ c: 0, f0: v80 });
          return v81;
        }
      }
    } else if (v1.c === 2) {
      const v11 = v1.f0;
      if (v3 === null) {
        const v82 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v82;
      } else {
        const v12 = v3.h;
        const v13 = v3.t;
        if (v13 !== null) {
          const v14 = v13.h;
          const v15 = v13.t;
          const v83 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
          return v83;
        } else {
          const v84 = f4();
          const v85 = f6(v3, v84);
          const v16 = v85;
          const v86 = f7(v11, v2, v16);
          if (v86.c === 0) {
            const v87 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
            return v87;
          } else {
            const v17 = v86.f0;
            const v88 = Object.freeze({ c: 0, f0: v17, f1: v3, f2: v4, f3: v5, f4: v6 });
            const v89 = Object.freeze({ c: 0, f0: v88 });
            return v89;
          }
        }
      }
    } else if (v1.c === 3) {
      const v18 = v1.f0;
      if (v3 === null) {
        const v90 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v90;
      } else {
        const v19 = v3.h;
        const v20 = v3.t;
        {
          const v21 = v19.f0;
          const v22 = v19.f1;
          const v23 = v19.f2;
          const v91 = f4();
          const v92 = f6(v3, v91);
          const v24 = v92;
          const v93 = f8(v18, v2, v24, v21);
          if (v93.c === 0) {
            const v94 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
            return v94;
          } else {
            const v25 = v93.f0;
            const v95 = Object.freeze({ c: 0, f0: v25, f1: v22, f2: v23 });
            const v96 = cons(v95, v20);
            const v97 = Object.freeze({ c: 0, f0: v2, f1: v96, f2: v4, f3: v5, f4: v6 });
            const v98 = Object.freeze({ c: 0, f0: v97 });
            return v98;
          }
        }
      }
    } else if (v1.c === 4) {
      const v26 = v1.f0;
      if (v3 === null) {
        const v99 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v99;
      } else {
        const v27 = v3.h;
        const v28 = v3.t;
        {
          const v29 = v27.f0;
          const v30 = v27.f1;
          const v31 = v27.f2;
          const v100 = f4();
          const v101 = f6(v3, v100);
          const v32 = v101;
          const v103 = f9(v26);
          if (v103 === OVERFLOW) return OVERFLOW;
          const v104 = (2n <= v103);
          let v102;
          if (v104) {
            const v105 = f4();
            const v106 = f10(v26, v32, v105);
            v102 = v106;
          } else {
            const v107 = false;
            v102 = v107;
          }
          if (v102) {
            const v108 = f11(v26, v30);
            const v109 = Object.freeze({ c: 0, f0: v29, f1: v108, f2: v31 });
            const v110 = cons(v109, v28);
            const v111 = Object.freeze({ c: 0, f0: v2, f1: v110, f2: v4, f3: v5, f4: v6 });
            const v112 = Object.freeze({ c: 0, f0: v111 });
            return v112;
          } else {
            const v113 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
            return v113;
          }
        }
      }
    } else if (v1.c === 5) {
      const v33 = v1.f0;
      const v34 = v1.f1;
      const v35 = v1.f2;
      if (v3 === null) {
        const v114 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v114;
      } else {
        const v36 = v3.h;
        const v37 = v3.t;
        {
          const v38 = v36.f0;
          const v39 = v36.f1;
          const v40 = v36.f2;
          const v115 = f4();
          const v116 = f6(v3, v115);
          const v41 = v116;
          const v117 = f12(v3);
          const v42 = v117;
          const v119 = (v33 === 0n);
          const v120 = (!v119);
          let v118;
          if (v120) {
            const v121 = f13(v5, v33);
            const v122 = (!v121);
            if (v122) {
              const v123 = f13(v2, v34);
              if (v123) {
                const v124 = f13(v41, v35);
                if (v124) {
                  const v125 = f14(v42, v35);
                  const v126 = (!v125);
                  v118 = v126;
                } else {
                  const v127 = false;
                  v118 = v127;
                }
              } else {
                const v128 = false;
                v118 = v128;
              }
            } else {
              const v129 = false;
              v118 = v129;
            }
          } else {
            const v130 = false;
            v118 = v130;
          }
          if (v118) {
            const v131 = Object.freeze({ c: 0, f0: v33, f1: v34, f2: v35 });
            const v132 = cons(v131, v40);
            const v133 = Object.freeze({ c: 0, f0: v38, f1: v39, f2: v132 });
            const v134 = cons(v133, v37);
            const v135 = true;
            const v136 = f15(v5, v33, v135);
            const v137 = Object.freeze({ c: 0, f0: v2, f1: v134, f2: v4, f3: v136, f4: v6 });
            const v138 = Object.freeze({ c: 0, f0: v137 });
            return v138;
          } else {
            const v139 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
            return v139;
          }
        }
      }
    } else if (v1.c === 6) {
      const v43 = v1.f0;
      const v44 = v1.f1;
      if (v3 === null) {
        const v140 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v140;
      } else {
        const v45 = v3.h;
        const v46 = v3.t;
        {
          const v47 = v45.f0;
          const v48 = v45.f1;
          const v49 = v45.f2;
          const v141 = f4();
          const v142 = f6(v3, v141);
          const v50 = v142;
          const v144 = (v43 === 0n);
          const v145 = (!v144);
          let v143;
          if (v145) {
            const v146 = f13(v5, v43);
            const v147 = (!v146);
            if (v147) {
              const v148 = f16(v44, v2, v50);
              if (v148) {
                const v149 = f12(v3);
                const v150 = f17(v44, v50, v149);
                v143 = v150;
              } else {
                const v151 = false;
                v143 = v151;
              }
            } else {
              const v152 = false;
              v143 = v152;
            }
          } else {
            const v153 = false;
            v143 = v153;
          }
          if (v143) {
            const v154 = Object.freeze({ c: 1, f0: v43, f1: v44 });
            const v155 = cons(v154, v49);
            const v156 = Object.freeze({ c: 0, f0: v47, f1: v48, f2: v155 });
            const v157 = cons(v156, v46);
            const v158 = true;
            const v159 = f15(v5, v43, v158);
            const v160 = Object.freeze({ c: 0, f0: v2, f1: v157, f2: v4, f3: v159, f4: v6 });
            const v161 = Object.freeze({ c: 0, f0: v160 });
            return v161;
          } else {
            const v162 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
            return v162;
          }
        }
      }
    } else if (v1.c === 7) {
      const v51 = v1.f0;
      const v52 = v1.f1;
      const v163 = f4();
      const v164 = f6(v3, v163);
      const v53 = v164;
      const v166 = (v51 === 0n);
      const v167 = (!v166);
      let v165;
      if (v167) {
        const v168 = f13(v5, v51);
        const v169 = (!v168);
        if (v169) {
          const v170 = f16(v52, v2, v53);
          if (v170) {
            const v171 = f12(v3);
            const v172 = f17(v52, v53, v171);
            v165 = v172;
          } else {
            const v173 = false;
            v165 = v173;
          }
        } else {
          const v174 = false;
          v165 = v174;
        }
      } else {
        const v175 = false;
        v165 = v175;
      }
      if (v165) {
        const v176 = f12(v3);
        const v54 = v176;
        const v177 = f4();
        const v178 = f19(v52, v53, v177);
        const v179 = f18(v54, v53, v178);
        const v55 = v179;
        const v180 = f20(v54, v55);
        const v56 = v180;
        const v181 = f22(v3);
        const v182 = f21(v181, v55);
        const v57 = v182;
        const v183 = true;
        const v184 = Object.freeze({ c: 0, f0: v183, f1: v51, f2: v52, f3: v56, f4: v57 });
        const v58 = v184;
        const v185 = f23(v4, v51, v58);
        const v186 = true;
        const v187 = f15(v5, v51, v186);
        const v188 = Object.freeze({ c: 0, f0: v2, f1: v3, f2: v185, f3: v187, f4: v6 });
        const v189 = Object.freeze({ c: 0, f0: v188 });
        return v189;
      } else {
        const v190 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v190;
      }
    } else {
      const v59 = v1.f0;
      const v60 = v1.f1;
      const v61 = v1.f2;
      const v191 = f4();
      const v192 = f6(v3, v191);
      const v62 = v192;
      const v194 = (v59 === 0n);
      const v195 = (!v194);
      let v193;
      if (v195) {
        const v196 = f13(v5, v59);
        const v197 = (!v196);
        if (v197) {
          const v198 = f16(v60, v2, v62);
          if (v198) {
            const v199 = f12(v3);
            const v200 = f17(v60, v62, v199);
            v193 = v200;
          } else {
            const v201 = false;
            v193 = v201;
          }
        } else {
          const v202 = false;
          v193 = v202;
        }
      } else {
        const v203 = false;
        v193 = v203;
      }
      if (v193) {
        const v204 = f12(v3);
        const v63 = v204;
        const v205 = f4();
        const v206 = f19(v60, v62, v205);
        const v207 = f18(v63, v62, v206);
        const v64 = v207;
        const v208 = f20(v63, v64);
        const v65 = v208;
        const v209 = f22(v3);
        const v210 = f21(v209, v64);
        const v66 = v210;
        const v211 = f25();
        const v212 = f24(v63, v211);
        const v67 = v212;
        const v213 = f27();
        const v214 = f26(v3, v213);
        const v68 = v214;
        const v215 = f28(v60, v65, v67, v4, v62, v68, v61);
        if (v215 === OVERFLOW) return OVERFLOW;
        if (v215.c === 1) {
          const v69 = v215.f0;
          const v216 = Object.freeze({ c: 1, f0: v69, f1: v6 });
          return v216;
        } else {
          const v217 = false;
          const v218 = Object.freeze({ c: 0, f0: v217, f1: v59, f2: v60, f3: v65, f4: v66 });
          const v70 = v218;
          const v219 = f23(v4, v59, v70);
          const v220 = true;
          const v221 = f15(v5, v59, v220);
          const v222 = natAdd(v6, 1n);
          if (v222 === OVERFLOW) return OVERFLOW;
          const v223 = Object.freeze({ c: 0, f0: v2, f1: v3, f2: v219, f3: v221, f4: v222 });
          const v224 = Object.freeze({ c: 0, f0: v223 });
          return v224;
        }
      } else {
        const v225 = Object.freeze({ c: 1, f0: 11n, f1: v6 });
        return v225;
      }
    }
  }
}
function f4() {
  const v1 = Object.freeze({ c: 0 });
  return v1;
}
function f5() {
  const v1 = Object.freeze({ c: 0 });
  return v1;
}
function f6(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      return v1;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      {
        const v4 = v2.f0;
        const v5 = v2.f1;
        const v6 = v2.f2;
        const v7 = f29(v4, v1);
        const n1 = v3;
        const n2 = v7;
        v0 = n1;
        v1 = n2;
        continue;
      }
    }
  }
}
function f7(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      const v5 = some(v1);
      return v5;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v7 = f13(v1, v3);
      let v6;
      if (v7) {
        const v8 = true;
        v6 = v8;
      } else {
        const v9 = f13(v2, v3);
        v6 = v9;
      }
      if (v6) {
        const v10 = NONE;
        return v10;
      } else {
        const v11 = true;
        const v12 = f15(v1, v3, v11);
        const n1 = v4;
        const n2 = v12;
        const n3 = v2;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      }
    }
  }
}
function f8(p0, p1, p2, p3) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  let v3 = p3;
  for (;;) {
    if (v0 === null) {
      const v6 = some(v3);
      return v6;
    } else {
      const v4 = v0.h;
      const v5 = v0.t;
      const v8 = f13(v1, v4);
      let v7;
      if (v8) {
        const v9 = true;
        v7 = v9;
      } else {
        const v10 = f13(v2, v4);
        v7 = v10;
      }
      if (v7) {
        const v11 = NONE;
        return v11;
      } else {
        const v12 = true;
        const v13 = f15(v2, v4, v12);
        const v14 = cons(v4, v3);
        const n1 = v5;
        const n2 = v1;
        const n3 = v13;
        const n4 = v14;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        v3 = n4;
        continue;
      }
    }
  }
}
function f9(v0) {
  if (v0 === null) {
    return 0n;
  } else {
    const v1 = v0.h;
    const v2 = v0.t;
    const v3 = f9(v2);
    if (v3 === OVERFLOW) return OVERFLOW;
    const v4 = natAdd(1n, v3);
    if (v4 === OVERFLOW) return OVERFLOW;
    return v4;
  }
}
function f10(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      const v5 = true;
      return v5;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v7 = f13(v1, v3);
      let v6;
      if (v7) {
        const v8 = f13(v2, v3);
        const v9 = (!v8);
        v6 = v9;
      } else {
        const v10 = false;
        v6 = v10;
      }
      if (v6) {
        const v11 = true;
        const v12 = f15(v2, v3, v11);
        const n1 = v4;
        const n2 = v1;
        const n3 = v12;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      } else {
        const v13 = false;
        return v13;
      }
    }
  }
}
function f11(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      return v1;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      const v4 = f30(v2, v3, v1);
      const n1 = v3;
      const n2 = v4;
      v0 = n1;
      v1 = n2;
      continue;
    }
  }
}
function f12(v0) {
  if (v0 === null) {
    const v6 = null;
    return v6;
  } else {
    const v1 = v0.h;
    const v2 = v0.t;
    {
      const v3 = v1.f0;
      const v4 = v1.f1;
      const v5 = v1.f2;
      const v7 = f12(v2);
      const v8 = f32(v5);
      const v9 = f31(v7, v8);
      return v9;
    }
  }
}
function f13(v0, v1) {
  const v3 = f33(v0, v1);
  if (v3.c === 0) {
    const v4 = false;
    return v4;
  } else {
    const v2 = v3.f0;
    return v2;
  }
}
function f14(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      const v9 = false;
      return v9;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      if (v2.c === 0) {
        const v4 = v2.f0;
        const v5 = v2.f1;
        const v6 = v2.f2;
        const v10 = (v6 === v1);
        if (v10) {
          const v11 = true;
          return v11;
        } else {
          const n1 = v3;
          const n2 = v1;
          v0 = n1;
          v1 = n2;
          continue;
        }
      } else {
        const v7 = v2.f0;
        const v8 = v2.f1;
        const n3 = v3;
        const n4 = v1;
        v0 = n3;
        v1 = n4;
        continue;
      }
    }
  }
}
function f15(v0, v1, v2) {
  const v3 = f34(24n, v0, v1, v2);
  return v3;
}
function f16(v0, v1, v2) {
  if (v0 === null) {
    const v5 = false;
    return v5;
  } else {
    const v3 = v0.h;
    const v4 = v0.t;
    const v6 = f13(v1, v3);
    if (v6) {
      const v7 = f35(v4, v1, v2);
      return v7;
    } else {
      const v8 = false;
      return v8;
    }
  }
}
function f17(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      const v5 = true;
      return v5;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v7 = f13(v1, v3);
      let v6;
      if (v7) {
        const v8 = f14(v2, v3);
        const v9 = (!v8);
        v6 = v9;
      } else {
        const v10 = false;
        v6 = v10;
      }
      if (v6) {
        const v11 = false;
        return v11;
      } else {
        const n1 = v4;
        const n2 = v1;
        const n3 = v2;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      }
    }
  }
}
function f18(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      return v2;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      if (v3.c === 0) {
        const v5 = v3.f0;
        const v6 = v3.f1;
        const v7 = v3.f2;
        const n1 = v4;
        const n2 = v1;
        const n3 = v2;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      } else {
        const v8 = v3.f0;
        const v9 = v3.f1;
        const v10 = f19(v9, v1, v2);
        const n4 = v4;
        const n5 = v1;
        const n6 = v10;
        v0 = n4;
        v1 = n5;
        v2 = n6;
        continue;
      }
    }
  }
}
function f19(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      return v2;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v5 = f13(v1, v3);
      if (v5) {
        const v6 = true;
        const v7 = f15(v2, v3, v6);
        const n1 = v4;
        const n2 = v1;
        const n3 = v7;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      } else {
        const n4 = v4;
        const n5 = v1;
        const n6 = v2;
        v0 = n4;
        v1 = n5;
        v2 = n6;
        continue;
      }
    }
  }
}
function f20(v0, v1) {
  if (v0 === null) {
    const v9 = null;
    return v9;
  } else {
    const v2 = v0.h;
    const v3 = v0.t;
    if (v2.c === 1) {
      const v4 = v2.f0;
      const v5 = v2.f1;
      const v10 = f20(v3, v1);
      const v11 = cons(v2, v10);
      return v11;
    } else {
      const v6 = v2.f0;
      const v7 = v2.f1;
      const v8 = v2.f2;
      const v12 = f13(v1, v8);
      if (v12) {
        const v13 = f20(v3, v1);
        const v14 = cons(v2, v13);
        return v14;
      } else {
        const v15 = f20(v3, v1);
        return v15;
      }
    }
  }
}
function f21(v0, v1) {
  if (v0 === null) {
    const v6 = null;
    return v6;
  } else {
    const v2 = v0.h;
    const v3 = v0.t;
    {
      const v4 = v2.f0;
      const v5 = v2.f1;
      const v8 = f13(v1, v4);
      let v7;
      if (v8) {
        const v9 = f13(v1, v5);
        v7 = v9;
      } else {
        const v10 = false;
        v7 = v10;
      }
      if (v7) {
        const v11 = f21(v3, v1);
        const v12 = cons(v2, v11);
        return v12;
      } else {
        const v13 = f21(v3, v1);
        return v13;
      }
    }
  }
}
function f22(v0) {
  if (v0 === null) {
    const v6 = null;
    return v6;
  } else {
    const v1 = v0.h;
    const v2 = v0.t;
    {
      const v3 = v1.f0;
      const v4 = v1.f1;
      const v5 = v1.f2;
      const v7 = f22(v2);
      const v8 = f36(v4, v7);
      return v8;
    }
  }
}
function f23(v0, v1, v2) {
  const v3 = f37(24n, v0, v1, v2);
  return v3;
}
function f24(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      return v1;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      const v4 = f39(v2);
      const v5 = f38(v1, v4, v2);
      const n1 = v3;
      const n2 = v5;
      v0 = n1;
      v1 = n2;
      continue;
    }
  }
}
function f25() {
  const v1 = Object.freeze({ c: 0 });
  return v1;
}
function f26(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      return v1;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      {
        const v4 = v2.f0;
        const v5 = v2.f1;
        const v6 = v2.f2;
        const v7 = f40(v5, v1);
        const n1 = v3;
        const n2 = v7;
        v0 = n1;
        v1 = n2;
        continue;
      }
    }
  }
}
function f27() {
  const v1 = Object.freeze({ c: 0 });
  return v1;
}
function f28(v0, v1, v2, v3, v4, v5, v6) {
  if (v6.c === 0) {
    const v7 = v6.f0;
    const v20 = null;
    const v21 = f41(v7, v20, v2, v3, v4, v5);
    if (v21 === OVERFLOW) return OVERFLOW;
    if (v21.c === 1) {
      const v8 = v21.f0;
      const v22 = Object.freeze({ c: 1, f0: v8 });
      return v22;
    } else {
      const v9 = v21.f0;
      const v23 = f42(v9, v0);
      return v23;
    }
  } else {
    const v10 = v6.f0;
    const v11 = v6.f1;
    const v24 = f43(v1);
    if (v24 === OVERFLOW) return OVERFLOW;
    const v12 = v24;
    const v25 = f9(v10);
    if (v25 === OVERFLOW) return OVERFLOW;
    const v13 = v25;
    const v26 = f27();
    const v27 = f44(v1, 0n, v26);
    if (v27 === OVERFLOW) return OVERFLOW;
    const v14 = v27;
    const v28 = f46();
    const v29 = f45(v10, 0n, v28);
    if (v29 === OVERFLOW) return OVERFLOW;
    const v15 = v29;
    const v30 = null;
    const v31 = f27();
    const v32 = Object.freeze({ c: 0, f0: 0n, f1: v30, f2: v31, f3: 0n });
    const v16 = v32;
    const v33 = Object.freeze({ c: 0, f0: v12, f1: v13, f2: v14, f3: v15, f4: v2, f5: v3, f6: v4, f7: v5 });
    const v17 = v33;
    const v34 = f47(v11, v16, v17);
    if (v34 === OVERFLOW) return OVERFLOW;
    if (v34.c === 1) {
      const v18 = v34.f0;
      const v35 = Object.freeze({ c: 1, f0: v18 });
      return v35;
    } else {
      const v19 = v34.f0;
      const v36 = f42(v19, v0);
      return v36;
    }
  }
}
function f29(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      return v1;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      const v4 = true;
      const v5 = f15(v1, v2, v4);
      const n1 = v3;
      const n2 = v5;
      v0 = n1;
      v1 = n2;
      continue;
    }
  }
}
function f30(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v1 === null) {
      return v2;
    } else {
      const v3 = v1.h;
      const v4 = v1.t;
      const v5 = Object.freeze({ c: 0, f0: v0, f1: v3 });
      const v6 = cons(v5, v2);
      const n1 = v0;
      const n2 = v4;
      const n3 = v6;
      v0 = n1;
      v1 = n2;
      v2 = n3;
      continue;
    }
  }
}
function f31(v0, v1) {
  if (v0 === null) {
    return v1;
  } else {
    const v2 = v0.h;
    const v3 = v0.t;
    const v4 = f31(v3, v1);
    const v5 = cons(v2, v4);
    return v5;
  }
}
function f32(v0) {
  const v1 = null;
  const v2 = f48(v0, v1);
  return v2;
}
function f33(v0, v1) {
  const v2 = f49(24n, v0, v1);
  return v2;
}
function f34(v0, v1, v2, v3) {
  if (v0 === 0n) {
    return v1;
  } else {
    const v4 = (v0 - 1n);
    if (v1.c === 0) {
      const v8 = (v2 === 0n);
      if (v8) {
        const v9 = some(v3);
        const v10 = Object.freeze({ c: 0 });
        const v11 = Object.freeze({ c: 0 });
        const v12 = Object.freeze({ c: 1, f0: v9, f1: v10, f2: v11 });
        return v12;
      } else {
        const v13 = natRem(v2, 2n, 0n);
        const v14 = (v13 === 0n);
        if (v14) {
          const v15 = NONE;
          const v16 = Object.freeze({ c: 0 });
          const v17 = natQuot(v2, 2n, 0n);
          const v18 = f34(v4, v16, v17, v3);
          const v19 = Object.freeze({ c: 0 });
          const v20 = Object.freeze({ c: 1, f0: v15, f1: v18, f2: v19 });
          return v20;
        } else {
          const v21 = NONE;
          const v22 = Object.freeze({ c: 0 });
          const v23 = Object.freeze({ c: 0 });
          const v24 = natQuot(v2, 2n, 0n);
          const v25 = f34(v4, v23, v24, v3);
          const v26 = Object.freeze({ c: 1, f0: v21, f1: v22, f2: v25 });
          return v26;
        }
      }
    } else {
      const v5 = v1.f0;
      const v6 = v1.f1;
      const v7 = v1.f2;
      const v27 = (v2 === 0n);
      if (v27) {
        const v28 = some(v3);
        const v29 = Object.freeze({ c: 1, f0: v28, f1: v6, f2: v7 });
        return v29;
      } else {
        const v30 = natRem(v2, 2n, 0n);
        const v31 = (v30 === 0n);
        if (v31) {
          const v32 = natQuot(v2, 2n, 0n);
          const v33 = f34(v4, v6, v32, v3);
          const v34 = Object.freeze({ c: 1, f0: v5, f1: v33, f2: v7 });
          return v34;
        } else {
          const v35 = natQuot(v2, 2n, 0n);
          const v36 = f34(v4, v7, v35, v3);
          const v37 = Object.freeze({ c: 1, f0: v5, f1: v6, f2: v36 });
          return v37;
        }
      }
    }
  }
}
function f35(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      const v5 = true;
      return v5;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v7 = f13(v1, v3);
      let v6;
      if (v7) {
        const v8 = true;
        v6 = v8;
      } else {
        const v9 = f13(v2, v3);
        v6 = v9;
      }
      if (v6) {
        const n1 = v4;
        const n2 = v1;
        const n3 = v2;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      } else {
        const v10 = false;
        return v10;
      }
    }
  }
}
function f36(v0, v1) {
  if (v0 === null) {
    return v1;
  } else {
    const v2 = v0.h;
    const v3 = v0.t;
    const v4 = f36(v3, v1);
    const v5 = cons(v2, v4);
    return v5;
  }
}
function f37(v0, v1, v2, v3) {
  if (v0 === 0n) {
    return v1;
  } else {
    const v4 = (v0 - 1n);
    if (v1.c === 0) {
      const v8 = (v2 === 0n);
      if (v8) {
        const v9 = some(v3);
        const v10 = Object.freeze({ c: 0 });
        const v11 = Object.freeze({ c: 0 });
        const v12 = Object.freeze({ c: 1, f0: v9, f1: v10, f2: v11 });
        return v12;
      } else {
        const v13 = natRem(v2, 2n, 0n);
        const v14 = (v13 === 0n);
        if (v14) {
          const v15 = NONE;
          const v16 = Object.freeze({ c: 0 });
          const v17 = natQuot(v2, 2n, 0n);
          const v18 = f37(v4, v16, v17, v3);
          const v19 = Object.freeze({ c: 0 });
          const v20 = Object.freeze({ c: 1, f0: v15, f1: v18, f2: v19 });
          return v20;
        } else {
          const v21 = NONE;
          const v22 = Object.freeze({ c: 0 });
          const v23 = Object.freeze({ c: 0 });
          const v24 = natQuot(v2, 2n, 0n);
          const v25 = f37(v4, v23, v24, v3);
          const v26 = Object.freeze({ c: 1, f0: v21, f1: v22, f2: v25 });
          return v26;
        }
      }
    } else {
      const v5 = v1.f0;
      const v6 = v1.f1;
      const v7 = v1.f2;
      const v27 = (v2 === 0n);
      if (v27) {
        const v28 = some(v3);
        const v29 = Object.freeze({ c: 1, f0: v28, f1: v6, f2: v7 });
        return v29;
      } else {
        const v30 = natRem(v2, 2n, 0n);
        const v31 = (v30 === 0n);
        if (v31) {
          const v32 = natQuot(v2, 2n, 0n);
          const v33 = f37(v4, v6, v32, v3);
          const v34 = Object.freeze({ c: 1, f0: v5, f1: v33, f2: v7 });
          return v34;
        } else {
          const v35 = natQuot(v2, 2n, 0n);
          const v36 = f37(v4, v7, v35, v3);
          const v37 = Object.freeze({ c: 1, f0: v5, f1: v6, f2: v36 });
          return v37;
        }
      }
    }
  }
}
function f38(v0, v1, v2) {
  const v3 = f50(24n, v0, v1, v2);
  return v3;
}
function f39(v0) {
  if (v0.c === 0) {
    const v1 = v0.f0;
    const v2 = v0.f1;
    const v3 = v0.f2;
    return v1;
  } else {
    const v4 = v0.f0;
    const v5 = v0.f1;
    return v4;
  }
}
function f40(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      return v1;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      {
        const v4 = v2.f0;
        const v5 = v2.f1;
        const v6 = f51(v1, v4, v5);
        const n1 = v3;
        const n2 = v6;
        v0 = n1;
        v1 = n2;
        continue;
      }
    }
  }
}
function f41(p0, p1, p2, p3, p4, p5) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  let v3 = p3;
  let v4 = p4;
  let v5 = p5;
  for (;;) {
    if (v0 === null) {
      const v10 = Object.freeze({ c: 0, f0: v1 });
      return v10;
    } else {
      const v6 = v0.h;
      const v7 = v0.t;
      const v11 = f52(v6, v1, v2, v3, v4, v5);
      if (v11 === OVERFLOW) return OVERFLOW;
      if (v11.c === 1) {
        const v8 = v11.f0;
        const v12 = Object.freeze({ c: 1, f0: v8 });
        return v12;
      } else {
        const v9 = v11.f0;
        const n1 = v7;
        const n2 = v9;
        const n3 = v2;
        const n4 = v3;
        const n5 = v4;
        const n6 = v5;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        v3 = n4;
        v4 = n5;
        v5 = n6;
        continue;
      }
    }
  }
}
function f42(v0, v1) {
  if (v0 === null) {
    const v6 = Object.freeze({ c: 1, f0: 7n });
    return v6;
  } else {
    const v2 = v0.h;
    const v3 = v0.t;
    if (v3 === null) {
      const v7 = f53(v2, v1);
      if (v7) {
        const v8 = Object.freeze({ c: 0 });
        return v8;
      } else {
        const v9 = Object.freeze({ c: 1, f0: 8n });
        return v9;
      }
    } else {
      const v4 = v3.h;
      const v5 = v3.t;
      const v10 = Object.freeze({ c: 1, f0: 7n });
      return v10;
    }
  }
}
function f43(v0) {
  if (v0 === null) {
    return 0n;
  } else {
    const v1 = v0.h;
    const v2 = v0.t;
    const v3 = f43(v2);
    if (v3 === OVERFLOW) return OVERFLOW;
    const v4 = natAdd(1n, v3);
    if (v4 === OVERFLOW) return OVERFLOW;
    return v4;
  }
}
function f44(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      return v2;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v5 = natAdd(v1, 1n);
      if (v5 === OVERFLOW) return OVERFLOW;
      const v6 = f55(v3);
      const v7 = f54(v2, v1, v6);
      const n1 = v4;
      const n2 = v5;
      const n3 = v7;
      v0 = n1;
      v1 = n2;
      v2 = n3;
      continue;
    }
  }
}
function f45(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      return v2;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v5 = natAdd(v1, 1n);
      if (v5 === OVERFLOW) return OVERFLOW;
      const v6 = f56(v2, v1, v3);
      const n1 = v4;
      const n2 = v5;
      const n3 = v6;
      v0 = n1;
      v1 = n2;
      v2 = n3;
      continue;
    }
  }
}
function f46() {
  const v1 = Object.freeze({ c: 0 });
  return v1;
}
function f47(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      const v7 = f57(v1);
      return v7;
    } else {
      const v3 = v0.h;
      const v4 = v0.t;
      const v8 = f58(v3, v1, v2);
      if (v8 === OVERFLOW) return OVERFLOW;
      if (v8.c === 1) {
        const v5 = v8.f0;
        const v9 = Object.freeze({ c: 1, f0: v5 });
        return v9;
      } else {
        const v6 = v8.f0;
        const n1 = v4;
        const n2 = v6;
        const n3 = v2;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      }
    }
  }
}
function f48(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      return v1;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      const v4 = cons(v2, v1);
      const n1 = v3;
      const n2 = v4;
      v0 = n1;
      v1 = n2;
      continue;
    }
  }
}
function f49(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === 0n) {
      const v7 = NONE;
      return v7;
    } else {
      const v3 = (v0 - 1n);
      if (v1.c === 0) {
        const v8 = NONE;
        return v8;
      } else {
        const v4 = v1.f0;
        const v5 = v1.f1;
        const v6 = v1.f2;
        const v9 = (v2 === 0n);
        if (v9) {
          return v4;
        } else {
          const v10 = natRem(v2, 2n, 0n);
          const v11 = (v10 === 0n);
          if (v11) {
            const v12 = natQuot(v2, 2n, 0n);
            const n1 = v3;
            const n2 = v5;
            const n3 = v12;
            v0 = n1;
            v1 = n2;
            v2 = n3;
            continue;
          } else {
            const v13 = natQuot(v2, 2n, 0n);
            const n4 = v3;
            const n5 = v6;
            const n6 = v13;
            v0 = n4;
            v1 = n5;
            v2 = n6;
            continue;
          }
        }
      }
    }
  }
}
function f50(v0, v1, v2, v3) {
  if (v0 === 0n) {
    return v1;
  } else {
    const v4 = (v0 - 1n);
    if (v1.c === 0) {
      const v8 = (v2 === 0n);
      if (v8) {
        const v9 = some(v3);
        const v10 = Object.freeze({ c: 0 });
        const v11 = Object.freeze({ c: 0 });
        const v12 = Object.freeze({ c: 1, f0: v9, f1: v10, f2: v11 });
        return v12;
      } else {
        const v13 = natRem(v2, 2n, 0n);
        const v14 = (v13 === 0n);
        if (v14) {
          const v15 = NONE;
          const v16 = Object.freeze({ c: 0 });
          const v17 = natQuot(v2, 2n, 0n);
          const v18 = f50(v4, v16, v17, v3);
          const v19 = Object.freeze({ c: 0 });
          const v20 = Object.freeze({ c: 1, f0: v15, f1: v18, f2: v19 });
          return v20;
        } else {
          const v21 = NONE;
          const v22 = Object.freeze({ c: 0 });
          const v23 = Object.freeze({ c: 0 });
          const v24 = natQuot(v2, 2n, 0n);
          const v25 = f50(v4, v23, v24, v3);
          const v26 = Object.freeze({ c: 1, f0: v21, f1: v22, f2: v25 });
          return v26;
        }
      }
    } else {
      const v5 = v1.f0;
      const v6 = v1.f1;
      const v7 = v1.f2;
      const v27 = (v2 === 0n);
      if (v27) {
        const v28 = some(v3);
        const v29 = Object.freeze({ c: 1, f0: v28, f1: v6, f2: v7 });
        return v29;
      } else {
        const v30 = natRem(v2, 2n, 0n);
        const v31 = (v30 === 0n);
        if (v31) {
          const v32 = natQuot(v2, 2n, 0n);
          const v33 = f50(v4, v6, v32, v3);
          const v34 = Object.freeze({ c: 1, f0: v5, f1: v33, f2: v7 });
          return v34;
        } else {
          const v35 = natQuot(v2, 2n, 0n);
          const v36 = f50(v4, v7, v35, v3);
          const v37 = Object.freeze({ c: 1, f0: v5, f1: v6, f2: v36 });
          return v37;
        }
      }
    }
  }
}
function f51(v0, v1, v2) {
  const v7 = (v1 <= v2);
  let v6;
  if (v7) {
    v6 = v1;
  } else {
    v6 = v2;
  }
  const v3 = v6;
  const v9 = (v1 <= v2);
  let v8;
  if (v9) {
    v8 = v2;
  } else {
    v8 = v1;
  }
  const v4 = v8;
  const v10 = f59(v0, v3);
  if (v10.c === 0) {
    const v11 = null;
    const v12 = cons(v4, v11);
    const v13 = f54(v0, v3, v12);
    return v13;
  } else {
    const v5 = v10.f0;
    const v14 = f60(v4, v5);
    if (v14) {
      return v0;
    } else {
      const v15 = cons(v4, v5);
      const v16 = f54(v0, v3, v15);
      return v16;
    }
  }
}
function f52(v0, v1, v2, v3, v4, v5) {
  const v8 = (v0 === 0n);
  if (v8) {
    const v9 = Object.freeze({ c: 1, f0: 1n });
    return v9;
  } else {
    const v10 = f61(v2, v0);
    if (v10.c === 1) {
      const v6 = v10.f0;
      const v11 = f55(v6);
      const v12 = cons(v11, v1);
      const v13 = Object.freeze({ c: 0, f0: v12 });
      return v13;
    } else {
      const v14 = f62(v3, v0);
      if (v14.c === 0) {
        const v15 = Object.freeze({ c: 1, f0: 2n });
        return v15;
      } else {
        const v7 = v14.f0;
        const v16 = f63(v7, v1, v4, v5);
        if (v16 === OVERFLOW) return OVERFLOW;
        return v16;
      }
    }
  }
}
function f53(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      if (v1 === null) {
        const v8 = true;
        return v8;
      } else {
        const v2 = v1.h;
        const v3 = v1.t;
        const v9 = false;
        return v9;
      }
    } else {
      const v4 = v0.h;
      const v5 = v0.t;
      if (v1 === null) {
        const v10 = false;
        return v10;
      } else {
        const v6 = v1.h;
        const v7 = v1.t;
        const v11 = (v4 === v6);
        if (v11) {
          const n1 = v5;
          const n2 = v7;
          v0 = n1;
          v1 = n2;
          continue;
        } else {
          const v12 = false;
          return v12;
        }
      }
    }
  }
}
function f54(v0, v1, v2) {
  const v3 = f64(24n, v0, v1, v2);
  return v3;
}
function f55(v0) {
  if (v0.c === 0) {
    const v1 = v0.f0;
    const v2 = v0.f1;
    const v3 = v0.f2;
    const v6 = null;
    const v7 = cons(v3, v6);
    const v8 = cons(v2, v7);
    return v8;
  } else {
    const v4 = v0.f0;
    const v5 = v0.f1;
    return v5;
  }
}
function f56(v0, v1, v2) {
  const v3 = f65(24n, v0, v1, v2);
  return v3;
}
function f57(v0) {
  {
    const v1 = v0.f0;
    const v2 = v0.f1;
    const v3 = v0.f2;
    const v4 = v0.f3;
    const v5 = (v1 === 0n);
    if (v5) {
      const v6 = Object.freeze({ c: 0, f0: v2 });
      return v6;
    } else {
      const v7 = Object.freeze({ c: 1, f0: 9n });
      return v7;
    }
  }
}
function f58(v0, v1, v2) {
  {
    const v3 = v1.f0;
    const v4 = v1.f1;
    const v5 = v1.f2;
    const v6 = v1.f3;
    {
      const v7 = v2.f0;
      const v8 = v2.f1;
      const v9 = v2.f2;
      const v10 = v2.f3;
      const v11 = v2.f4;
      const v12 = v2.f5;
      const v13 = v2.f6;
      const v14 = v2.f7;
      const v20 = f66(v0);
      if (v20) {
        const v21 = Object.freeze({ c: 0, f0: v1 });
        return v21;
      } else {
        const v22 = (v0 === 63n);
        if (v22) {
          const v23 = Object.freeze({ c: 1, f0: 1n });
          return v23;
        } else {
          const v25 = (65n <= v0);
          let v24;
          if (v25) {
            const v26 = (v0 <= 84n);
            v24 = v26;
          } else {
            const v27 = false;
            v24 = v27;
          }
          if (v24) {
            const v28 = natMul(v3, 20n);
            if (v28 === OVERFLOW) return OVERFLOW;
            const v29 = natSub(v0, 64n);
            const v30 = natAdd(v28, v29);
            if (v30 === OVERFLOW) return OVERFLOW;
            const v15 = v30;
            const v31 = f67(v15, v7, v8, v6, v9, v10, v5, v4, v11, v12, v13, v14);
            if (v31 === OVERFLOW) return OVERFLOW;
            if (v31.c === 1) {
              const v16 = v31.f0;
              const v32 = Object.freeze({ c: 1, f0: v16 });
              return v32;
            } else {
              const v17 = v31.f0;
              const v33 = Object.freeze({ c: 0, f0: 0n, f1: v17, f2: v5, f3: v6 });
              const v34 = Object.freeze({ c: 0, f0: v33 });
              return v34;
            }
          } else {
            const v36 = (85n <= v0);
            let v35;
            if (v36) {
              const v37 = (v0 <= 89n);
              v35 = v37;
            } else {
              const v38 = false;
              v35 = v38;
            }
            if (v35) {
              const v39 = natMul(v3, 5n);
              if (v39 === OVERFLOW) return OVERFLOW;
              const v40 = natSub(v0, 84n);
              const v41 = natAdd(v39, v40);
              if (v41 === OVERFLOW) return OVERFLOW;
              const v42 = Object.freeze({ c: 0, f0: v41, f1: v4, f2: v5, f3: v6 });
              const v43 = Object.freeze({ c: 0, f0: v42 });
              return v43;
            } else {
              const v44 = (v0 === 90n);
              if (v44) {
                const v45 = (v3 === 0n);
                if (v45) {
                  if (v4 === null) {
                    const v46 = Object.freeze({ c: 1, f0: 10n });
                    return v46;
                  } else {
                    const v18 = v4.h;
                    const v19 = v4.t;
                    const v47 = f54(v5, v6, v18);
                    const v48 = natAdd(v6, 1n);
                    if (v48 === OVERFLOW) return OVERFLOW;
                    const v49 = Object.freeze({ c: 0, f0: 0n, f1: v4, f2: v47, f3: v48 });
                    const v50 = Object.freeze({ c: 0, f0: v49 });
                    return v50;
                  }
                } else {
                  const v51 = Object.freeze({ c: 1, f0: 10n });
                  return v51;
                }
              } else {
                const v52 = Object.freeze({ c: 1, f0: 9n });
                return v52;
              }
            }
          }
        }
      }
    }
  }
}
function f59(v0, v1) {
  const v2 = f68(24n, v0, v1);
  return v2;
}
function f60(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v1 === null) {
      const v4 = false;
      return v4;
    } else {
      const v2 = v1.h;
      const v3 = v1.t;
      const v5 = (v0 === v2);
      if (v5) {
        const v6 = true;
        return v6;
      } else {
        const n1 = v0;
        const n2 = v3;
        v0 = n1;
        v1 = n2;
        continue;
      }
    }
  }
}
function f61(v0, v1) {
  const v2 = f69(24n, v0, v1);
  return v2;
}
function f62(v0, v1) {
  const v2 = f70(24n, v0, v1);
  return v2;
}
function f63(v0, v1, v2, v3) {
  {
    const v4 = v0.f0;
    const v5 = v0.f1;
    const v6 = v0.f2;
    const v7 = v0.f3;
    const v8 = v0.f4;
    const v14 = f43(v7);
    if (v14 === OVERFLOW) return OVERFLOW;
    const v9 = v14;
    const v15 = null;
    const v16 = f71(v9, v1, v15);
    if (v16.c === 0) {
      const v17 = Object.freeze({ c: 1, f0: 3n });
      return v17;
    } else {
      const v10 = v16.f0;
      {
        const v11 = v10.f0;
        const v12 = v10.f1;
        const v18 = null;
        const v19 = f72(v7, v11, v18);
        if (v19.c === 0) {
          const v20 = Object.freeze({ c: 1, f0: 4n });
          return v20;
        } else {
          const v13 = v19.f0;
          const v21 = f73(v7, v11, v13);
          if (v21) {
            const v22 = f74(v8, v13, v2, v3);
            if (v22) {
              const v23 = f75(v13, v6);
              const v24 = cons(v23, v12);
              const v25 = Object.freeze({ c: 0, f0: v24 });
              return v25;
            } else {
              const v26 = Object.freeze({ c: 1, f0: 6n });
              return v26;
            }
          } else {
            const v27 = Object.freeze({ c: 1, f0: 5n });
            return v27;
          }
        }
      }
    }
  }
}
function f64(v0, v1, v2, v3) {
  if (v0 === 0n) {
    return v1;
  } else {
    const v4 = (v0 - 1n);
    if (v1.c === 0) {
      const v8 = (v2 === 0n);
      if (v8) {
        const v9 = some(v3);
        const v10 = Object.freeze({ c: 0 });
        const v11 = Object.freeze({ c: 0 });
        const v12 = Object.freeze({ c: 1, f0: v9, f1: v10, f2: v11 });
        return v12;
      } else {
        const v13 = natRem(v2, 2n, 0n);
        const v14 = (v13 === 0n);
        if (v14) {
          const v15 = NONE;
          const v16 = Object.freeze({ c: 0 });
          const v17 = natQuot(v2, 2n, 0n);
          const v18 = f64(v4, v16, v17, v3);
          const v19 = Object.freeze({ c: 0 });
          const v20 = Object.freeze({ c: 1, f0: v15, f1: v18, f2: v19 });
          return v20;
        } else {
          const v21 = NONE;
          const v22 = Object.freeze({ c: 0 });
          const v23 = Object.freeze({ c: 0 });
          const v24 = natQuot(v2, 2n, 0n);
          const v25 = f64(v4, v23, v24, v3);
          const v26 = Object.freeze({ c: 1, f0: v21, f1: v22, f2: v25 });
          return v26;
        }
      }
    } else {
      const v5 = v1.f0;
      const v6 = v1.f1;
      const v7 = v1.f2;
      const v27 = (v2 === 0n);
      if (v27) {
        const v28 = some(v3);
        const v29 = Object.freeze({ c: 1, f0: v28, f1: v6, f2: v7 });
        return v29;
      } else {
        const v30 = natRem(v2, 2n, 0n);
        const v31 = (v30 === 0n);
        if (v31) {
          const v32 = natQuot(v2, 2n, 0n);
          const v33 = f64(v4, v6, v32, v3);
          const v34 = Object.freeze({ c: 1, f0: v5, f1: v33, f2: v7 });
          return v34;
        } else {
          const v35 = natQuot(v2, 2n, 0n);
          const v36 = f64(v4, v7, v35, v3);
          const v37 = Object.freeze({ c: 1, f0: v5, f1: v6, f2: v36 });
          return v37;
        }
      }
    }
  }
}
function f65(v0, v1, v2, v3) {
  if (v0 === 0n) {
    return v1;
  } else {
    const v4 = (v0 - 1n);
    if (v1.c === 0) {
      const v8 = (v2 === 0n);
      if (v8) {
        const v9 = some(v3);
        const v10 = Object.freeze({ c: 0 });
        const v11 = Object.freeze({ c: 0 });
        const v12 = Object.freeze({ c: 1, f0: v9, f1: v10, f2: v11 });
        return v12;
      } else {
        const v13 = natRem(v2, 2n, 0n);
        const v14 = (v13 === 0n);
        if (v14) {
          const v15 = NONE;
          const v16 = Object.freeze({ c: 0 });
          const v17 = natQuot(v2, 2n, 0n);
          const v18 = f65(v4, v16, v17, v3);
          const v19 = Object.freeze({ c: 0 });
          const v20 = Object.freeze({ c: 1, f0: v15, f1: v18, f2: v19 });
          return v20;
        } else {
          const v21 = NONE;
          const v22 = Object.freeze({ c: 0 });
          const v23 = Object.freeze({ c: 0 });
          const v24 = natQuot(v2, 2n, 0n);
          const v25 = f65(v4, v23, v24, v3);
          const v26 = Object.freeze({ c: 1, f0: v21, f1: v22, f2: v25 });
          return v26;
        }
      }
    } else {
      const v5 = v1.f0;
      const v6 = v1.f1;
      const v7 = v1.f2;
      const v27 = (v2 === 0n);
      if (v27) {
        const v28 = some(v3);
        const v29 = Object.freeze({ c: 1, f0: v28, f1: v6, f2: v7 });
        return v29;
      } else {
        const v30 = natRem(v2, 2n, 0n);
        const v31 = (v30 === 0n);
        if (v31) {
          const v32 = natQuot(v2, 2n, 0n);
          const v33 = f65(v4, v6, v32, v3);
          const v34 = Object.freeze({ c: 1, f0: v5, f1: v33, f2: v7 });
          return v34;
        } else {
          const v35 = natQuot(v2, 2n, 0n);
          const v36 = f65(v4, v7, v35, v3);
          const v37 = Object.freeze({ c: 1, f0: v5, f1: v6, f2: v36 });
          return v37;
        }
      }
    }
  }
}
function f66(v0) {
  const v1 = (v0 === 32n);
  if (v1) {
    const v2 = true;
    return v2;
  } else {
    const v3 = (v0 === 9n);
    if (v3) {
      const v4 = true;
      return v4;
    } else {
      const v5 = (v0 === 10n);
      if (v5) {
        const v6 = true;
        return v6;
      } else {
        const v7 = (v0 === 12n);
        if (v7) {
          const v8 = true;
          return v8;
        } else {
          const v9 = (v0 === 13n);
          return v9;
        }
      }
    }
  }
}
function f67(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11) {
  const v15 = (v0 === 0n);
  if (v15) {
    const v16 = Object.freeze({ c: 1, f0: 9n });
    return v16;
  } else {
    const v17 = (v0 <= v1);
    if (v17) {
      const v18 = natSub(v0, 1n);
      const v19 = f59(v4, v18);
      if (v19.c === 0) {
        const v20 = Object.freeze({ c: 1, f0: 9n });
        return v20;
      } else {
        const v12 = v19.f0;
        const v21 = cons(v12, v7);
        const v22 = Object.freeze({ c: 0, f0: v21 });
        return v22;
      }
    } else {
      const v23 = natAdd(v1, v2);
      if (v23 === OVERFLOW) return OVERFLOW;
      const v24 = (v0 <= v23);
      if (v24) {
        const v25 = natAdd(v1, 1n);
        if (v25 === OVERFLOW) return OVERFLOW;
        const v26 = natSub(v0, v25);
        const v27 = f76(v5, v26);
        if (v27.c === 0) {
          const v28 = Object.freeze({ c: 1, f0: 9n });
          return v28;
        } else {
          const v13 = v27.f0;
          const v29 = f52(v13, v7, v8, v9, v10, v11);
          if (v29 === OVERFLOW) return OVERFLOW;
          return v29;
        }
      } else {
        const v30 = natAdd(v1, v2);
        if (v30 === OVERFLOW) return OVERFLOW;
        const v31 = natAdd(v30, v3);
        if (v31 === OVERFLOW) return OVERFLOW;
        const v32 = (v0 <= v31);
        if (v32) {
          const v33 = natAdd(v1, v2);
          if (v33 === OVERFLOW) return OVERFLOW;
          const v34 = natAdd(v33, 1n);
          if (v34 === OVERFLOW) return OVERFLOW;
          const v35 = natSub(v0, v34);
          const v36 = f59(v6, v35);
          if (v36.c === 0) {
            const v37 = Object.freeze({ c: 1, f0: 9n });
            return v37;
          } else {
            const v14 = v36.f0;
            const v38 = cons(v14, v7);
            const v39 = Object.freeze({ c: 0, f0: v38 });
            return v39;
          }
        } else {
          const v40 = Object.freeze({ c: 1, f0: 9n });
          return v40;
        }
      }
    }
  }
}
function f68(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === 0n) {
      const v7 = NONE;
      return v7;
    } else {
      const v3 = (v0 - 1n);
      if (v1.c === 0) {
        const v8 = NONE;
        return v8;
      } else {
        const v4 = v1.f0;
        const v5 = v1.f1;
        const v6 = v1.f2;
        const v9 = (v2 === 0n);
        if (v9) {
          return v4;
        } else {
          const v10 = natRem(v2, 2n, 0n);
          const v11 = (v10 === 0n);
          if (v11) {
            const v12 = natQuot(v2, 2n, 0n);
            const n1 = v3;
            const n2 = v5;
            const n3 = v12;
            v0 = n1;
            v1 = n2;
            v2 = n3;
            continue;
          } else {
            const v13 = natQuot(v2, 2n, 0n);
            const n4 = v3;
            const n5 = v6;
            const n6 = v13;
            v0 = n4;
            v1 = n5;
            v2 = n6;
            continue;
          }
        }
      }
    }
  }
}
function f69(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === 0n) {
      const v7 = NONE;
      return v7;
    } else {
      const v3 = (v0 - 1n);
      if (v1.c === 0) {
        const v8 = NONE;
        return v8;
      } else {
        const v4 = v1.f0;
        const v5 = v1.f1;
        const v6 = v1.f2;
        const v9 = (v2 === 0n);
        if (v9) {
          return v4;
        } else {
          const v10 = natRem(v2, 2n, 0n);
          const v11 = (v10 === 0n);
          if (v11) {
            const v12 = natQuot(v2, 2n, 0n);
            const n1 = v3;
            const n2 = v5;
            const n3 = v12;
            v0 = n1;
            v1 = n2;
            v2 = n3;
            continue;
          } else {
            const v13 = natQuot(v2, 2n, 0n);
            const n4 = v3;
            const n5 = v6;
            const n6 = v13;
            v0 = n4;
            v1 = n5;
            v2 = n6;
            continue;
          }
        }
      }
    }
  }
}
function f70(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === 0n) {
      const v7 = NONE;
      return v7;
    } else {
      const v3 = (v0 - 1n);
      if (v1.c === 0) {
        const v8 = NONE;
        return v8;
      } else {
        const v4 = v1.f0;
        const v5 = v1.f1;
        const v6 = v1.f2;
        const v9 = (v2 === 0n);
        if (v9) {
          return v4;
        } else {
          const v10 = natRem(v2, 2n, 0n);
          const v11 = (v10 === 0n);
          if (v11) {
            const v12 = natQuot(v2, 2n, 0n);
            const n1 = v3;
            const n2 = v5;
            const n3 = v12;
            v0 = n1;
            v1 = n2;
            v2 = n3;
            continue;
          } else {
            const v13 = natQuot(v2, 2n, 0n);
            const n4 = v3;
            const n5 = v6;
            const n6 = v13;
            v0 = n4;
            v1 = n5;
            v2 = n6;
            continue;
          }
        }
      }
    }
  }
}
function f71(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === 0n) {
      const v6 = Object.freeze({ c: 0, f0: v2, f1: v1 });
      const v7 = some(v6);
      return v7;
    } else {
      const v3 = (v0 - 1n);
      if (v1 === null) {
        const v8 = NONE;
        return v8;
      } else {
        const v4 = v1.h;
        const v5 = v1.t;
        const v9 = cons(v4, v2);
        const n1 = v3;
        const n2 = v5;
        const n3 = v9;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      }
    }
  }
}
function f72(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      if (v1 === null) {
        const v16 = some(v2);
        return v16;
      } else {
        const v3 = v1.h;
        const v4 = v1.t;
        const v17 = NONE;
        return v17;
      }
    } else {
      const v5 = v0.h;
      const v6 = v0.t;
      if (v1 === null) {
        const v18 = NONE;
        return v18;
      } else {
        const v7 = v1.h;
        const v8 = v1.t;
        if (v5.c === 0) {
          const v9 = v5.f0;
          const v10 = v5.f1;
          const v11 = v5.f2;
          if (v7 === null) {
            const v19 = NONE;
            return v19;
          } else {
            const v12 = v7.h;
            const v13 = v7.t;
            const v20 = (v12 === v10);
            if (v20) {
              const v21 = Object.freeze({ c: 0, f0: v11, f1: v13 });
              const v22 = cons(v21, v2);
              const n1 = v6;
              const n2 = v8;
              const n3 = v22;
              v0 = n1;
              v1 = n2;
              v2 = n3;
              continue;
            } else {
              const v23 = NONE;
              return v23;
            }
          }
        } else {
          const v14 = v5.f0;
          const v15 = v5.f1;
          const n4 = v6;
          const n5 = v8;
          const n6 = v2;
          v0 = n4;
          v1 = n5;
          v2 = n6;
          continue;
        }
      }
    }
  }
}
function f73(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === null) {
      if (v1 === null) {
        const v14 = true;
        return v14;
      } else {
        const v3 = v1.h;
        const v4 = v1.t;
        const v15 = false;
        return v15;
      }
    } else {
      const v5 = v0.h;
      const v6 = v0.t;
      if (v1 === null) {
        const v16 = false;
        return v16;
      } else {
        const v7 = v1.h;
        const v8 = v1.t;
        if (v5.c === 0) {
          const v9 = v5.f0;
          const v10 = v5.f1;
          const v11 = v5.f2;
          const n1 = v6;
          const n2 = v8;
          const n3 = v2;
          v0 = n1;
          v1 = n2;
          v2 = n3;
          continue;
        } else {
          const v12 = v5.f0;
          const v13 = v5.f1;
          const v17 = f75(v2, v13);
          const v18 = f53(v17, v7);
          if (v18) {
            const n4 = v6;
            const n5 = v8;
            const n6 = v2;
            v0 = n4;
            v1 = n5;
            v2 = n6;
            continue;
          } else {
            const v19 = false;
            return v19;
          }
        }
      }
    }
  }
}
function f74(p0, p1, p2, p3) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  let v3 = p3;
  for (;;) {
    if (v0 === null) {
      const v10 = true;
      return v10;
    } else {
      const v4 = v0.h;
      const v5 = v0.t;
      {
        const v6 = v4.f0;
        const v7 = v4.f1;
        const v11 = f78(v1, v6);
        const v12 = f77(v2, v11);
        const v8 = v12;
        const v13 = f78(v1, v7);
        const v14 = f77(v2, v13);
        const v9 = v14;
        const v15 = f79(v3, v8, v9);
        if (v15) {
          const n1 = v5;
          const n2 = v1;
          const n3 = v2;
          const n4 = v3;
          v0 = n1;
          v1 = n2;
          v2 = n3;
          v3 = n4;
          continue;
        } else {
          const v16 = false;
          return v16;
        }
      }
    }
  }
}
function f75(v0, v1) {
  if (v1 === null) {
    const v5 = null;
    return v5;
  } else {
    const v2 = v1.h;
    const v3 = v1.t;
    const v6 = f80(v0, v2);
    if (v6.c === 0) {
      const v7 = f75(v0, v3);
      const v8 = cons(v2, v7);
      return v8;
    } else {
      const v4 = v6.f0;
      const v9 = f75(v0, v3);
      const v10 = f81(v4, v9);
      return v10;
    }
  }
}
function f76(v0, v1) {
  const v2 = f82(24n, v0, v1);
  return v2;
}
function f77(v0, v1) {
  if (v1 === null) {
    const v4 = null;
    return v4;
  } else {
    const v2 = v1.h;
    const v3 = v1.t;
    const v5 = f13(v0, v2);
    if (v5) {
      const v6 = f77(v0, v3);
      const v7 = cons(v2, v6);
      return v7;
    } else {
      const v8 = f77(v0, v3);
      return v8;
    }
  }
}
function f78(v0, v1) {
  const v3 = f80(v0, v1);
  if (v3.c === 0) {
    const v4 = null;
    const v5 = cons(v1, v4);
    return v5;
  } else {
    const v2 = v3.f0;
    return v2;
  }
}
function f79(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v1 === null) {
      const v5 = true;
      return v5;
    } else {
      const v3 = v1.h;
      const v4 = v1.t;
      const v6 = f83(v0, v3, v2);
      if (v6) {
        const n1 = v0;
        const n2 = v4;
        const n3 = v2;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      } else {
        const v7 = false;
        return v7;
      }
    }
  }
}
function f80(p0, p1) {
  let v0 = p0;
  let v1 = p1;
  for (;;) {
    if (v0 === null) {
      const v6 = NONE;
      return v6;
    } else {
      const v2 = v0.h;
      const v3 = v0.t;
      {
        const v4 = v2.f0;
        const v5 = v2.f1;
        const v7 = (v4 === v1);
        if (v7) {
          const v8 = some(v5);
          return v8;
        } else {
          const n1 = v3;
          const n2 = v1;
          v0 = n1;
          v1 = n2;
          continue;
        }
      }
    }
  }
}
function f81(v0, v1) {
  if (v0 === null) {
    return v1;
  } else {
    const v2 = v0.h;
    const v3 = v0.t;
    const v4 = f81(v3, v1);
    const v5 = cons(v2, v4);
    return v5;
  }
}
function f82(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v0 === 0n) {
      const v7 = NONE;
      return v7;
    } else {
      const v3 = (v0 - 1n);
      if (v1.c === 0) {
        const v8 = NONE;
        return v8;
      } else {
        const v4 = v1.f0;
        const v5 = v1.f1;
        const v6 = v1.f2;
        const v9 = (v2 === 0n);
        if (v9) {
          return v4;
        } else {
          const v10 = natRem(v2, 2n, 0n);
          const v11 = (v10 === 0n);
          if (v11) {
            const v12 = natQuot(v2, 2n, 0n);
            const n1 = v3;
            const n2 = v5;
            const n3 = v12;
            v0 = n1;
            v1 = n2;
            v2 = n3;
            continue;
          } else {
            const v13 = natQuot(v2, 2n, 0n);
            const n4 = v3;
            const n5 = v6;
            const n6 = v13;
            v0 = n4;
            v1 = n5;
            v2 = n6;
            continue;
          }
        }
      }
    }
  }
}
function f83(p0, p1, p2) {
  let v0 = p0;
  let v1 = p1;
  let v2 = p2;
  for (;;) {
    if (v2 === null) {
      const v5 = true;
      return v5;
    } else {
      const v3 = v2.h;
      const v4 = v2.t;
      const v6 = f84(v0, v1, v3);
      if (v6) {
        const n1 = v0;
        const n2 = v1;
        const n3 = v4;
        v0 = n1;
        v1 = n2;
        v2 = n3;
        continue;
      } else {
        const v7 = false;
        return v7;
      }
    }
  }
}
function f84(v0, v1, v2) {
  const v6 = (v1 === v2);
  if (v6) {
    const v7 = false;
    return v7;
  } else {
    const v9 = (v1 <= v2);
    let v8;
    if (v9) {
      v8 = v1;
    } else {
      v8 = v2;
    }
    const v3 = v8;
    const v11 = (v1 <= v2);
    let v10;
    if (v11) {
      v10 = v2;
    } else {
      v10 = v1;
    }
    const v4 = v10;
    const v12 = f59(v0, v3);
    if (v12.c === 0) {
      const v13 = false;
      return v13;
    } else {
      const v5 = v12.f0;
      const v14 = f60(v4, v5);
      return v14;
    }
  }
}
const ck0 = (x) => (() => { for (let y = x; y !== null; y = y.t) { if (typeof y !== "object" || Object.keys(y).length !== 2 || !("h" in y) || !("t" in y) || !ck1(y.h)) return false; } return true; })();
const ck1 = (x) => (isTag(x, 0, 0)) || (isTag(x, 1, 0)) || (isTag(x, 2, 1) && ck2(x.f0)) || (isTag(x, 3, 1) && ck2(x.f0)) || (isTag(x, 4, 1) && ck2(x.f0)) || (isTag(x, 5, 3) && ck3(x.f0) && ck3(x.f1) && ck3(x.f2)) || (isTag(x, 6, 2) && ck3(x.f0) && ck2(x.f1)) || (isTag(x, 7, 2) && ck3(x.f0) && ck2(x.f1)) || (isTag(x, 8, 3) && ck3(x.f0) && ck2(x.f1) && ck4(x.f2));
const ck2 = (x) => (() => { for (let y = x; y !== null; y = y.t) { if (typeof y !== "object" || Object.keys(y).length !== 2 || !("h" in y) || !("t" in y) || !ck3(y.h)) return false; } return true; })();
const ck3 = (x) => isNat(x);
const ck4 = (x) => (isTag(x, 0, 1) && ck2(x.f0)) || (isTag(x, 1, 2) && ck2(x.f0) && ck2(x.f1));
export function run(a0) {
  if (!ck0(a0)) refuse("run: argument 0 is not a value of its type");
  return f0(a0);
}
