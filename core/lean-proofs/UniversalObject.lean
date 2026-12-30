-- Formal proof of canonical bijective wire format for UorObject
-- and the Checker-as-Object reflection principle.
-- Zero sorry, zero custom axioms.

namespace UniversalLink

def MAGIC : List UInt8 := [0x55, 0x4f, 0x52, 0x01]

def isRuleByte (c : UInt8) : Bool :=
  (0x61 <= c && c <= 0x7a) ||
  (0x30 <= c && c <= 0x39) ||
  c == 0x2f || c == 0x2e || c == 0x5f

def encodeU32BE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat (n % 256) ]

def decodeU32BE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let n := b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat
      some (n, rest)
  | _ => none

theorem toNat_ofNat_mod (k : Nat) : (UInt8.ofNat (k % 256)).toNat = k % 256 := by
  simp [UInt8.toNat, UInt8.ofNat]

theorem decodeU32BE_encodeU32BE (n : Nat) (hn : n < 4294967296) (rest : List UInt8) :
    decodeU32BE (encodeU32BE n ++ rest) = some (n, rest) := by
  simp only [encodeU32BE, List.cons_append, List.nil_append, decodeU32BE, toNat_ofNat_mod]
  congr 1
  congr 1
  omega

theorem encodeU32BE_decodeU32BE (b : List UInt8) (n : Nat) (rest : List UInt8)
    (h : decodeU32BE b = some (n, rest)) :
    encodeU32BE n ++ rest = b := by
  cases b with
  | nil => simp [decodeU32BE] at h
  | cons b0 bs0 =>
    cases bs0 with
    | nil => simp [decodeU32BE] at h
    | cons b1 bs1 =>
      cases bs1 with
      | nil => simp [decodeU32BE] at h
      | cons b2 bs2 =>
        cases bs2 with
        | nil => simp [decodeU32BE] at h
        | cons b3 bs3 =>
          simp only [decodeU32BE, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [encodeU32BE, List.cons_append, List.nil_append]
          have h0 : b0.toNat < 256 := b0.toNat_lt
          have h1 : b1.toNat < 256 := b1.toNat_lt
          have h2 : b2.toNat < 256 := b2.toNat_lt
          have h3 : b3.toNat < 256 := b3.toNat_lt
          have e0 : UInt8.ofNat ((b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) / 16777216 % 256) = b0 := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; omega
          have e1 : UInt8.ofNat ((b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) / 65536 % 256) = b1 := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; omega
          have e2 : UInt8.ofNat ((b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) / 256 % 256) = b2 := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; omega
          have e3 : UInt8.ofNat ((b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) % 256) = b3 := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; omega
          rw [e0, e1, e2, e3]

def takeExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | k + 1, x :: xs =>
      match takeExact k xs with
      | none => none
      | some (ys, rest) => some (x :: ys, rest)

theorem takeExact_append (xs rest : List UInt8) :
    takeExact xs.length (xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [takeExact, ih]

theorem takeExact_sound (k : Nat) (b ys rest : List UInt8)
    (h : takeExact k b = some (ys, rest)) :
    ys.length = k ∧ ys ++ rest = b := by
  induction k generalizing b ys rest with
  | zero =>
    simp only [takeExact, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases b with
    | nil => simp [takeExact] at h
    | cons x xs =>
      simp only [takeExact] at h
      cases h' : takeExact k xs with
      | none => simp [h'] at h
      | some p =>
        simp only [h', Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hl, ha⟩ := ih xs p.1 p.2 h'
        exact ⟨by simp [hl], by simp [ha]⟩

def encodeChunks : List (List UInt8) → List UInt8
  | [] => []
  | c :: cs => c ++ encodeChunks cs

def decodeChunks : Nat → List UInt8 → Option (List (List UInt8) × List UInt8)
  | 0, xs => some ([], xs)
  | k + 1, xs =>
      match takeExact 32 xs with
      | none => none
      | some (c, rest1) =>
        match decodeChunks k rest1 with
        | none => none
        | some (cs, rest2) => some (c :: cs, rest2)

theorem decodeChunks_encodeChunks (cs : List (List UInt8)) (h : ∀ c ∈ cs, c.length = 32)
    (rest : List UInt8) :
    decodeChunks cs.length (encodeChunks cs ++ rest) = some (cs, rest) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.length = 32 := h c (by simp)
    have hcs : ∀ x ∈ cs, x.length = 32 := fun x hx => h x (by simp [hx])
    simp only [List.length_cons, decodeChunks, encodeChunks, List.append_assoc]
    rw [← hc, takeExact_append]
    simp [ih hcs]

theorem encodeChunks_decodeChunks (k : Nat) (b : List UInt8) (cs : List (List UInt8)) (rest : List UInt8)
    (h : decodeChunks k b = some (cs, rest)) :
    cs.length = k ∧ (∀ c ∈ cs, c.length = 32) ∧ encodeChunks cs ++ rest = b := by
  induction k generalizing b cs rest with
  | zero =>
    simp only [decodeChunks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp, rfl⟩
  | succ k ih =>
    simp only [decodeChunks] at h
    cases h1 : takeExact 32 b with
    | none => simp [h1] at h
    | some p1 =>
      simp only [h1] at h
      cases h2 : decodeChunks k p1.2 with
      | none => simp [h2] at h
      | some p2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hl1, ha1⟩ := takeExact_sound 32 b p1.1 p1.2 h1
        have ⟨hl2, hall2, ha2⟩ := ih p1.2 p2.1 p2.2 h2
        refine ⟨by simp [hl2], ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hl1
          · exact hall2 c hc
        · simp only [encodeChunks, List.append_assoc, ha2, ha1]

structure UorObject where
  rule   : List UInt8
  inputs : List (List UInt8)
  output : List UInt8
  deriving DecidableEq

def UorObject.valid (r : UorObject) : Prop :=
  1 ≤ r.rule.length ∧ r.rule.length ≤ 256 ∧
  (∀ c ∈ r.rule, isRuleByte c = true) ∧
  r.inputs.length ≤ 1024 ∧
  (∀ k ∈ r.inputs, k.length = 32) ∧
  r.output.length ≤ 16777216

def encode (r : UorObject) : List UInt8 :=
  MAGIC ++
  encodeU32BE r.rule.length ++ r.rule ++
  encodeU32BE r.inputs.length ++ encodeChunks r.inputs ++
  encodeU32BE r.output.length ++ r.output

def decodeBody (r0 : List UInt8) : Option UorObject :=
  match decodeU32BE r0 with
  | none => none
  | some (ruleLen, r1) =>
    if 1 ≤ ruleLen ∧ ruleLen ≤ 256 then
      match takeExact ruleLen r1 with
      | none => none
      | some (rule, r2) =>
        if rule.all isRuleByte then
          match decodeU32BE r2 with
          | none => none
          | some (inLen, r3) =>
            if inLen ≤ 1024 then
              match decodeChunks inLen r3 with
              | none => none
              | some (inputs, r4) =>
                match decodeU32BE r4 with
                | none => none
                | some (outLen, r5) =>
                  if outLen ≤ 16777216 then
                    match takeExact outLen r5 with
                    | none => none
                    | some (output, []) => some { rule, inputs, output }
                    | some (_, _ :: _) => none
                  else none
            else none
        else none
    else none

def decode : List UInt8 → Option UorObject
  | b0 :: b1 :: b2 :: b3 :: r0 =>
      if b0 == 0x55 && b1 == 0x4f && b2 == 0x52 && b3 == 0x01 then decodeBody r0 else none
  | _ => none

-- BIJECTION DIRECTION 1: decode (encode r) = some r for every valid UorObject
theorem decode_encode (r : UorObject) (hv : r.valid) :
    decode (encode r) = some r := by
  rcases hv with ⟨hr1, hr2, hrBytes, hiLen, hi32, hoLen⟩
  have hrLt : r.rule.length < 4294967296 := by omega
  have hiLt : r.inputs.length < 4294967296 := by omega
  have hoLt : r.output.length < 4294967296 := by omega
  have hrAll : r.rule.all isRuleByte = true := List.all_eq_true.mpr hrBytes
  unfold encode MAGIC
  simp only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeBody,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decodeU32BE_encodeU32BE r.rule.length hrLt]
  simp only [hr1, hr2, and_self, ↓reduceIte]
  rw [takeExact_append]
  simp only [hrAll, ↓reduceIte]
  rw [decodeU32BE_encodeU32BE r.inputs.length hiLt]
  simp only [hiLen, ↓reduceIte]
  rw [decodeChunks_encodeChunks r.inputs hi32]
  dsimp only
  rw [decodeU32BE_encodeU32BE r.output.length hoLt]
  simp only [hoLen, ↓reduceIte]
  have hOut : takeExact r.output.length (r.output ++ []) = some (r.output, []) :=
    takeExact_append r.output []
  simp only [List.append_nil] at hOut
  rw [hOut]

theorem encode_decodeBody (r0 : List UInt8) (r : UorObject) (h : decodeBody r0 = some r) :
    encodeU32BE r.rule.length ++ r.rule ++
    encodeU32BE r.inputs.length ++ encodeChunks r.inputs ++
    encodeU32BE r.output.length ++ r.output = r0 := by
  unfold decodeBody at h
  cases h1 : decodeU32BE r0 with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rw [h1] at h; dsimp only at h
    split at h
    · cases h2 : takeExact p1.1 p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; dsimp only at h
        split at h
        · cases h3 : decodeU32BE p2.2 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rw [h3] at h; dsimp only at h
            split at h
            · cases h4 : decodeChunks p3.1 p3.2 with
              | none => rw [h4] at h; cases h
              | some p4 =>
                rw [h4] at h; dsimp only at h
                cases h5 : decodeU32BE p4.2 with
                | none => rw [h5] at h; cases h
                | some p5 =>
                  rw [h5] at h; dsimp only at h
                  split at h
                  · cases h6 : takeExact p5.1 p5.2 with
                    | none => rw [h6] at h; cases h
                    | some p6 =>
                      rcases p6 with ⟨out6, rest6⟩
                      rw [h6] at h
                      cases rest6 with
                      | cons _ _ => cases h
                      | nil =>
                        cases h
                        have e1 := encodeU32BE_decodeU32BE r0 p1.1 p1.2 h1
                        have ⟨hl2, ha2⟩ := takeExact_sound p1.1 p1.2 p2.1 p2.2 h2
                        have e3 := encodeU32BE_decodeU32BE p2.2 p3.1 p3.2 h3
                        have ⟨hl4, _, ha4⟩ := encodeChunks_decodeChunks p3.1 p3.2 p4.1 p4.2 h4
                        have e5 := encodeU32BE_decodeU32BE p4.2 p5.1 p5.2 h5
                        have ⟨hl6, ha6⟩ := takeExact_sound p5.1 p5.2 out6 [] h6
                        rw [List.append_nil] at ha6
                        simp only [List.append_assoc, hl2, hl4, hl6]
                        rw [ha6, e5, ha4, e3, ha2, e1]
                  · cases h
            · cases h
        · cases h
    · cases h

-- BIJECTION DIRECTION 2: decode b = some r -> encode r = b for every accepted byte stream b
theorem encode_decode (b : List UInt8) (r : UorObject) (h : decode b = some r) :
    encode r = b := by
  cases b with
  | nil => cases h
  | cons b0 bs0 =>
    cases bs0 with
    | nil => cases h
    | cons b1 bs1 =>
      cases bs1 with
      | nil => cases h
      | cons b2 bs2 =>
        cases bs2 with
        | nil => cases h
        | cons b3 r0 =>
          simp only [decode] at h
          by_cases hm : (b0 == 0x55 && b1 == 0x4f && b2 == 0x52 && b3 == 0x01) = true
          · rw [hm, if_pos rfl] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            rcases hm with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            have hb := encode_decodeBody r0 r h
            unfold encode MAGIC
            simp only [List.cons_append, List.nil_append, List.append_assoc]
            simp only [List.append_assoc] at hb
            rw [hb]
          · rw [if_neg hm] at h
            cases h

-- STRUCTURAL IDENTITY OVER CANONICAL BYTES (no hash-collision axiom needed in Lean!)
-- Adapted from the pattern in afflom/WASM-GEMM-GNAF (Foundation/Identity.lean).
def CanonicalId (r : UorObject) : List UInt8 := encode r

theorem canonicalId_eq_iff (a b : UorObject) (ha : a.valid) (hb : b.valid) :
    CanonicalId a = CanonicalId b ↔ a = b := by
  constructor
  · intro h
    have hda : decode (CanonicalId a) = some a := decode_encode a ha
    have hdb : decode (CanonicalId b) = some b := decode_encode b hb
    rw [h] at hda
    rw [hda] at hdb
    exact Option.some.inj hdb
  · intro h; subst h; rfl

-- CHECKER-AS-OBJECT REFLECTION PRINCIPLE
structure SoundChecker (Claim Proof : Type) (meaning : Claim → Prop) where
  check : Claim → Proof → Bool
  sound : ∀ c p, check c p = true → meaning c

theorem reflect_any {Claim Proof : Type} {meaning : Claim → Prop}
    (ck : SoundChecker Claim Proof meaning) (c : Claim) (p : Proof)
    (h : ck.check c p = true) : meaning c :=
  ck.sound c p h

-- =========================================================================
-- REUSE STORE THEOREMS:
-- 1. A changed key never hits a stored entry.
-- 2. Given every stored entry came from the checker, the verdict is identical
--    with or without the reuse store.
-- =========================================================================
def reuseLookup {K V : Type} [DecidableEq K] (store : List (K × V)) (k : K) : Option V :=
  match store with
  | [] => none
  | (k', v) :: rest => if k == k' then some v else reuseLookup rest k

def checkWithStore {K V : Type} [DecidableEq K] (checker : K → V) (store : List (K × V)) (k : K) : V :=
  match reuseLookup store k with
  | some v => v
  | none   => checker k

theorem reuse_changed_key_misses {K V : Type} [DecidableEq K]
    (k1 k2 : K) (v : V) (hne : k1 ≠ k2) :
    reuseLookup [(k1, v)] k2 = none := by
  simp only [reuseLookup, beq_eq_false_iff_ne.mpr hne.symm]
  rfl

theorem reuseLookup_sound {K V : Type} [DecidableEq K] (checker : K → V)
    (store : List (K × V)) (hvalid : ∀ p ∈ store, p.2 = checker p.1)
    (k : K) (v : V) (h : reuseLookup store k = some v) : v = checker k := by
  induction store with
  | nil => simp [reuseLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [reuseLookup] at h
    by_cases hk : (k == k') = true
    · rw [hk, if_pos rfl] at h
      cases h
      simp only [beq_iff_eq] at hk; subst hk
      exact hvalid (k, v) (by simp)
    · rw [if_neg hk] at h
      exact ih (fun q hq => hvalid q (by simp [hq])) h

theorem reuse_preserves_verdict {K V : Type} [DecidableEq K] (checker : K → V)
    (store : List (K × V)) (hvalid : ∀ p ∈ store, p.2 = checker p.1) (k : K) :
    checkWithStore checker store k = checker k := by
  unfold checkWithStore
  cases hl : reuseLookup store k with
  | none => rfl
  | some v => exact reuseLookup_sound checker store hvalid k v hl

-- =========================================================================
-- COMPLETE EXAMPLE RULE SOUNDNESS: uor/rule/cnf_cert/1
-- Propositional UNSAT by binary resolution certificate (NO variable limit!)
-- + REFUTED by one checked satisfying counterexample assignment.
-- =========================================================================
abbrev Lit := Int
abbrev Clause := List Lit
abbrev Cnf := List Clause

def evalLit (env : Nat → Bool) (l : Lit) : Bool :=
  if l > 0 then env l.natAbs else !(env l.natAbs)

def evalClause (env : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: ls => evalLit env l || evalClause env ls

def evalCnf (env : Nat → Bool) : Cnf → Bool
  | [] => true
  | c :: cs => evalClause env c && evalCnf env cs

theorem evalClause_iff (env : Nat → Bool) (c : Clause) :
    evalClause env c = true ↔ ∃ l ∈ c, evalLit env l = true := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hl | ⟨l', hm, hl'⟩)
      · exact ⟨l, Or.inl rfl, hl⟩
      · exact ⟨l', Or.inr hm, hl'⟩
    · rintro ⟨l', rfl | hm, hl'⟩
      · exact Or.inl hl'
      · exact Or.inr ⟨l', hm, hl'⟩

theorem evalCnf_iff (env : Nat → Bool) (cnf : Cnf) :
    evalCnf env cnf = true ↔ ∀ c ∈ cnf, evalClause env c = true := by
  induction cnf with
  | nil => simp [evalCnf]
  | cons c cs ih =>
    simp only [evalCnf, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨hc, hcs⟩ x (rfl | hx)
      · exact hc
      · exact hcs x hx
    · intro h
      exact ⟨h c (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

def resolveClause (c1 c2 : Clause) (p : Nat) : Clause :=
  let pos : Lit := Int.ofNat p
  let neg : Lit := -Int.ofNat p
  (c1.filter (fun l => l != pos)) ++ (c2.filter (fun l => l != neg))

theorem evalLit_pos_neg_contra (env : Nat → Bool) (p : Nat) (hp : p > 0) :
    ¬ (evalLit env (Int.ofNat p) = true ∧ evalLit env (-Int.ofNat p) = true) := by
  have hpos : (Int.ofNat p) > 0 := by change (p : Int) > 0; omega
  have hneg : ¬ ((-Int.ofNat p) > 0) := by change ¬ (-(p : Int) > 0); omega
  simp only [evalLit, hpos, ↓reduceIte, hneg, Bool.not_eq_true']
  have habs1 : (Int.ofNat p).natAbs = p := Int.natAbs_natCast p
  have habs2 : (-Int.ofNat p).natAbs = p := by simp [Int.natAbs_neg]
  rw [habs1, habs2]
  rintro ⟨h1, h2⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem resolution_sound (env : Nat → Bool) (c1 c2 : Clause) (p : Nat) (hp : p > 0)
    (h1 : evalClause env c1 = true) (h2 : evalClause env c2 = true) :
    evalClause env (resolveClause c1 c2 p) = true := by
  obtain ⟨l1, hm1, he1⟩ := (evalClause_iff env c1).mp h1
  obtain ⟨l2, hm2, he2⟩ := (evalClause_iff env c2).mp h2
  rw [evalClause_iff]
  by_cases hl1 : l1 = Int.ofNat p
  · by_cases hl2 : l2 = -Int.ofNat p
    · subst hl1; subst hl2
      exact absurd ⟨he1, he2⟩ (evalLit_pos_neg_contra env p hp)
    · refine ⟨l2, ?_, he2⟩
      simp only [resolveClause, List.mem_append, List.mem_filter, bne_iff_ne]
      right; exact ⟨hm2, hl2⟩
  · refine ⟨l1, ?_, he1⟩
    simp only [resolveClause, List.mem_append, List.mem_filter, bne_iff_ne]
    left; exact ⟨hm1, hl1⟩

structure ResStep where
  i : Nat
  j : Nat
  pivot : Nat

def runResSteps (db : Array Clause) : List ResStep → Option (Array Clause)
  | [] => some db
  | s :: ss =>
      if s.pivot > 0 then
        match db[s.i]?, db[s.j]? with
        | some c1, some c2 => runResSteps (db.push (resolveClause c1 c2 s.pivot)) ss
        | _, _ => none
      else none

def checkResProof (cnf : Cnf) (steps : List ResStep) : Bool :=
  match runResSteps cnf.toArray steps with
  | none => false
  | some db =>
      match db.back? with
      | some [] => true
      | _ => false

theorem runResSteps_sound (env : Nat → Bool) (db : Array Clause) (steps : List ResStep) (res : Array Clause)
    (hdb : ∀ k (hk : k < db.size), evalClause env db[k] = true)
    (hr : runResSteps db steps = some res) :
    ∀ k (hk : k < res.size), evalClause env res[k] = true := by
  induction steps generalizing db with
  | nil =>
    simp only [runResSteps, Option.some.injEq] at hr; subst hr; exact hdb
  | cons s ss ih =>
    unfold runResSteps at hr
    split at hr
    · rename_i hp
      cases hi : db[s.i]? with
      | none => rw [hi] at hr; cases hr
      | some c1 =>
        rw [hi] at hr
        cases hj : db[s.j]? with
        | none => rw [hj] at hr; cases hr
        | some c2 =>
          rw [hj] at hr
          apply ih (db.push (resolveClause c1 c2 s.pivot)) _ hr
          intro k hk
          rw [Array.size_push] at hk
          by_cases hlt : k < db.size
          · rw [Array.getElem_push_lt hlt]; exact hdb k hlt
          · have heq : k = db.size := by omega
            subst heq; rw [Array.getElem_push_eq]
            have ⟨hiLt, hci⟩ := Array.getElem?_eq_some_iff.mp hi
            have ⟨hjLt, hcj⟩ := Array.getElem?_eq_some_iff.mp hj
            exact resolution_sound env c1 c2 s.pivot hp (hci ▸ hdb s.i hiLt) (hcj ▸ hdb s.j hjLt)
    · cases hr

-- UNSAT SOUNDNESS THEOREM (NO VARIABLE LIMIT):
theorem checkResProof_sound (cnf : Cnf) (steps : List ResStep)
    (h : checkResProof cnf steps = true) : ∀ env : Nat → Bool, evalCnf env cnf = false := by
  intro env
  by_cases he : evalCnf env cnf = true
  · exfalso
    have hdb0 : ∀ k (hk : k < cnf.toArray.size), evalClause env cnf.toArray[k] = true := by
      intro k hk
      exact (evalCnf_iff env cnf).mp he cnf.toArray[k] (by simp)
    unfold checkResProof at h
    cases hr : runResSteps cnf.toArray steps with
    | none => rw [hr] at h; cases h
    | some db =>
      rw [hr] at h; dsimp only at h
      have hall := runResSteps_sound env cnf.toArray steps db hdb0 hr
      cases hb : db.back? with
      | none => rw [hb] at h; cases h
      | some cl =>
        rw [hb] at h
        cases cl with
        | cons _ _ => cases h
        | nil =>
          unfold Array.back? at hb
          have ⟨hpos, hcl⟩ := Array.getElem?_eq_some_iff.mp hb
          have hnil : evalClause env [] = true := hcl ▸ hall (db.size - 1) hpos
          simp [evalClause] at hnil
  · exact Bool.eq_false_iff.mpr he

-- REFUTED SOUNDNESS THEOREM (CHECKED COUNTEREXAMPLE):
theorem checkCounterexample_sound (cnf : Cnf) (env : Nat → Bool)
    (h : evalCnf env cnf = true) : ¬ (∀ e : Nat → Bool, evalCnf e cnf = false) := by
  intro hall
  have hf := hall env
  rw [h] at hf
  exact Bool.noConfusion hf

#print axioms checkResProof_sound
#print axioms checkCounterexample_sound

#print axioms canonicalId_eq_iff
#print axioms decode_encode
#print axioms encode_decode
#print axioms reflect_any
#print axioms reuse_changed_key_misses
theorem incremental_eq_full_rebuild {K V : Type} [DecidableEq K] (checker : K → V)
    (store : List (K × V)) (hvalid : ∀ p ∈ store, p.2 = checker p.1) (steps : List K) :
    steps.map (checkWithStore checker store) = steps.map checker := by
  induction steps with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, reuse_preserves_verdict checker store hvalid k, ih]

#print axioms reuse_preserves_verdict
#print axioms incremental_eq_full_rebuild

-- =========================================================================
-- STRICT EXPECTED-KIND SEPARATION THEOREMS
-- Content bytes are NEVER treated as a record just because they parse as one,
-- and record bytes are NEVER returned when content is expected.
-- =========================================================================
inductive ExpectedKind where
  | content
  | record
  deriving DecidableEq

structure TypedEntry where
  kind  : ExpectedKind
  bytes : List UInt8
  deriving DecidableEq

def readTyped (expect : ExpectedKind) (e : TypedEntry) : Option (List UInt8) :=
  if e.kind == expect then some e.bytes else none

theorem content_never_read_as_record (b : List UInt8) :
    readTyped .record { kind := .content, bytes := b } = none := by
  rfl

theorem record_never_read_as_content (b : List UInt8) :
    readTyped .content { kind := .record, bytes := b } = none := by
  rfl

-- Even when plain content bytes happen to equal encode r (a syntactically valid record!),
-- reading with expect := .record MUST return none.
theorem encoded_record_stored_as_content_never_read_as_record (r : UorObject) :
    readTyped .record { kind := .content, bytes := encode r } = none := by
  rfl

theorem readTyped_eq_some_iff (expect : ExpectedKind) (e : TypedEntry) (b : List UInt8) :
    readTyped expect e = some b ↔ e.kind = expect ∧ e.bytes = b := by
  unfold readTyped
  cases hk : e.kind <;> cases expect <;> simp

#print axioms content_never_read_as_record
#print axioms record_never_read_as_content
#print axioms encoded_record_stored_as_content_never_read_as_record
#print axioms readTyped_eq_some_iff

end UniversalLink
