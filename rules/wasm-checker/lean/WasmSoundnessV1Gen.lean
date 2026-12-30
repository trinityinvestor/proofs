module
import OneCheckerWasm.WasmChecker

open OneCheckerWasm.WasmChecker

namespace OneCheckerWasm.GenV1

/-! ## Bridge lemmas for LexLean-generated helper definitions -/

@[simp] theorem natMax_eq (a b : Nat) : natMax a b = max a b := by
  unfold natMax
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq_true_of_le h
    simp [hb, Nat.max_eq_right h]
  · have hlt : b < a := Nat.lt_of_not_le h
    have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h') h
    simp [hb, Nat.max_eq_left (Nat.le_of_lt hlt)]

@[simp] theorem listLen_eq {α : Type} (xs : List α) : listLen α xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ t ih => simp [listLen, ih]; omega

@[simp] theorem listAppend_eq {α : Type} (a b : List α) : listAppend α a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp [listAppend, ih]

@[simp] theorem listGet_eq {α : Type} (xs : List α) (i : Nat) : listGet α xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons h t ih =>
      cases i with
      | zero => rfl
      | succ k => simp [listGet, ih]

@[simp] theorem listSnoc_eq {α : Type} (xs : List α) (v : α) : listSnoc α xs v = xs ++ [v] := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [listSnoc, ih]

@[simp] theorem listTake_eq {α : Type} (n : Nat) (xs : List α) : listTake α n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil => rfl
      | cons h t => simp [listTake, ih]

@[simp] theorem listDrop_eq {α : Type} (n : Nat) (xs : List α) : listDrop α n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil => rfl
      | cons h t => simp [listDrop, ih]

@[simp] theorem listReplicateNat_eq (n v : Nat) : listReplicateNat n v = List.replicate n v := by
  induction n with
  | zero => rfl
  | succ k ih => simp [listReplicateNat, List.replicate, ih]

@[simp] theorem natListEq_iff (a b : List Nat) : natListEq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp [natListEq]
      | cons _ _ => simp [natListEq]
  | cons ha ta ih =>
      cases b with
      | nil => simp [natListEq]
      | cons hb tb =>
          simp only [natListEq]
          by_cases h : ha = hb
          · subst h; simp [Nat.beq_refl, ih]
          · have hbeq : Nat.beq ha hb = false := by
              cases hb' : Nat.beq ha hb
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb') h
            simp [hbeq, h]

@[simp] theorem srcTypeEq_iff (a b : SrcType) : srcTypeEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [srcTypeEq]

@[simp] theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

@[simp] theorem nat_blt_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b :=
  Iff.of_eq Nat.blt_eq

@[simp] theorem nat_ble_true_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

@[simp] theorem ite_false_eq_true {P : Prop} [Decidable P] (b : Bool) : (if P then b else false) = true ↔ P ∧ b = true := by
  by_cases h : P <;> simp [h]

@[simp] theorem portable_mul (a b : Nat) : LexLeanRuntime.multiply a b = a * b := rfl
@[simp] theorem portable_sub (a b : Nat) : LexLeanRuntime.subtract a b = a - b := rfl
@[simp] theorem portable_quot (a b d : Nat) : LexLeanRuntime.quotient a b d = (if b == 0 then d else a / b) := rfl
@[simp] theorem portable_rem (a b d : Nat) : LexLeanRuntime.remainder a b d = (if b == 0 then d else a % b) := rfl

theorem instrsEqFuel_eq : ∀ (fuel : Nat) (xs ys : List Instr),
    instrsEqFuel fuel xs ys = true → xs = ys
  | 0, _, _, h => by simp [instrsEqFuel] at h
  | f + 1, [], [], _ => rfl
  | f + 1, [], _ :: _, h => by simp [instrsEqFuel] at h
  | f + 1, _ :: _, [], h => by simp [instrsEqFuel] at h
  | f + 1, hx :: tx, hy :: ty, h => by
      simp only [instrsEqFuel] at h
      split at h
      · rename_i htag
        split at h
        · rename_i harg
          split at h
          · rename_i hthn
            split at h
            · rename_i hels
              have htx : tx = ty := instrsEqFuel_eq f tx ty h
              have hthnEq : instrThen hx = instrThen hy := instrsEqFuel_eq f _ _ hthn
              have helsEq : instrElse hx = instrElse hy := instrsEqFuel_eq f _ _ hels
              have htagEq : instrTag hx = instrTag hy := Nat.eq_of_beq_eq_true htag
              have hargEq : instrNatArg hx = instrNatArg hy := Nat.eq_of_beq_eq_true harg
              have hxy : hx = hy := by
                cases hx <;> cases hy <;>
                  simp [instrTag, instrNatArg, instrThen, instrElse] at htagEq hargEq hthnEq helsEq ⊢
                all_goals first | exact hargEq | exact ⟨hthnEq, helsEq⟩ | exact hthnEq
              rw [hxy, htx]
            · cases h
          · cases h
        · cases h
      · cases h

/-! ## Stage 1: Typing & Value Invariants over Generated Types -/

def valToI32 : Val → Nat
  | .u32 n   => n
  | .b false => 0
  | .b true  => 1

def valHasType : Val → SrcType → Prop
  | .u32 n, .u32  => n < u32Limit
  | .b _,   .bool => True
  | _,      _     => False

theorem valToI32_lt (v : Val) (t : SrcType) (h : valHasType v t) : valToI32 v < u32Limit := by
  cases v <;> cases t <;> simp [valHasType, valToI32, u32Limit] at *
  · exact h
  · rename_i b; cases b <;> simp [valToI32]

def envMatches (tenv : List SrcType) (env : List Val) : Prop :=
  tenv.length = env.length ∧
  ∀ (i : Nat) t, tenv[i]? = some t → ∃ v, env[i]? = some v ∧ valHasType v t

theorem envMatches_append {tenv : List SrcType} {env : List Val} {t : SrcType} {v : Val}
    (hm : envMatches tenv env) (hv : valHasType v t) :
    envMatches (tenv ++ [t]) (env ++ [v]) := by
  refine ⟨by simp [hm.1], ?_⟩
  intro i t' hi
  by_cases hlt : i < tenv.length
  · have hlt' : i < env.length := hm.1 ▸ hlt
    rw [List.getElem?_append_left hlt] at hi
    rcases hm.2 i t' hi with ⟨v', hv', hvt'⟩
    exact ⟨v', by rw [List.getElem?_append_left hlt']; exact hv', hvt'⟩
  · have hge : tenv.length ≤ i := Nat.le_of_not_lt hlt
    have hge' : env.length ≤ i := hm.1 ▸ hge
    rw [List.getElem?_append_right hge] at hi
    rw [List.getElem?_append_right hge']
    have h0 : i - tenv.length = 0 := by
      cases hk : i - tenv.length with
      | zero => rfl
      | succ k => simp [hk] at hi
    have hlenEq := hm.1; have hidx : i - env.length = 0 := by omega
    simp [h0] at hi
    subst hi
    exact ⟨v, by simp [hidx], hv⟩

theorem evalExpr_closed (e : SrcExpr) (hc : isClosed e = true) (env : List Val) :
    evalExpr env e = evalExpr [] e := by
  induction e with
  | constU32 n => rfl
  | constBool b => rfl
  | var idx => simp [isClosed] at hc
  | letE rhs body _ _ => simp [isClosed] at hc
  | ifE c t f ihc iht ihf =>
      simp only [isClosed] at hc
      split at hc
      · split at hc
        · simp [evalExpr, ihc ‹_›, iht ‹_›, ihf hc]
        · cases hc
      · cases hc
  | notE e ih =>
      simp only [isClosed] at hc
      simp [evalExpr, ih hc]
  | binE op l r ihl ihr =>
      simp only [isClosed] at hc
      split at hc
      · simp [evalExpr, ihl ‹_›, ihr hc]
      · cases hc

theorem evalBinOp_sound (op : BinOp) (v1 v2 : Val)
    (h1 : valHasType v1 (binOpLhsType op)) (h2 : valHasType v2 (binOpLhsType op)) :
    (∃ v, evalBinOp op v1 v2 = .val v ∧ valHasType v (binOpRetType op)) ∨ evalBinOp op v1 v2 = .trap := by
  cases op <;> cases v1 <;> cases v2 <;>
    simp [binOpLhsType, binOpRetType, valHasType, evalBinOp] at h1 h2 ⊢
  · rename_i a b
    by_cases h : a + b < u32Limit
    · left; exact ⟨.u32 (a + b), if_pos h, h⟩
    · right; omega
  · rename_i a b
    by_cases h : b ≤ a
    · left; exact ⟨.u32 (a - b), if_pos h, by omega⟩
    · right; omega
  · rename_i a b
    by_cases h : a * b < u32Limit
    · left; exact ⟨.u32 (a * b), if_pos h, h⟩
    · right; omega
  · rename_i a b
    by_cases h : b = 0
    · right; simp [h]
    · left
      have hbeq : Nat.beq b 0 = false := by
        cases hb : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      have hne : (b == 0) = false := beq_false_of_ne h
      refine ⟨.u32 (a / b), ?_, Nat.lt_of_le_of_lt (Nat.div_le_self a b) h1⟩
      simp [h, hne]
  · rename_i a b
    by_cases h : b = 0
    · right; simp [h]
    · left
      have hbeq : Nat.beq b 0 = false := by
        cases hb : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      have hne : (b == 0) = false := beq_false_of_ne h
      have hbPos : 0 < b := Nat.pos_of_ne_zero h
      refine ⟨.u32 (a % b), ?_, Nat.lt_trans (Nat.mod_lt a hbPos) h2⟩
      simp [h, hne]

theorem typeOf_sound (e : SrcExpr) (tenv : List SrcType) (env : List Val) (t : SrcType)
    (ht : typeOf tenv e = some t) (hm : envMatches tenv env) :
    (∃ v, evalExpr env e = .val v ∧ valHasType v t) ∨ evalExpr env e = .trap := by
  induction e generalizing tenv env t with
  | constU32 n =>
      simp only [typeOf] at ht
      split at ht
      · rename_i hn
        injection ht with ht; subst ht
        left; exact ⟨.u32 n, rfl, (nat_blt_true_iff n u32Limit).mp hn⟩
      · cases ht
  | constBool b =>
      simp only [typeOf] at ht; injection ht with ht; subst ht
      left; exact ⟨.b b, rfl, trivial⟩
  | var idx =>
      simp only [typeOf, listGet_eq] at ht
      rcases hm.2 idx t ht with ⟨v, hv, hvt⟩
      left; exact ⟨v, by simp [evalExpr, hv], hvt⟩
  | letE rhs body ihr ihb =>
      simp only [typeOf] at ht
      cases htr : typeOf tenv rhs with
      | none => rw [htr] at ht; cases ht
      | some tRhs =>
          rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
          rcases ihr tenv env tRhs htr hm with ⟨vR, hevR, hvR⟩ | htrapR
          · rcases ihb (tenv ++ [tRhs]) (env ++ [vR]) t ht (envMatches_append hm hvR) with ⟨vB, hevB, hvB⟩ | htrapB
            · left; exact ⟨vB, by simp [evalExpr, hevR, hevB], hvB⟩
            · right; simp [evalExpr, hevR, htrapB]
          · right; simp [evalExpr, htrapR]
  | ifE cond thn els ihc iht ihe =>
      simp only [typeOf] at ht
      cases htc : typeOf tenv cond with
      | none => rw [htc] at ht; cases ht
      | some tc =>
          rw [htc] at ht
          cases tc with
          | u32 => cases ht
          | bool =>
              dsimp only at ht
              cases htt : typeOf tenv thn with
              | none => rw [htt] at ht; cases ht
              | some tt =>
                  rw [htt] at ht
                  cases hte : typeOf tenv els with
                  | none => rw [hte] at ht; cases ht
                  | some te =>
                      rw [hte] at ht; dsimp only at ht
                      split at ht
                      · rename_i heq
                        have hteq : tt = te := (srcTypeEq_iff tt te).mp heq
                        injection ht with ht; subst ht; subst hteq
                        rcases ihc tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                        · cases vc with
                          | u32 _ => cases hvc
                          | b flag =>
                              cases flag
                              · rcases ihe tenv env tt hte hm with ⟨ve, heve, hve⟩ | htrapE
                                · left; exact ⟨ve, by simp [evalExpr, hevc, heve], hve⟩
                                · right; simp [evalExpr, hevc, htrapE]
                              · rcases iht tenv env tt htt hm with ⟨vt, hevt, hvt⟩ | htrapT
                                · left; exact ⟨vt, by simp [evalExpr, hevc, hevt], hvt⟩
                                · right; simp [evalExpr, hevc, htrapT]
                        · right; simp [evalExpr, htrapC]
                      · cases ht
  | notE sub ih =>
      simp only [typeOf] at ht
      cases hts : typeOf tenv sub with
      | none => rw [hts] at ht; cases ht
      | some ts =>
          rw [hts] at ht
          cases ts with
          | u32 => cases ht
          | bool =>
              injection ht with ht; subst ht
              rcases ih tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrapS
              · cases vs with
                | u32 _ => cases hvs
                | b flag => left; exact ⟨.b (if flag then false else true), by simp [evalExpr, hevs], trivial⟩
              · right; simp [evalExpr, htrapS]
  | binE op l r ihl ihr =>
      simp only [typeOf] at ht
      cases htl : typeOf tenv l with
      | none => rw [htl] at ht; cases ht
      | some tl =>
          rw [htl] at ht; dsimp only at ht
          split at ht
          · rename_i hleq
            have htlEq : tl = binOpLhsType op := (srcTypeEq_iff _ _).mp hleq
            subst htlEq
            cases htr : typeOf tenv r with
            | none => rw [htr] at ht; cases ht
            | some tr =>
                rw [htr] at ht; dsimp only at ht
                split at ht
                · rename_i hreq
                  have htrEq : tr = binOpLhsType op := (srcTypeEq_iff _ _).mp hreq
                  subst htrEq
                  injection ht with ht; subst ht
                  rcases ihl tenv env (binOpLhsType op) htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                  · rcases ihr tenv env (binOpLhsType op) htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                    · rcases evalBinOp_sound op vl vr hvl hvr with ⟨vr', hev', hvr'⟩ | htrapB
                      · left; exact ⟨vr', by simp [evalExpr, hevl, hevr, hev'], hvr'⟩
                      · right; simp [evalExpr, hevl, hevr, htrapB]
                    · right; simp [evalExpr, hevl, htrapR]
                  · right; simp [evalExpr, htrapL]
                · cases ht
          · cases ht

/-! ## Stage 2: WebAssembly Semantics & Binary Encoder + Round-Trip over Generated decodeModule -/

inductive WasmStep where
  | ok (stk : List Nat) (locs : List Nat)
  | trap
  | stuck
  deriving DecidableEq, Repr

inductive WasmOutcome where
  | val (n : Nat)
  | trap
  | stuck
  deriving DecidableEq, Repr

def outcomeToWasm : Outcome → WasmOutcome
  | .val v => .val (valToI32 v)
  | .trap  => .trap
  | .stuck => .stuck

def setLocal (locs : List Nat) (idx : Nat) (v : Nat) : Option (List Nat) :=
  if idx < locs.length then some (locs.set idx v) else none

def boolToNat (b : Bool) : Nat := if b then 1 else 0

mutual
def evalInstr : Instr → List Nat → List Nat → WasmStep
  | .unreachable, _, _ => .trap
  | .nop, stk, locs => .ok stk locs
  | .drop, _ :: stk, locs => .ok stk locs
  | .localGet i, stk, locs =>
      match locs[i]? with
      | some v => .ok (v :: stk) locs
      | none => .stuck
  | .localSet i, v :: stk, locs =>
      match setLocal locs i v with
      | some locs' => .ok stk locs'
      | none => .stuck
  | .i32Const n, stk, locs =>
      if n < u32Limit then .ok (n :: stk) locs else .stuck
  | .i32Eqz, a :: stk, locs => .ok (boolToNat (a == 0) :: stk) locs
  | .i32Eq,  b :: a :: stk, locs => .ok (boolToNat (a == b) :: stk) locs
  | .i32Ne,  b :: a :: stk, locs => .ok (boolToNat (a != b) :: stk) locs
  | .i32LtU, b :: a :: stk, locs => .ok (boolToNat (a < b) :: stk) locs
  | .i32GtU, b :: a :: stk, locs => .ok (boolToNat (a > b) :: stk) locs
  | .i32LeU, b :: a :: stk, locs => .ok (boolToNat (a ≤ b) :: stk) locs
  | .i32GeU, b :: a :: stk, locs => .ok (boolToNat (a ≥ b) :: stk) locs
  | .i32Add, b :: a :: stk, locs => .ok (((a + b) % u32Limit) :: stk) locs
  | .i32Sub, b :: a :: stk, locs => .ok (((a + u32Limit - b) % u32Limit) :: stk) locs
  | .i32Mul, b :: a :: stk, locs => .ok (((a * b) % u32Limit) :: stk) locs
  | .i32DivU, b :: a :: stk, locs =>
      if b == 0 then .trap else .ok ((a / b) :: stk) locs
  | .i32RemU, b :: a :: stk, locs =>
      if b == 0 then .trap else .ok ((a % b) :: stk) locs
  | .i32And, b :: a :: stk, locs => .ok ((Nat.land a b) :: stk) locs
  | .i32Or,  b :: a :: stk, locs => .ok ((Nat.lor a b) :: stk) locs
  | .ifI32 thn els, c :: stk, locs =>
      if c != 0 then evalInstrs thn stk locs else evalInstrs els stk locs
  | .ifVoid thn, c :: stk, locs =>
      if c != 0 then evalInstrs thn stk locs else .ok stk locs
  | _, _, _ => .stuck

def evalInstrs : List Instr → List Nat → List Nat → WasmStep
  | [], stk, locs => .ok stk locs
  | i :: rest, stk, locs =>
      match evalInstr i stk locs with
      | .ok stk' locs' => evalInstrs rest stk' locs'
      | .trap => .trap
      | .stuck => .stuck
end

theorem evalInstrs_nil (stk locs : List Nat) : evalInstrs [] stk locs = .ok stk locs := rfl

theorem evalInstrs_cons (i : Instr) (rest : List Instr) (stk locs : List Nat) :
    evalInstrs (i :: rest) stk locs =
      match evalInstr i stk locs with
      | .ok stk' locs' => evalInstrs rest stk' locs'
      | .trap => .trap
      | .stuck => .stuck := rfl

theorem evalInstrs_append (is1 is2 : List Instr) (stk locs : List Nat) :
    evalInstrs (is1 ++ is2) stk locs =
      match evalInstrs is1 stk locs with
      | .ok stk' locs' => evalInstrs is2 stk' locs'
      | .trap => .trap
      | .stuck => .stuck := by
  induction is1 generalizing stk locs with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, evalInstrs]
      cases evalInstr i stk locs with
      | ok stk' locs' => exact ih stk' locs'
      | trap => rfl
      | stuck => rfl

def evalModule (m : WasmModule) (args : List Nat) : WasmOutcome :=
  if args.length == m.numParams then
    let locs := args ++ List.replicate m.numExtraLocals 0
    match evalInstrs m.body [] locs with
    | .ok [res] _ => .val res
    | .trap       => .trap
    | _           => .stuck
  else .stuck

/-! ### Binary Encoder (Nat bytes 0..255) & Round-Trip Proof for Generated decodeModule -/

def encodeULEB128Aux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
      if n < 128 then [n]
      else ((n % 128) + 128) :: encodeULEB128Aux fuel (n / 128)

def encodeULEB128 (n : Nat) : List Nat := encodeULEB128Aux 10 n

theorem decodeULEB128Aux_encodeAux (k n acc shift fuel : Nat) (rest : List Nat)
    (hk : 0 < k) (hfit : n < 128 ^ k) (hf : (encodeULEB128Aux k n).length ≤ fuel) :
    decodeULEB128Aux fuel acc shift (encodeULEB128Aux k n ++ rest) = some (.mk (acc + n * shift) rest) := by
  induction k generalizing n acc shift fuel with
  | zero => omega
  | succ k ih =>
      simp only [encodeULEB128Aux] at hf ⊢
      by_cases h : n < 128
      · simp only [h, ↓reduceIte, List.cons_append, List.nil_append, List.length_singleton] at hf ⊢
        cases fuel with
        | zero => omega
        | succ f =>
            have h256 : Nat.blt n 256 = true := (nat_blt_true_iff _ _).mpr (by omega)
            have h128 : Nat.blt n 128 = true := (nat_blt_true_iff _ _).mpr h
            simp only [decodeULEB128Aux, h256, h128, ↓reduceIte, portable_mul]
      · simp only [h, ↓reduceIte, List.cons_append, List.length_cons] at hf ⊢
        cases fuel with
        | zero => omega
        | succ f =>
            have hkPos : 0 < k := by
              cases k with
              | zero => exfalso; exact h (by simpa using hfit)
              | succ _ => exact Nat.zero_lt_succ _
            have h256 : Nat.blt ((n % 128) + 128) 256 = true := (nat_blt_true_iff _ _).mpr (by omega)
            have h128 : Nat.blt ((n % 128) + 128) 128 = false := by
              cases hb : Nat.blt ((n % 128) + 128) 128
              · rfl
              · have := (nat_blt_true_iff _ _).mp hb; omega
            simp only [decodeULEB128Aux, h256, h128, Bool.false_eq_true, ↓reduceIte, portable_mul, portable_sub]
            have hsub : (n % 128) + 128 - 128 = n % 128 := by omega
            rw [hsub]
            have hdivFit : n / 128 < 128 ^ k := by
              rw [Nat.pow_succ] at hfit
              exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hfit)
            rw [ih (n / 128) (acc + n % 128 * shift) (shift * 128) f hkPos hdivFit (by omega)]
            have hdiv : n = n % 128 + (n / 128) * 128 := by omega
            have hEq : acc + n % 128 * shift + n / 128 * (shift * 128) = acc + n * shift := by
              calc acc + n % 128 * shift + n / 128 * (shift * 128)
                  = acc + (n % 128 + (n / 128) * 128) * shift := by
                      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 128 shift, ← Nat.mul_assoc, Nat.add_assoc]
                _ = acc + n * shift := by rw [← hdiv]
            rw [hEq]

theorem decodeULEB128_encode (n : Nat) (hn : n < 128 ^ 10) (rest : List Nat) :
    decodeULEB128 (encodeULEB128 n ++ rest) = some (.mk n rest) := by
  unfold decodeULEB128 encodeULEB128
  rw [listLen_eq]
  rw [decodeULEB128Aux_encodeAux 10 n 0 1 _ rest (by decide) hn (by simp; omega)]
  simp

def encodeI32Const (v : Nat) : List Nat :=
  let b0 := (v % 128) + 128
  let b1 := ((v / 128) % 128) + 128
  let b2 := ((v / 16384) % 128) + 128
  let b3 := ((v / 2097152) % 128) + 128
  let hi := (v / 268435456) % 16
  let b4 := if hi < 8 then hi else hi + 112
  [b0, b1, b2, b3, b4]

theorem decodeI32Const_encode (v : Nat) (hv : v < u32Limit) (rest : List Nat) :
    decodeI32Const (encodeI32Const v ++ rest) = some (.mk v rest) := by
  unfold encodeI32Const decodeI32Const u32Limit at *
  dsimp only [List.cons_append, List.nil_append]
  let hi := (v / 268435456) % 16
  let b4 := if hi < 8 then hi else hi + 112
  have hb0a : Nat.ble 128 ((v % 128) + 128) = true := (nat_ble_true_iff _ _).mpr (by omega)
  have hb0b : Nat.blt ((v % 128) + 128) 256 = true := (nat_blt_true_iff _ _).mpr (by omega)
  have hb1a : Nat.ble 128 (((v / 128) % 128) + 128) = true := (nat_ble_true_iff _ _).mpr (by omega)
  have hb1b : Nat.blt (((v / 128) % 128) + 128) 256 = true := (nat_blt_true_iff _ _).mpr (by omega)
  have hb2a : Nat.ble 128 (((v / 16384) % 128) + 128) = true := (nat_ble_true_iff _ _).mpr (by omega)
  have hb2b : Nat.blt (((v / 16384) % 128) + 128) 256 = true := (nat_blt_true_iff _ _).mpr (by omega)
  have hb3a : Nat.ble 128 (((v / 2097152) % 128) + 128) = true := (nat_ble_true_iff _ _).mpr (by omega)
  have hb3b : Nat.blt (((v / 2097152) % 128) + 128) 256 = true := (nat_blt_true_iff _ _).mpr (by omega)
  have hb4Cond : (if Nat.blt b4 8 then true else if Nat.ble 120 b4 then Nat.blt b4 128 else false) = true := by
    by_cases hhi : hi < 8
    · have hb4 : b4 = hi := if_pos hhi
      have hlt : Nat.blt b4 8 = true := (nat_blt_true_iff _ _).mpr (by omega)
      simp [hlt]
    · have hb4 : b4 = hi + 112 := if_neg hhi
      have hhiLt : hi < 16 := Nat.mod_lt _ (by decide)
      have hlt : Nat.blt b4 8 = false := by
        cases h : Nat.blt b4 8
        · rfl
        · have := (nat_blt_true_iff _ _).mp h; omega
      have hge : Nat.ble 120 b4 = true := (nat_ble_true_iff _ _).mpr (by omega)
      have hlt128 : Nat.blt b4 128 = true := (nat_blt_true_iff _ _).mpr (by omega)
      simp [hlt, hge, hlt128]
  have hhiRec : (if Nat.blt b4 8 then b4 else LexLeanRuntime.subtract b4 112) = hi := by
    by_cases hhi : hi < 8
    · have hb4 : b4 = hi := if_pos hhi
      rw [if_pos ((nat_blt_true_iff _ _).mpr (by omega)), hb4]
    · have hb4 : b4 = hi + 112 := if_neg hhi
      have hlt : ¬(b4 < 8) := by omega
      rw [if_neg (fun hc => hlt ((nat_blt_true_iff _ _).mp hc)), hb4, portable_sub]; omega
  simp only [hb0a, hb0b, hb1a, hb1b, hb2a, hb2b, hb3a, hb3b, ↓reduceIte]
  rw [hb4Cond]; rw [if_pos rfl]; rw [hhiRec]
  simp only [portable_sub, portable_mul]
  have hhiLt : v / 268435456 < 16 := by omega
  have hhiEq : hi = v / 268435456 := Nat.mod_eq_of_lt hhiLt
  congr 1; congr 1
  have h1 : v % 128 + 128 - 128 = v % 128 := by omega
  have h2 : v / 128 % 128 + 128 - 128 = v / 128 % 128 := by omega
  have h3 : v / 16384 % 128 + 128 - 128 = v / 16384 % 128 := by omega
  have h4 : v / 2097152 % 128 + 128 - 128 = v / 2097152 % 128 := by omega
  rw [h1, h2, h3, h4, hhiEq]; omega

mutual
def validInstr : Instr → Prop
  | .localGet i => i < u32Limit
  | .localSet i => i < u32Limit
  | .i32Const n => n < u32Limit
  | .ifI32 t e  => validInstrs t ∧ validInstrs e
  | .ifVoid t   => validInstrs t
  | _           => True

def validInstrs : List Instr → Prop
  | [] => True
  | i :: rest => validInstr i ∧ validInstrs rest
end

mutual
def encodeInstr : Instr → List Nat
  | .unreachable => [0]
  | .nop         => [1]
  | .drop        => [26]
  | .localGet i  => 32 :: encodeULEB128 i
  | .localSet i  => 33 :: encodeULEB128 i
  | .i32Const n  => 65 :: encodeI32Const n
  | .i32Eqz      => [69]
  | .i32Eq       => [70]
  | .i32Ne       => [71]
  | .i32LtU      => [73]
  | .i32GtU      => [75]
  | .i32LeU      => [77]
  | .i32GeU      => [79]
  | .i32Add      => [106]
  | .i32Sub      => [107]
  | .i32Mul      => [108]
  | .i32DivU     => [110]
  | .i32RemU     => [112]
  | .i32And      => [113]
  | .i32Or       => [114]
  | .ifI32 t e   => 4 :: 127 :: encodeInstrs t ++ 5 :: encodeInstrs e ++ [11]
  | .ifVoid t    => 4 :: 64 :: encodeInstrs t ++ [11]

def encodeInstrs : List Instr → List Nat
  | [] => []
  | i :: rest => encodeInstr i ++ encodeInstrs rest
end

theorem decodeInstrsAux_encode (fuel : Nat) (is : List Instr) (hv : validInstrs is)
    (term : Nat) (hterm : term = 11 ∨ term = 5) (rest : List Nat)
    (hf : (encodeInstrs is).length + 1 ≤ fuel) :
    decodeInstrsAux fuel (encodeInstrs is ++ term :: rest) = some (.mk is (term :: rest)) := by
  induction fuel generalizing is term rest with
  | zero => omega
  | succ f ih =>
      cases is with
      | nil =>
          rcases hterm with rfl | rfl
          · simp [encodeInstrs, decodeInstrsAux]
          · simp [encodeInstrs, decodeInstrsAux]
      | cons i more =>
          rcases hv with ⟨hv1, hvm⟩
          cases i with
          | unreachable | nop | drop | i32Eqz | i32Eq | i32Ne | i32LtU | i32GtU | i32LeU
          | i32GeU | i32Add | i32Sub | i32Mul | i32DivU | i32RemU | i32And | i32Or =>
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.nil_append,
                         decodeInstrsAux, List.length_cons] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [ih more hvm term hterm rest (by omega)]
          | localGet idx =>
              have hidx : idx < 128 ^ 10 := by unfold validInstr u32Limit at hv1; omega
              have hpos : 0 < (encodeULEB128 idx).length := by unfold encodeULEB128 encodeULEB128Aux; split <;> simp
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc,
                         decodeInstrsAux, List.length_append, List.length_cons] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]; rw [decodeULEB128_encode idx hidx]
              simp only
              rw [ih more hvm term hterm rest (by omega)]
          | localSet idx =>
              have hidx : idx < 128 ^ 10 := by unfold validInstr u32Limit at hv1; omega
              have hpos : 0 < (encodeULEB128 idx).length := by unfold encodeULEB128 encodeULEB128Aux; split <;> simp
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc,
                         decodeInstrsAux, List.length_append, List.length_cons] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]; rw [decodeULEB128_encode idx hidx]
              simp only
              rw [ih more hvm term hterm rest (by omega)]
          | i32Const n =>
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc,
                         decodeInstrsAux, List.length_append, List.length_cons] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]; rw [decodeI32Const_encode n hv1]
              simp only
              rw [ih more hvm term hterm rest (by simp [encodeI32Const] at hf; omega)]
          | ifI32 t e =>
              rcases hv1 with ⟨hvt, hve⟩
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.nil_append, List.append_assoc,
                         decodeInstrsAux, List.length_append, List.length_cons] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [ih t hvt 5 (Or.inr rfl) (encodeInstrs e ++ 11 :: (encodeInstrs more ++ term :: rest)) (by omega)]
              simp only [nat_beq_true_iff, ↓reduceIte]
              rw [ih e hve 11 (Or.inl rfl) (encodeInstrs more ++ term :: rest) (by omega)]
              simp only [nat_beq_true_iff, ↓reduceIte]
              rw [ih more hvm term hterm rest (by omega)]
          | ifVoid t =>
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.nil_append, List.append_assoc,
                         decodeInstrsAux, List.length_append, List.length_cons] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [ih t hv1 11 (Or.inl rfl) (encodeInstrs more ++ term :: rest) (by omega)]
              simp only [nat_beq_true_iff, ↓reduceIte]
              rw [ih more hvm term hterm rest (by omega)]

def encodeSection (secId : Nat) (payload : List Nat) : List Nat :=
  secId :: encodeULEB128 payload.length ++ payload

def encodeModule (m : WasmModule) : List Nat :=
  let typeSec := encodeSection 1
    ([1, 96] ++ encodeULEB128 m.numParams ++ List.replicate m.numParams 127 ++ [1, 127])
  let funcSec := encodeSection 3 [1, 0]
  let exportSec := encodeSection 7 [1, 1, 102, 0, 0]
  let localsDecl :=
    if m.numExtraLocals == 0 then [0]
    else [1] ++ encodeULEB128 m.numExtraLocals ++ [127]
  let funcBody := localsDecl ++ encodeInstrs m.body ++ [11]
  let codePayload := [1] ++ encodeULEB128 funcBody.length ++ funcBody
  let codeSec := encodeSection 10 codePayload
  wasmHeader ++ typeSec ++ funcSec ++ exportSec ++ codeSec

private theorem decodeSection_encode (secId : Nat) (payload rest : List Nat)
    (hlen : payload.length < 128 ^ 10) :
    decodeSection secId (encodeSection secId payload ++ rest) = some (.mk payload rest) := by
  unfold decodeSection encodeSection takeExact
  simp only [List.cons_append, List.append_assoc, Nat.beq_refl, ↓reduceIte]
  rw [decodeULEB128_encode payload.length hlen]
  simp only [listLen_eq, listTake_eq, listDrop_eq]
  have hle : Nat.ble payload.length (payload ++ rest).length = true :=
    (nat_ble_true_iff _ _).mpr (by simp)
  simp [hle]

/-- Binary Codec Round-Trip Theorem for the LexLean-generated decoder:
    decodeModule (encodeModule m) = some m for every valid WasmModule m. -/
theorem decodeModule_encodeModule (m : WasmModule) (hv : validInstrs m.body)
    (hnp : m.numParams < u32Limit) (hnlB : m.numExtraLocals < u32Limit)
    (hbodyB : (encodeInstrs m.body).length < u32Limit) :
    decodeModule (encodeModule m) = some m := by
  have h10 : ∀ x, x < u32Limit → x < 128 ^ 10 := by intro x hx; unfold u32Limit at hx; omega
  have hUlebLen : ∀ k x, (encodeULEB128Aux k x).length ≤ k := by
    intro k; induction k with
    | zero => intro x; simp [encodeULEB128Aux]
    | succ k ih => intro x; unfold encodeULEB128Aux; split <;> simp; exact ih _
  have hhdr : ∀ xs, (wasmHeader ++ xs).take 8 = wasmHeader := fun xs => by simp [wasmHeader]
  have hdrop : ∀ xs, (wasmHeader ++ xs).drop 8 = xs := fun xs => by simp [wasmHeader]
  cases m with
  | mk np nl body =>
    dsimp only at hv hnp hnlB hbodyB ⊢
    have hTypeLen : ([1, 96] ++ encodeULEB128 np ++ List.replicate np 127 ++ [1, 127]).length < 128 ^ 10 := by
      have := hUlebLen 10 np; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, encodeULEB128]; unfold u32Limit at hnp; omega
    cases nl with
    | zero =>
      have hBodyLen : ([0] ++ encodeInstrs body ++ [11]).length < 128 ^ 10 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; unfold u32Limit at hbodyB; omega
      have hCodeLen : ([1] ++ encodeULEB128 ([0] ++ encodeInstrs body ++ [11]).length ++ ([0] ++ encodeInstrs body ++ [11])).length < 128 ^ 10 := by
        have hu : (encodeULEB128 ([0] ++ encodeInstrs body ++ [11]).length).length ≤ 10 := hUlebLen 10 _
        simp only [List.length_append, List.length_singleton] at hu ⊢; unfold u32Limit at hbodyB; omega
      unfold decodeModule encodeModule
      dsimp only [beq_self_eq_true, ↓reduceIte]
      rw [listTake_eq, listDrop_eq, List.append_assoc, List.append_assoc, List.append_assoc, hhdr, hdrop, (natListEq_iff _ _).mpr rfl]
      rw [if_pos rfl]
      rw [decodeSection_encode 1 _ _ hTypeLen]; dsimp only
      rw [List.append_assoc, List.append_assoc]
      dsimp only [List.cons_append, List.nil_append]
      rw [Nat.beq_refl, if_pos rfl, Nat.beq_refl, if_pos rfl]
      rw [decodeULEB128_encode np (h10 _ hnp)]; dsimp only
      rw [listAppend_eq, listReplicateNat_eq, (natListEq_iff _ _).mpr rfl]; rw [if_pos rfl]
      rw [decodeSection_encode 3 _ _ (by change 2 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl]; rw [if_pos rfl]
      rw [decodeSection_encode 7 _ _ (by change 5 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl]; rw [if_pos rfl]
      have h10s := decodeSection_encode 10 (1 :: (encodeULEB128 ([0] ++ encodeInstrs body ++ [11]).length ++ ([0] ++ encodeInstrs body ++ [11]))) [] (by simpa [List.append_assoc] using hCodeLen)
      rw [List.append_nil] at h10s
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [h10s]; dsimp only
      rw [Nat.beq_refl, if_pos rfl]
      rw [decodeULEB128_encode _ hBodyLen]; dsimp only
      rw [listLen_eq, Nat.beq_refl, if_pos rfl]; dsimp only [List.cons_append, List.nil_append]; rw [Nat.beq_refl, if_pos rfl]
      rw [decodeInstrsAux_encode _ body hv 11 (Or.inl rfl) [] (by simp)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]
    | succ k =>
      have hne : (Nat.succ k == 0) = false := rfl
      have hLocsLen : ([1] ++ encodeULEB128 (k + 1) ++ [127]).length ≤ 12 := by
        have hu := hUlebLen 10 (k + 1); simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton, encodeULEB128]; omega
      have hBodyLen : (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11]).length < 128 ^ 10 := by
        simp only [List.length_append, List.length_singleton] at hLocsLen ⊢; unfold u32Limit at hbodyB; omega
      have hCodeLen : ([1] ++ encodeULEB128 (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11]).length ++ (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11])).length < 128 ^ 10 := by
        have hu : (encodeULEB128 (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11]).length).length ≤ 10 := hUlebLen 10 _
        simp only [List.length_append, List.length_singleton] at hu hLocsLen ⊢; unfold u32Limit at hbodyB; omega
      unfold decodeModule encodeModule
      dsimp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [listTake_eq, listDrop_eq, List.append_assoc, List.append_assoc, List.append_assoc, hhdr, hdrop, (natListEq_iff _ _).mpr rfl]
      rw [if_pos rfl]
      rw [decodeSection_encode 1 _ _ hTypeLen]; dsimp only
      rw [List.append_assoc, List.append_assoc]
      dsimp only [List.cons_append, List.nil_append]
      rw [Nat.beq_refl, if_pos rfl, Nat.beq_refl, if_pos rfl]
      rw [decodeULEB128_encode np (h10 _ hnp)]; dsimp only
      rw [listAppend_eq, listReplicateNat_eq, (natListEq_iff _ _).mpr rfl]; rw [if_pos rfl]
      rw [decodeSection_encode 3 _ _ (by change 2 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl]; rw [if_pos rfl]
      rw [decodeSection_encode 7 _ _ (by change 5 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl]; rw [if_pos rfl]
      have h10s := decodeSection_encode 10 (1 :: (encodeULEB128 ((1 :: (encodeULEB128 (k + 1) ++ [127])) ++ encodeInstrs body ++ [11]).length ++ ((1 :: (encodeULEB128 (k + 1) ++ [127])) ++ encodeInstrs body ++ [11]))) [] (by simpa [List.append_assoc] using hCodeLen)
      rw [List.append_nil] at h10s
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [h10s]; dsimp only
      rw [Nat.beq_refl, if_pos rfl]
      have hBodyLen' : ((1 :: (encodeULEB128 (k + 1) ++ [127])) ++ encodeInstrs body ++ [11]).length < 128 ^ 10 := by simpa [List.append_assoc] using hBodyLen
      rw [decodeULEB128_encode _ hBodyLen']; dsimp only
      rw [listLen_eq, Nat.beq_refl, if_pos rfl]; dsimp only [List.cons_append, List.nil_append]; rw [List.append_assoc, List.append_assoc]
      have h10f : Nat.beq 1 0 = false := rfl
      have hpos : Nat.blt 0 (k + 1) = true := (nat_blt_true_iff _ _).mpr (Nat.zero_lt_succ k)
      rw [h10f, if_neg Bool.false_ne_true, Nat.beq_refl, if_pos rfl]
      rw [decodeULEB128_encode (k + 1) (h10 _ hnlB)]; dsimp only
      dsimp only [List.cons_append, List.nil_append]; rw [Nat.beq_refl, if_pos rfl, hpos, if_pos rfl]
      rw [decodeInstrsAux_encode _ body hv 11 (Or.inl rfl) [] (by simp)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]

/-! ## Stage 3: Soundness Proof of Generated checkCert and checkModule -/

theorem letLimit_le_requiredTotalLocals (l : Nat) (c : Cert) : l ≤ requiredTotalLocals l c := by
  induction c with
  | cConstU32 | cConstBool | cVar | cConstFold _ | cConstTrap => simp [requiredTotalLocals]
  | cLet _ _ ih1 _ => simp only [requiredTotalLocals, natMax_eq]; exact Nat.le_trans ih1 (Nat.le_max_left _ _)
  | cIf _ _ _ ih1 _ _ => simp only [requiredTotalLocals, natMax_eq]; exact Nat.le_trans ih1 (Nat.le_max_left _ _)
  | cNot _ ih | cAddZeroRight _ ih | cAddZeroLeft _ ih | cSubZero _ ih
  | cMulOneRight _ ih | cMulOneLeft _ ih | cIfConstTrue _ ih | cIfConstFalse _ ih
  | cDoubleNot _ ih | cIfTrueVar _ ih => exact ih
  | cSimpleBin _ _ ih1 _ => simp only [requiredTotalLocals, natMax_eq]; exact Nat.le_trans ih1 (Nat.le_max_left _ _)
  | cCheckedAdd _ _ _ _ _ ih1 _ =>
      simp only [requiredTotalLocals, natMax_eq]
      exact Nat.le_trans ih1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  | cCheckedSub _ _ _ _ ih1 _ =>
      simp only [requiredTotalLocals, natMax_eq]
      exact Nat.le_trans ih1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  | cCheckedMul _ _ _ _ ih1 _ =>
      simp only [requiredTotalLocals, natMax_eq]
      exact Nat.le_trans ih1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

def localsPreserve (envLen letLimit scratchBase : Nat) (locs1 locs2 : List Nat) : Prop :=
  locs1.length = locs2.length ∧
  (∀ i, i < envLen → locs1[i]? = locs2[i]?) ∧
  (∀ i, letLimit ≤ i → i < scratchBase → locs1[i]? = locs2[i]?)

def locsMatchEnv (env : List Val) (locs : List Nat) : Prop :=
  ∀ (i : Nat) v, env[i]? = some v → locs[i]? = some (valToI32 v)

theorem localsPreserve_refl (e l s : Nat) (locs : List Nat) : localsPreserve e l s locs locs :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem localsPreserve_trans {e l s : Nat} {l1 l2 l3 : List Nat}
    (h1 : localsPreserve e l s l1 l2) (h2 : localsPreserve e l s l2 l3) :
    localsPreserve e l s l1 l3 :=
  ⟨h1.1.trans h2.1,
   fun i hi => (h1.2.1 i hi).trans (h2.2.1 i hi),
   fun i hl hs => (h1.2.2 i hl hs).trans (h2.2.2 i hl hs)⟩

theorem locsMatchEnv_of_preserve {env : List Val} {l s : Nat} {l1 l2 : List Nat}
    (hm : locsMatchEnv env l1) (hp : localsPreserve env.length l s l1 l2) :
    locsMatchEnv env l2 := by
  intro i v hv
  have hlt : i < env.length := by
    cases Nat.lt_or_ge i env.length with
    | inl h => exact h
    | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
  rw [← hp.2.1 i hlt]
  exact hm i v hv

theorem setLocal_spec {locs : List Nat} {idx v : Nat} (hlt : idx < locs.length) :
    setLocal locs idx v = some (locs.set idx v) ∧
    (locs.set idx v).length = locs.length ∧
    (locs.set idx v)[idx]? = some v ∧
    ∀ j, j ≠ idx → (locs.set idx v)[j]? = locs[j]? := by
  refine ⟨by simp [setLocal, hlt], by simp, by simp [hlt], ?_⟩
  intro j hj
  simp [List.getElem?_set_ne (Ne.symm hj)]

theorem bool_or_bit (b1 b2 : Bool) :
    (Nat.lor (boolToNat b1) (boolToNat b2)) = boolToNat (b1 || b2) := by
  cases b1 <;> cases b2 <;> decide

theorem bool_and_bit (b1 b2 : Bool) :
    (Nat.land (boolToNat b1) (boolToNat b2)) = boolToNat (b1 && b2) := by
  cases b1 <;> cases b2 <;> decide

theorem checkedAdd_overflow_iff (a b : Nat) (ha : a < u32Limit) (hb : b < u32Limit) :
    ((a + b) % u32Limit < a) ↔ ¬(a + b < u32Limit) := by
  unfold u32Limit at *
  constructor
  · intro hlt hsum
    rw [Nat.mod_eq_of_lt hsum] at hlt; omega
  · intro hge
    have hmod : (a + b) % 4294967296 = a + b - 4294967296 := by
      have h1 : a + b < 4294967296 + 4294967296 := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

theorem checkedMul_overflow_iff (a b : Nat) (ha : 0 < a) :
    (u32Max / a < b) ↔ ¬(a * b < u32Limit) := by
  have hle : b ≤ u32Max / a ↔ b * a ≤ u32Max := Nat.le_div_iff_mul_le ha
  rw [Nat.mul_comm b a] at hle
  unfold u32Max u32Limit at *; omega

private theorem evalInstrs_checkedAdd_tail
    (t1 t2 t3 a b : Nat) (stk locs3 : List Nat)
    (haLt : a < u32Limit) (hbLt : b < u32Limit)
    (ht12 : t1 < t2) (ht23 : t2 < t3) (ht3 : t3 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrs [.localSet t2, .localGet t1, .localGet t2, .i32Add, .localSet t3,
                .localGet t3, .localGet t1, .i32LtU, .ifVoid [.unreachable], .localGet t3] (b :: stk) locs3 =
      if a + b < u32Limit then WasmStep.ok ((a + b) :: stk) ((locs3.set t2 b).set t3 ((a + b) % u32Limit)) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) (by omega)
  rcases hset2 with ⟨hset2Eq, hset2Len, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  have hset3 := setLocal_spec (locs := locs3.set t2 b) (idx := t3) (v := (a + b) % u32Limit) (by omega)
  rcases hset3 with ⟨hset3Eq, _, hset3At, hset3Ne⟩
  have ht1'' : ((locs3.set t2 b).set t3 ((a + b) % u32Limit))[t1]? = some a := by
    rw [hset3Ne t1 (by omega)]; exact ht1'
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2Eq]; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1']; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2At]; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset3Eq]; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset3At]; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1'']; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]
  have hover := checkedAdd_overflow_iff a b haLt hbLt
  by_cases hsum : a + b < u32Limit
  · have hnotlt : ¬((a + b) % u32Limit < a) := by intro h; exact hover.mp h hsum
    have hcond : boolToNat (decide ((a + b) % u32Limit < a)) = 0 := by simp [hnotlt, boolToNat]
    rw [if_pos hsum, hcond]
    rw [evalInstrs_cons]; dsimp only [evalInstr]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset3At]; dsimp only
    rw [evalInstrs_nil, Nat.mod_eq_of_lt hsum]
  · have hlt : (a + b) % u32Limit < a := hover.mpr hsum
    have hcond : boolToNat (decide ((a + b) % u32Limit < a)) = 1 := by simp [hlt, boolToNat]
    rw [if_neg hsum, hcond]
    rw [evalInstrs_cons]; dsimp only [evalInstr]
    simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
    rw [evalInstrs_cons]; dsimp only [evalInstr]

private theorem evalInstrs_checkedSub_tail
    (t1 t2 a b : Nat) (stk locs3 : List Nat)
    (haLt : a < u32Limit) (ht12 : t1 < t2) (ht2 : t2 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrs [.localSet t2, .localGet t1, .localGet t2, .i32LtU, .ifVoid [.unreachable],
                .localGet t1, .localGet t2, .i32Sub] (b :: stk) locs3 =
      if b ≤ a then WasmStep.ok ((a - b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) ht2
  rcases hset2 with ⟨hset2Eq, _, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2Eq]; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1']; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2At]; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]
  by_cases hle : b ≤ a
  · have hnotlt : ¬(a < b) := by omega
    have hcond : boolToNat (decide (a < b)) = 0 := by simp [hnotlt, boolToNat]
    have hsubEq : (a + u32Limit - b) % u32Limit = a - b := by
      have h1 : a + u32Limit - b = (a - b) + u32Limit := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold u32Limit at *; omega)]
    rw [if_pos hle, hcond]
    rw [evalInstrs_cons]; dsimp only [evalInstr]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1']; dsimp only
    rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2At]; dsimp only
    rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [evalInstrs_nil, hsubEq]
  · have hlt : a < b := by omega
    have hcond : boolToNat (decide (a < b)) = 1 := by simp [hlt, boolToNat]
    rw [if_neg hle, hcond]
    rw [evalInstrs_cons]; dsimp only [evalInstr]
    simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
    rw [evalInstrs_cons]; dsimp only [evalInstr]

private theorem evalInstrs_checkedMul_tail
    (t1 t2 a b : Nat) (stk locs3 : List Nat)
    (ht12 : t1 < t2) (ht2 : t2 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrs [.localSet t2, .localGet t1,
                .ifVoid [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]],
                .localGet t1, .localGet t2, .i32Mul] (b :: stk) locs3 =
      if a * b < u32Limit then WasmStep.ok ((a * b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) ht2
  rcases hset2 with ⟨hset2Eq, _, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  have hmaxLt : u32Max < u32Limit := by decide
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2Eq]; dsimp only
  rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1']; dsimp only
  by_cases ha0 : a = 0
  · subst ha0
    have h0lt : 0 * b < u32Limit := by unfold u32Limit; omega
    rw [if_pos h0lt]
    rw [evalInstrs_cons]; dsimp only [evalInstr]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1']; dsimp only
    rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2At]; dsimp only
    rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [evalInstrs_nil, Nat.zero_mul, Nat.zero_mod]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have hover := checkedMul_overflow_iff a b hapos
    have hguard : evalInstrs [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]] stk (locs3.set t2 b) =
        if a * b < u32Limit then WasmStep.ok stk (locs3.set t2 b) else WasmStep.trap := by
      rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [if_pos hmaxLt]; dsimp only
      rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1']; dsimp only
      rw [evalInstrs_cons]; dsimp only [evalInstr]; simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
      rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2At]; dsimp only
      rw [evalInstrs_cons]; dsimp only [evalInstr]
      by_cases hmul : a * b < u32Limit
      · have hnotlt : ¬(u32Max / a < b) := by intro hlt; exact hover.mp hlt hmul
        have hcond : boolToNat (decide (u32Max / a < b)) = 0 := by simp [hnotlt, boolToNat]
        rw [if_pos hmul, hcond]
        rw [evalInstrs_cons]; dsimp only [evalInstr]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hlt : u32Max / a < b := hover.mpr hmul
        have hcond : boolToNat (decide (u32Max / a < b)) = 1 := by simp [hlt, boolToNat]
        rw [if_neg hmul, hcond]
        rw [evalInstrs_cons]; dsimp only [evalInstr]
        simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
        rw [evalInstrs_cons]; dsimp only [evalInstr]
    rw [evalInstrs_cons]; dsimp only [evalInstr]; simp only [bne_iff_ne, ne_eq, ha0, not_false_eq_true, ↓reduceIte, hguard]
    by_cases hmul : a * b < u32Limit
    · have hmulEq : (a * b) % u32Limit = a * b := Nat.mod_eq_of_lt hmul
      rw [if_pos hmul, if_pos hmul]; dsimp only
      rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [ht1']; dsimp only
      rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hset2At]; dsimp only
      rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [evalInstrs_nil, hmulEq]
    · rw [if_neg hmul, if_neg hmul]

theorem checkCert_sound (e : SrcExpr) (cert : Cert) (tenv : List SrcType) (env : List Val)
    (letLimit scratchBase totalLocals : Nat) (t : SrcType) (w : List Instr)
    (stk locs : List Nat)
    (hcheck : checkCert env.length letLimit scratchBase totalLocals e cert = some w)
    (ht : typeOf tenv e = some t)
    (hm : envMatches tenv env)
    (hlocs : locsMatchEnv env locs)
    (hlen : locs.length = totalLocals)
    (hel : env.length ≤ letLimit)
    (hls : letLimit ≤ scratchBase)
    (hlo : letLimit ≤ totalLocals) :
    match evalExpr env e with
    | .val v => ∃ locs', evalInstrs w stk locs = .ok (valToI32 v :: stk) locs' ∧
                         localsPreserve env.length letLimit scratchBase locs locs'
    | .trap  => evalInstrs w stk locs = .trap
    | .stuck => False := by
  induction cert generalizing e tenv env scratchBase t w stk locs with
  | cConstU32 =>
      cases e with
      | constU32 n =>
          simp only [checkCert] at hcheck
          split at hcheck
          · rename_i hn
            injection hcheck with hw; subst hw
            have hnLt : n < u32Limit := (nat_blt_true_iff _ _).mp hn
            simp only [evalExpr, evalInstrs, evalInstr, hnLt, ↓reduceIte, valToI32]
            exact ⟨locs, rfl, localsPreserve_refl _ _ _ _⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cConstBool =>
      cases e with
      | constBool b =>
          simp only [checkCert] at hcheck
          injection hcheck with hw; subst hw
          cases b <;> simp only [evalExpr, evalInstrs, evalInstr, valToI32, u32Limit,
            show (0 : Nat) < 4294967296 by decide, show (1 : Nat) < 4294967296 by decide, ↓reduceIte]
          · exact ⟨locs, rfl, localsPreserve_refl _ _ _ _⟩
          · exact ⟨locs, rfl, localsPreserve_refl _ _ _ _⟩
      | _ => simp [checkCert] at hcheck
  | cVar =>
      cases e with
      | var idx =>
          simp only [checkCert] at hcheck
          split at hcheck
          · injection hcheck with hw; subst hw
            simp only [typeOf, listGet_eq] at ht
            rcases hm.2 idx t ht with ⟨v, hv, _⟩
            have hl := hlocs idx v hv
            simp only [evalExpr, listGet_eq, hv, evalInstrs, evalInstr, hl]
            exact ⟨locs, rfl, localsPreserve_refl _ _ _ _⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cLet cRhs cBody ihr ihb =>
      cases e with
      | letE rhs body =>
          simp only [checkCert] at hcheck
          split at hcheck
          · rename_i hltL
            have hltL' : env.length < letLimit := (nat_blt_true_iff _ _).mp hltL
            cases hr : checkCert env.length letLimit scratchBase totalLocals rhs cRhs with
            | none => rw [hr] at hcheck; cases hcheck
            | some wRhs =>
                rw [hr] at hcheck
                cases hb : checkCert (env.length + 1) letLimit scratchBase totalLocals body cBody with
                | none => rw [hb] at hcheck; cases hcheck
                | some wBody =>
                    rw [hb] at hcheck; injection hcheck with hw; subst hw
                    simp only [listAppend_eq]
                    simp only [typeOf] at ht
                    cases htr : typeOf tenv rhs with
                    | none => rw [htr] at ht; cases ht
                    | some tRhs =>
                        rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
                        have hsoundR := ihr rhs tenv env scratchBase tRhs wRhs stk locs hr htr hm hlocs hlen hel hls
                        rcases typeOf_sound rhs tenv env tRhs htr hm with ⟨vR, hevR, hvR⟩ | htrapR
                        · rw [hevR] at hsoundR
                          rcases hsoundR with ⟨locs1, hevWR, hpresR⟩
                          have hlen1 : locs1.length = totalLocals := hpresR.1.symm.trans hlen
                          have hset := setLocal_spec (locs := locs1) (idx := env.length) (v := valToI32 vR) (by omega)
                          rcases hset with ⟨hsetEq, hsetLen, hsetAt, hsetNe⟩
                          let locs2 := locs1.set env.length (valToI32 vR)
                          have hlocs2 : locsMatchEnv (env ++ [vR]) locs2 := by
                            intro i v hv
                            by_cases hi : i < env.length
                            · rw [List.getElem?_append_left hi] at hv
                              have h1 := locsMatchEnv_of_preserve hlocs hpresR i v hv
                              dsimp [locs2]; rw [hsetNe i (by omega)]; exact h1
                            · have hge : env.length ≤ i := Nat.le_of_not_lt hi
                              rw [List.getElem?_append_right hge] at hv
                              have h0 : i - env.length = 0 := by
                                cases hk : i - env.length with | zero => rfl | succ k => simp [hk] at hv
                              have hieq : i = env.length := by omega
                              simp [h0] at hv; subst hv; rw [hieq]; exact hsetAt
                          have hb' : checkCert (env ++ [vR]).length letLimit scratchBase totalLocals body cBody = some wBody := by
                            simpa using hb
                          have hsoundB := ihb body (tenv ++ [tRhs]) (env ++ [vR]) scratchBase t wBody stk locs2
                            hb' ht (envMatches_append hm hvR) hlocs2 (by simp [locs2, hsetLen, ← hpresR.1, hlen]) (by simp; omega) hls
                          have hstep : evalInstrs (wRhs ++ Instr.localSet env.length :: wBody) stk locs = evalInstrs wBody stk locs2 := by
                            rw [evalInstrs_append, hevWR]; dsimp only; rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hsetEq]
                          simp only [evalExpr, hevR, listSnoc_eq]
                          cases hevB : evalExpr (env ++ [vR]) body with
                          | val vB =>
                              rw [hevB] at hsoundB
                              rcases hsoundB with ⟨locs3, hevWB, hpresB⟩
                              refine ⟨locs3, by rw [hstep, hevWB], ?_⟩
                              have hlen3 : locs.length = locs3.length := by rw [hpresR.1, ← hsetLen, hpresB.1]
                              refine ⟨hlen3, ?_, ?_⟩
                              · intro i hi
                                rw [hpresR.2.1 i hi, ← hsetNe i (by omega)]
                                exact hpresB.2.1 i (by simp; omega)
                              · intro i hli hsi
                                rw [hpresR.2.2 i hli hsi, ← hsetNe i (by omega)]
                                exact hpresB.2.2 i hli hsi
                          | trap => rw [hevB] at hsoundB; rw [hstep, hsoundB]
                          | stuck => rw [hevB] at hsoundB; exact hsoundB
                        · rw [htrapR] at hsoundR
                          simp only [evalExpr, htrapR, evalInstrs_append, hsoundR]
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cIf cC cT cE ihc iht ihe =>
      cases e with
      | ifE cond thn els =>
          simp only [checkCert] at hcheck
          cases hc : checkCert env.length letLimit scratchBase totalLocals cond cC with
          | none => rw [hc] at hcheck; dsimp only at hcheck; cases hcheck
          | some wC =>
              rw [hc] at hcheck
              cases ht' : checkCert env.length letLimit scratchBase totalLocals thn cT with
              | none => rw [ht'] at hcheck; cases hcheck
              | some wT =>
                  rw [ht'] at hcheck
                  cases he' : checkCert env.length letLimit scratchBase totalLocals els cE with
                  | none => rw [he'] at hcheck; cases hcheck
                  | some wE =>
                      rw [he'] at hcheck; injection hcheck with hw; subst hw
                      simp only [listAppend_eq]
                      simp only [typeOf] at ht
                      cases htc : typeOf tenv cond with
                      | none => rw [htc] at ht; cases ht
                      | some tc =>
                          rw [htc] at ht
                          cases tc with
                          | u32 => cases ht
                          | bool =>
                              dsimp only at ht
                              cases htt : typeOf tenv thn with
                              | none => rw [htt] at ht; cases ht
                              | some tt =>
                                  rw [htt] at ht
                                  cases hte : typeOf tenv els with
                                  | none => rw [hte] at ht; cases ht
                                  | some te =>
                                      rw [hte] at ht; dsimp only at ht
                                      split at ht
                                      · rename_i hteqB
                                        have hteq : tt = te := (srcTypeEq_iff _ _).mp hteqB
                                        injection ht with htEq; subst htEq; subst hteq
                                        have hsc := ihc cond tenv env scratchBase .bool wC stk locs hc htc hm hlocs hlen hel hls
                                        rcases typeOf_sound cond tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                                        · rw [hevc] at hsc
                                          rcases hsc with ⟨locs1, hevWC, hpresC⟩
                                          cases vc with
                                          | u32 _ => cases hvc
                                          | b flag =>
                                              have hlocs1 := locsMatchEnv_of_preserve hlocs hpresC
                                              have hlen1 : locs1.length = totalLocals := hpresC.1.symm.trans hlen
                                              cases flag
                                              · have hse := ihe els tenv env scratchBase tt wE stk locs1 he' hte hm hlocs1 hlen1 hel hls
                                                have hstep : evalInstrs (wC ++ [Instr.ifI32 wT wE]) stk locs = evalInstrs wE stk locs1 := by
                                                  rw [evalInstrs_append, hevWC]
                                                  dsimp only
                                                  rw [evalInstrs_cons]
                                                  dsimp only [evalInstr, valToI32]
                                                  change (match evalInstrs wE stk locs1 with | .ok s l => evalInstrs [] s l | .trap => .trap | .stuck => .stuck) = _
                                                  cases evalInstrs wE stk locs1 <;> rfl
                                                simp only [evalExpr, hevc, Bool.false_eq_true, ↓reduceIte]
                                                cases heve : evalExpr env els with
                                                | val ve => rw [heve] at hse; rcases hse with ⟨locs2, h2, hp2⟩; exact ⟨locs2, by rw [hstep, h2], localsPreserve_trans hpresC hp2⟩
                                                | trap => rw [heve] at hse; rw [hstep, hse]
                                                | stuck => rw [heve] at hse; exact hse
                                              · have hst := iht thn tenv env scratchBase tt wT stk locs1 ht' htt hm hlocs1 hlen1 hel hls
                                                have hstep : evalInstrs (wC ++ [Instr.ifI32 wT wE]) stk locs = evalInstrs wT stk locs1 := by
                                                  rw [evalInstrs_append, hevWC]
                                                  dsimp only
                                                  rw [evalInstrs_cons]
                                                  dsimp only [evalInstr, valToI32]
                                                  change (match evalInstrs wT stk locs1 with | .ok s l => evalInstrs [] s l | .trap => .trap | .stuck => .stuck) = _
                                                  cases evalInstrs wT stk locs1 <;> rfl
                                                simp only [evalExpr, hevc, ↓reduceIte]
                                                cases hevt : evalExpr env thn with
                                                | val vt => rw [hevt] at hst; rcases hst with ⟨locs2, h2, hp2⟩; exact ⟨locs2, by rw [hstep, h2], localsPreserve_trans hpresC hp2⟩
                                                | trap => rw [hevt] at hst; rw [hstep, hst]
                                                | stuck => rw [hevt] at hst; exact hst
                                        · rw [htrapC] at hsc; simp only [evalExpr, htrapC, evalInstrs_append, hsc]
                                      · cases ht
      | _ => simp [checkCert] at hcheck
  | cNot cS ih =>
      cases e with
      | notE sub =>
          simp only [checkCert] at hcheck
          cases hs : checkCert env.length letLimit scratchBase totalLocals sub cS with
          | none => rw [hs] at hcheck; cases hcheck
          | some wS =>
              rw [hs] at hcheck; injection hcheck with hw; subst hw
              simp only [listAppend_eq]
              simp only [typeOf] at ht
              cases hts : typeOf tenv sub with
              | none => rw [hts] at ht; cases ht
              | some ts =>
                  rw [hts] at ht
                  cases ts with
                  | u32 => cases ht
                  | bool =>
                      injection ht with htEq; subst htEq
                      have hss := ih sub tenv env scratchBase .bool wS stk locs hs hts hm hlocs hlen hel hls
                      rcases typeOf_sound sub tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrapS
                      · rw [hevs] at hss
                        rcases hss with ⟨locs1, hevWS, hpresS⟩
                        cases vs with
                        | u32 _ => cases hvs
                        | b flag =>
                            cases flag <;> simp only [evalExpr, hevs, evalInstrs_append, hevWS, evalInstrs, evalInstr, valToI32, boolToNat]
                            · exact ⟨locs1, rfl, hpresS⟩
                            · exact ⟨locs1, rfl, hpresS⟩
                      · rw [htrapS] at hss; simp only [evalExpr, htrapS, evalInstrs_append, hss]
      | _ => simp [checkCert] at hcheck
  | cSimpleBin cL cR ihl ihr =>
      cases e with
      | binE op l r =>
          simp only [checkCert] at hcheck
          cases hsw : simpleBinWasm op with
          | none => rw [hsw] at hcheck; cases hcheck
          | some wi =>
              rw [hsw] at hcheck
              cases hl : checkCert env.length letLimit scratchBase totalLocals l cL with
              | none => rw [hl] at hcheck; cases hcheck
              | some wL =>
                  rw [hl] at hcheck
                  cases hr : checkCert env.length letLimit scratchBase totalLocals r cR with
                  | none => rw [hr] at hcheck; cases hcheck
                  | some wR =>
                      rw [hr] at hcheck; injection hcheck with hw; subst hw
                      simp only [listAppend_eq]
                      simp only [typeOf] at ht
                      cases htl : typeOf tenv l with
                      | none => rw [htl] at ht; cases ht
                      | some tl =>
                          rw [htl] at ht; dsimp only at ht
                          split at ht
                          · rename_i hleq
                            have htlEq : tl = binOpLhsType op := (srcTypeEq_iff _ _).mp hleq
                            subst htlEq
                            cases htr : typeOf tenv r with
                            | none => rw [htr] at ht; cases ht
                            | some tr =>
                                rw [htr] at ht; dsimp only at ht
                                split at ht
                                · rename_i hreq
                                  have htrEq : tr = binOpLhsType op := (srcTypeEq_iff _ _).mp hreq
                                  subst htrEq
                                  injection ht with htEq; subst htEq
                                  have hsl := ihl l tenv env scratchBase (binOpLhsType op) wL stk locs hl htl hm hlocs hlen hel hls
                                  rcases typeOf_sound l tenv env (binOpLhsType op) htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                  · rw [hevl] at hsl
                                    rcases hsl with ⟨locs1, hevWL, hpresL⟩
                                    have hlocs1 := locsMatchEnv_of_preserve hlocs hpresL
                                    have hlen1 : locs1.length = totalLocals := hpresL.1.symm.trans hlen
                                    have hsr := ihr r tenv env scratchBase (binOpLhsType op) wR (valToI32 vl :: stk) locs1 hr htr hm hlocs1 hlen1 hel hls
                                    rcases typeOf_sound r tenv env (binOpLhsType op) htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                    · rw [hevr] at hsr
                                      rcases hsr with ⟨locs2, hevWR, hpresR⟩
                                      have hpres := localsPreserve_trans hpresL hpresR
                                      have hstep : evalInstrs (wL ++ (wR ++ [wi])) stk locs = evalInstrs [wi] (valToI32 vr :: valToI32 vl :: stk) locs2 := by
                                        rw [evalInstrs_append, hevWL]; dsimp only; rw [evalInstrs_append, hevWR]
                                      simp only [evalExpr, hevl, hevr]
                                      cases op <;> simp [simpleBinWasm] at hsw <;> subst hsw <;>
                                        cases vl <;> cases vr <;> simp [binOpLhsType, valHasType] at hvl hvr
                                      all_goals (rename_i a b)
                                      · by_cases hb0 : b = 0
                                        · subst hb0; simp [evalBinOp, hstep, evalInstrs, evalInstr, valToI32]
                                        · have hne : (b == 0) = false := beq_false_of_ne hb0
                                          have hbeq0 : Nat.beq b 0 = false := by cases h : Nat.beq b 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
                                          simp only [evalBinOp, hbeq0, Bool.false_eq_true, ↓reduceIte, portable_quot, portable_rem, hne]
                                          exact ⟨locs2, by simp [hstep, evalInstrs, evalInstr, valToI32, hb0, hne], hpres⟩
                                      · by_cases hb0 : b = 0
                                        · subst hb0; simp [evalBinOp, hstep, evalInstrs, evalInstr, valToI32]
                                        · have hne : (b == 0) = false := beq_false_of_ne hb0
                                          have hbeq0 : Nat.beq b 0 = false := by cases h : Nat.beq b 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
                                          simp only [evalBinOp, hbeq0, Bool.false_eq_true, ↓reduceIte, portable_quot, portable_rem, hne]
                                          exact ⟨locs2, by simp [hstep, evalInstrs, evalInstr, valToI32, hb0, hne], hpres⟩
                                      · refine ⟨locs2, ?_, hpres⟩
                                        by_cases h : a = b
                                        · subst h; simp [evalBinOp, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                        · have hbeq : Nat.beq a b = false := by cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
                                          simp [evalBinOp, h, hbeq, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                      · refine ⟨locs2, ?_, hpres⟩
                                        by_cases h : a = b
                                        · subst h; simp [evalBinOp, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                        · have hbeq : Nat.beq a b = false := by cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
                                          simp [evalBinOp, h, hbeq, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                      · refine ⟨locs2, ?_, hpres⟩
                                        by_cases h : a < b
                                        · have hblt : Nat.blt a b = true := (nat_blt_true_iff _ _).mpr h
                                          simp [evalBinOp, h, hblt, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                        · have hblt : Nat.blt a b = false := by cases hb : Nat.blt a b; rfl; exact absurd ((nat_blt_true_iff _ _).mp hb) h
                                          simp [evalBinOp, h, hblt, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                      · refine ⟨locs2, ?_, hpres⟩
                                        by_cases h : a ≤ b
                                        · have hble : Nat.ble a b = true := (nat_ble_true_iff _ _).mpr h
                                          simp [evalBinOp, h, hble, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                        · have hble : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd ((nat_ble_true_iff _ _).mp hb) h
                                          simp [evalBinOp, h, hble, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                      · refine ⟨locs2, ?_, hpres⟩
                                        by_cases h : b < a
                                        · have hblt : Nat.blt b a = true := (nat_blt_true_iff _ _).mpr h
                                          simp [evalBinOp, h, hblt, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                        · have hblt : Nat.blt b a = false := by cases hb : Nat.blt b a; rfl; exact absurd ((nat_blt_true_iff _ _).mp hb) h
                                          simp [evalBinOp, h, hblt, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                      · refine ⟨locs2, ?_, hpres⟩
                                        by_cases h : b ≤ a
                                        · have hble : Nat.ble b a = true := (nat_ble_true_iff _ _).mpr h
                                          simp [evalBinOp, h, hble, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                        · have hble : Nat.ble b a = false := by cases hb : Nat.ble b a; rfl; exact absurd ((nat_ble_true_iff _ _).mp hb) h
                                          simp [evalBinOp, h, hble, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                      · refine ⟨locs2, ?_, hpres⟩
                                        cases a <;> cases b <;> simp [evalBinOp, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                      · refine ⟨locs2, ?_, hpres⟩
                                        cases a <;> cases b <;> simp [evalBinOp, hstep, evalInstrs, evalInstr, valToI32, boolToNat]
                                    · rw [htrapR] at hsr
                                      simp only [evalExpr, hevl, htrapR, evalInstrs_append, hevWL, hsr]
                                  · rw [htrapL] at hsl
                                    simp only [evalExpr, htrapL, evalInstrs_append, hsl]
                                · cases ht
                          · cases ht
      | _ => simp [checkCert] at hcheck
  | cCheckedAdd t1 t2 t3 cL cR ihl ihr =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedAdd =>
              simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_beq_true_iff, nat_blt_true_iff] at hcheck
              split at hcheck
              · rename_i hguard
                rcases hguard with ⟨ht1ge, ht2eq, ht3eq, ht3lt⟩
                cases hl : checkCert env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw
                        simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht
                            split at ht
                            · rename_i hleq
                              have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq
                              subst htlEq
                              cases htr : typeOf tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht
                                  split at ht
                                  · rename_i hreq
                                    have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq
                                    subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound l tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl
                                      rcases hsl with ⟨locs1, hevWL, hpresL⟩
                                      cases vl with
                                      | b _ => cases hvl
                                      | u32 a =>
                                          have hlen1 : locs1.length = totalLocals := hpresL.1.symm.trans hlen
                                          have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := a) (by omega)
                                          rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                                          let locs2 := locs1.set t1 a
                                          have hlen2 : locs2.length = totalLocals := by dsimp [locs2]; omega
                                          have hlocs2 : locsMatchEnv env locs2 := by
                                            intro i v hv
                                            have hi : i < env.length := by
                                              cases Nat.lt_or_ge i env.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
                                            dsimp [locs2]; rw [hset1Ne i (by omega)]
                                            exact locsMatchEnv_of_preserve hlocs hpresL i v hv
                                          have hsr := ihr r tenv env (t1 + 1) .u32 wR stk locs2 hr htr hm hlocs2 hlen2 hel (by omega)
                                          rcases typeOf_sound r tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                          · rw [hevr] at hsr
                                            rcases hsr with ⟨locs3, hevWR, hpresR⟩
                                            cases vr with
                                            | b _ => cases hvr
                                            | u32 b =>
                                                have hlen3 : locs3.length = totalLocals := hpresR.1.symm.trans hlen2
                                                have ht1Locs3 : locs3[t1]? = some a := by
                                                  rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                                have htail := evalInstrs_checkedAdd_tail t1 t2 t3 a b stk locs3 hvl hvr (by omega) (by omega) (by omega) ht1Locs3
                                                have hstep : evalInstrs (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .localGet t2, .i32Add, .localSet t3, .localGet t3, .localGet t1, .i32LtU, .ifVoid [.unreachable], .localGet t3])) stk locs =
                                                    if a + b < u32Limit then WasmStep.ok ((a + b) :: stk) ((locs3.set t2 b).set t3 ((a + b) % u32Limit)) else WasmStep.trap := by
                                                  rw [evalInstrs_append, hevWL]; dsimp only; rw [evalInstrs_cons]; dsimp only [evalInstr, valToI32]; rw [hset1Eq]; dsimp only
                                                  rw [evalInstrs_append, hevWR]; exact htail
                                                simp only [evalExpr, hevl, hevr, evalBinOp]
                                                by_cases hsum : a + b < u32Limit
                                                · have hblt : Nat.blt (a + b) u32Limit = true := (nat_blt_true_iff _ _).mpr hsum
                                                  simp only [hblt, ↓reduceIte, valToI32]
                                                  refine ⟨(locs3.set t2 b).set t3 ((a + b) % u32Limit), by rw [hstep, if_pos hsum], ?_⟩
                                                  refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                                  · intro i hi
                                                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                                                        ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                                  · intro i hli hsi
                                                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                                                        ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli (by omega)]
                                                · have hblt : Nat.blt (a + b) u32Limit = false := by cases h : Nat.blt (a + b) u32Limit; rfl; exact absurd ((nat_blt_true_iff _ _).mp h) hsum
                                                  simp only [hblt, Bool.false_eq_true, ↓reduceIte]
                                                  rw [hstep, if_neg hsum]
                                          · rw [htrapR] at hsr
                                            simp only [evalExpr, hevl, htrapR]
                                            rw [evalInstrs_append, hevWL]; dsimp only; rw [evalInstrs_cons]; dsimp only [evalInstr, valToI32]; rw [hset1Eq]; dsimp only
                                            rw [evalInstrs_append, hsr]
                                    · rw [htrapL] at hsl; simp only [evalExpr, htrapL, evalInstrs_append, hsl]
                                  · cases ht
                            · cases ht
              · cases hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cCheckedSub t1 t2 cL cR ihl ihr =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedSub =>
              simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_beq_true_iff, nat_blt_true_iff] at hcheck
              split at hcheck
              · rename_i hguard
                rcases hguard with ⟨ht1ge, ht2eq, ht2lt⟩
                cases hl : checkCert env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw
                        simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht
                            split at ht
                            · rename_i hleq
                              have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq
                              subst htlEq
                              cases htr : typeOf tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht
                                  split at ht
                                  · rename_i hreq
                                    have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq
                                    subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound l tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl
                                      rcases hsl with ⟨locs1, hevWL, hpresL⟩
                                      cases vl with
                                      | b _ => cases hvl
                                      | u32 a =>
                                          have hlen1 : locs1.length = totalLocals := hpresL.1.symm.trans hlen
                                          have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := a) (by omega)
                                          rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                                          let locs2 := locs1.set t1 a
                                          have hlen2 : locs2.length = totalLocals := by dsimp [locs2]; omega
                                          have hlocs2 : locsMatchEnv env locs2 := by
                                            intro i v hv
                                            have hi : i < env.length := by
                                              cases Nat.lt_or_ge i env.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
                                            dsimp [locs2]; rw [hset1Ne i (by omega)]
                                            exact locsMatchEnv_of_preserve hlocs hpresL i v hv
                                          have hsr := ihr r tenv env (t1 + 1) .u32 wR stk locs2 hr htr hm hlocs2 hlen2 hel (by omega)
                                          rcases typeOf_sound r tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                          · rw [hevr] at hsr
                                            rcases hsr with ⟨locs3, hevWR, hpresR⟩
                                            cases vr with
                                            | b _ => cases hvr
                                            | u32 b =>
                                                have hlen3 : locs3.length = totalLocals := hpresR.1.symm.trans hlen2
                                                have ht1Locs3 : locs3[t1]? = some a := by
                                                  rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                                have htail := evalInstrs_checkedSub_tail t1 t2 a b stk locs3 hvl (by omega) (by omega) ht1Locs3
                                                have hstep : evalInstrs (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .localGet t2, .i32LtU, .ifVoid [.unreachable], .localGet t1, .localGet t2, .i32Sub])) stk locs =
                                                    if b ≤ a then WasmStep.ok ((a - b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
                                                  rw [evalInstrs_append, hevWL]; dsimp only; rw [evalInstrs_cons]; dsimp only [evalInstr, valToI32]; rw [hset1Eq]; dsimp only
                                                  rw [evalInstrs_append, hevWR]; exact htail
                                                simp only [evalExpr, hevl, hevr, evalBinOp, portable_sub]
                                                by_cases hle : b ≤ a
                                                · have hble : Nat.ble b a = true := (nat_ble_true_iff _ _).mpr hle
                                                  simp only [hble, ↓reduceIte, valToI32]
                                                  refine ⟨locs3.set t2 b, by rw [hstep, if_pos hle], ?_⟩
                                                  refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                                  · intro i hi
                                                    rw [List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                                  · intro i hli hsi
                                                    rw [List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli (by omega)]
                                                · have hble : Nat.ble b a = false := by cases h : Nat.ble b a; rfl; exact absurd ((nat_ble_true_iff _ _).mp h) hle
                                                  simp only [hble, Bool.false_eq_true, ↓reduceIte]
                                                  rw [hstep, if_neg hle]
                                          · rw [htrapR] at hsr
                                            simp only [evalExpr, hevl, htrapR]
                                            rw [evalInstrs_append, hevWL]; dsimp only; rw [evalInstrs_cons]; dsimp only [evalInstr, valToI32]; rw [hset1Eq]; dsimp only
                                            rw [evalInstrs_append, hsr]
                                    · rw [htrapL] at hsl; simp only [evalExpr, htrapL, evalInstrs_append, hsl]
                                  · cases ht
                            · cases ht
              · cases hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cCheckedMul t1 t2 cL cR ihl ihr =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedMul =>
              simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_beq_true_iff, nat_blt_true_iff] at hcheck
              split at hcheck
              · rename_i hguard
                rcases hguard with ⟨ht1ge, ht2eq, ht2lt⟩
                cases hl : checkCert env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw
                        simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht
                            split at ht
                            · rename_i hleq
                              have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq
                              subst htlEq
                              cases htr : typeOf tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht
                                  split at ht
                                  · rename_i hreq
                                    have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq
                                    subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound l tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl
                                      rcases hsl with ⟨locs1, hevWL, hpresL⟩
                                      cases vl with
                                      | b _ => cases hvl
                                      | u32 a =>
                                          have hlen1 : locs1.length = totalLocals := hpresL.1.symm.trans hlen
                                          have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := a) (by omega)
                                          rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                                          let locs2 := locs1.set t1 a
                                          have hlen2 : locs2.length = totalLocals := by dsimp [locs2]; omega
                                          have hlocs2 : locsMatchEnv env locs2 := by
                                            intro i v hv
                                            have hi : i < env.length := by
                                              cases Nat.lt_or_ge i env.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
                                            dsimp [locs2]; rw [hset1Ne i (by omega)]
                                            exact locsMatchEnv_of_preserve hlocs hpresL i v hv
                                          have hsr := ihr r tenv env (t1 + 1) .u32 wR stk locs2 hr htr hm hlocs2 hlen2 hel (by omega)
                                          rcases typeOf_sound r tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                          · rw [hevr] at hsr
                                            rcases hsr with ⟨locs3, hevWR, hpresR⟩
                                            cases vr with
                                            | b _ => cases hvr
                                            | u32 b =>
                                                have hlen3 : locs3.length = totalLocals := hpresR.1.symm.trans hlen2
                                                have ht1Locs3 : locs3[t1]? = some a := by
                                                  rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                                have htail := evalInstrs_checkedMul_tail t1 t2 a b stk locs3 (by omega) (by omega) ht1Locs3
                                                have hstep : evalInstrs (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .ifVoid [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]], .localGet t1, .localGet t2, .i32Mul])) stk locs =
                                                    if a * b < u32Limit then WasmStep.ok ((a * b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
                                                  rw [evalInstrs_append, hevWL]; dsimp only; rw [evalInstrs_cons]; dsimp only [evalInstr, valToI32]; rw [hset1Eq]; dsimp only
                                                  rw [evalInstrs_append, hevWR]; exact htail
                                                simp only [evalExpr, hevl, hevr, evalBinOp, portable_mul]
                                                by_cases hmul : a * b < u32Limit
                                                · have hblt : Nat.blt (a * b) u32Limit = true := (nat_blt_true_iff _ _).mpr hmul
                                                  simp only [hblt, ↓reduceIte, valToI32]
                                                  refine ⟨locs3.set t2 b, by rw [hstep, if_pos hmul], ?_⟩
                                                  refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                                  · intro i hi
                                                    rw [List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                                  · intro i hli hsi
                                                    rw [List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli (by omega)]
                                                · have hblt : Nat.blt (a * b) u32Limit = false := by cases h : Nat.blt (a * b) u32Limit; rfl; exact absurd ((nat_blt_true_iff _ _).mp h) hmul
                                                  simp only [hblt, Bool.false_eq_true, ↓reduceIte]
                                                  rw [hstep, if_neg hmul]
                                          · rw [htrapR] at hsr
                                            simp only [evalExpr, hevl, htrapR]
                                            rw [evalInstrs_append, hevWL]; dsimp only; rw [evalInstrs_cons]; dsimp only [evalInstr, valToI32]; rw [hset1Eq]; dsimp only
                                            rw [evalInstrs_append, hsr]
                                    · rw [htrapL] at hsl; simp only [evalExpr, htrapL, evalInstrs_append, hsl]
                                  · cases ht
                            · cases ht
              · cases hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cConstFold n =>
      simp only [checkCert, ite_false_eq_true, nat_blt_true_iff] at hcheck
      split at hcheck
      · rename_i hcond
        rcases hcond with ⟨hc, hn⟩
        rw [evalExpr_closed e hc env]
        cases hev : evalExpr [] e with
        | trap => rw [hev] at hcheck; cases hcheck
        | stuck => rw [hev] at hcheck; cases hcheck
        | val v =>
            rw [hev] at hcheck
            cases v with
            | u32 k =>
                dsimp only at hcheck
                split at hcheck
                · rename_i hkn
                  have hkeq : k = n := (nat_beq_true_iff _ _).mp hkn
                  injection hcheck with hw; subst hw; subst hkeq
                  simp only [evalInstrs, evalInstr, hn, ↓reduceIte, valToI32]
                  exact ⟨locs, rfl, localsPreserve_refl _ _ _ _⟩
                · cases hcheck
            | b flag =>
                cases flag
                · simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
                  split at hcheck
                  · rename_i hbn
                    have hbeq : (0 : Nat) = n := (nat_beq_true_iff _ _).mp hbn
                    injection hcheck with hw; subst hw; subst hbeq
                    simp only [evalInstrs, evalInstr, hn, ↓reduceIte, valToI32]
                    exact ⟨locs, rfl, localsPreserve_refl _ _ _ _⟩
                  · cases hcheck
                · simp only [↓reduceIte] at hcheck
                  split at hcheck
                  · rename_i hbn
                    have hbeq : (1 : Nat) = n := (nat_beq_true_iff _ _).mp hbn
                    injection hcheck with hw; subst hw; subst hbeq
                    simp only [evalInstrs, evalInstr, hn, ↓reduceIte, valToI32]
                    exact ⟨locs, rfl, localsPreserve_refl _ _ _ _⟩
                  · cases hcheck
      · cases hcheck
  | cConstTrap =>
      simp only [checkCert] at hcheck
      split at hcheck
      · rename_i hc
        rw [evalExpr_closed e hc env]
        cases hev : evalExpr [] e with
        | trap =>
            rw [hev] at hcheck; injection hcheck with hw; subst hw
            rfl
        | val _ => rw [hev] at hcheck; cases hcheck
        | stuck => rw [hev] at hcheck; cases hcheck
      · cases hcheck
  | cAddZeroRight cS ih =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedAdd =>
              cases r with
              | constU32 z =>
                  simp only [checkCert] at hcheck
                  split at hcheck
                  · rename_i hz
                    have hzeq : z = 0 := (nat_beq_true_iff _ _).mp hz
                    subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType] at ht
                    cases htl : typeOf tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht
                        split at ht
                        · rename_i hleq
                          have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq
                          subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound l tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl
                            cases vl with
                            | b _ => cases hvl
                            | u32 a =>
                                have hblt : Nat.blt a u32Limit = true := (nat_blt_true_iff _ _).mpr (by simpa [valHasType] using hvl)
                                simp only [evalExpr, hevl, evalBinOp, Nat.add_zero, hblt, ↓reduceIte]
                                exact hsl
                          · rw [htrapL] at hsl; simp only [evalExpr, htrapL]; exact hsl
                        · cases ht
                  · cases hcheck
              | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cAddZeroLeft cS ih =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedAdd =>
              cases l with
              | constU32 z =>
                  simp only [checkCert] at hcheck
                  split at hcheck
                  · rename_i hz
                    have hzeq : z = 0 := (nat_beq_true_iff _ _).mp hz
                    subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType, show Nat.blt 0 u32Limit = true from (nat_blt_true_iff _ _).mpr (by unfold u32Limit; omega), show srcTypeEq .u32 .u32 = true from rfl, ↓reduceIte] at ht
                    cases htr : typeOf tenv r with
                    | none => rw [htr] at ht; cases ht
                    | some tr =>
                        rw [htr] at ht; dsimp only at ht
                        split at ht
                        · rename_i hreq
                          have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq
                          subst htrEq
                          have hsr := ih r tenv env scratchBase .u32 w stk locs hcheck htr hm hlocs hlen hel hls
                          rcases typeOf_sound r tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                          · rw [hevr] at hsr
                            cases vr with
                            | b _ => cases hvr
                            | u32 b =>
                                have hblt : Nat.blt b u32Limit = true := (nat_blt_true_iff _ _).mpr (by simpa [valHasType] using hvr)
                                simp only [evalExpr, hevr, evalBinOp, Nat.zero_add, hblt, ↓reduceIte]
                                exact hsr
                          · rw [htrapR] at hsr; simp only [evalExpr, htrapR]; exact hsr
                        · cases ht
                  · cases hcheck
              | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cSubZero cS ih =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedSub =>
              cases r with
              | constU32 z =>
                  simp only [checkCert] at hcheck
                  split at hcheck
                  · rename_i hz
                    have hzeq : z = 0 := (nat_beq_true_iff _ _).mp hz
                    subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType] at ht
                    cases htl : typeOf tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht
                        split at ht
                        · rename_i hleq
                          have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq
                          subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound l tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl
                            cases vl with
                            | b _ => cases hvl
                            | u32 a =>
                                have hble : Nat.ble 0 a = true := (nat_ble_true_iff _ _).mpr (Nat.zero_le _)
                                simp only [evalExpr, hevl, evalBinOp, hble, ↓reduceIte, portable_sub, Nat.sub_zero]
                                exact hsl
                          · rw [htrapL] at hsl; simp only [evalExpr, htrapL]; exact hsl
                        · cases ht
                  · cases hcheck
              | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cMulOneRight cS ih =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedMul =>
              cases r with
              | constU32 o =>
                  simp only [checkCert] at hcheck
                  split at hcheck
                  · rename_i ho
                    have hoeq : o = 1 := (nat_beq_true_iff _ _).mp ho
                    subst hoeq
                    simp only [typeOf, binOpLhsType, binOpRetType] at ht
                    cases htl : typeOf tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht
                        split at ht
                        · rename_i hleq
                          have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq
                          subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound l tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl
                            cases vl with
                            | b _ => cases hvl
                            | u32 a =>
                                have hblt : Nat.blt a u32Limit = true := (nat_blt_true_iff _ _).mpr (by simpa [valHasType] using hvl)
                                simp only [evalExpr, hevl, evalBinOp, portable_mul, Nat.mul_one, hblt, ↓reduceIte]
                                exact hsl
                          · rw [htrapL] at hsl; simp only [evalExpr, htrapL]; exact hsl
                        · cases ht
                  · cases hcheck
              | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cMulOneLeft cS ih =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedMul =>
              cases l with
              | constU32 o =>
                  simp only [checkCert] at hcheck
                  split at hcheck
                  · rename_i ho
                    have hoeq : o = 1 := (nat_beq_true_iff _ _).mp ho
                    subst hoeq
                    simp only [typeOf, binOpLhsType, binOpRetType, show Nat.blt 1 u32Limit = true from (nat_blt_true_iff _ _).mpr (by unfold u32Limit; omega), show srcTypeEq .u32 .u32 = true from rfl, ↓reduceIte] at ht
                    cases htr : typeOf tenv r with
                    | none => rw [htr] at ht; cases ht
                    | some tr =>
                        rw [htr] at ht; dsimp only at ht
                        split at ht
                        · rename_i hreq
                          have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq
                          subst htrEq
                          have hsr := ih r tenv env scratchBase .u32 w stk locs hcheck htr hm hlocs hlen hel hls
                          rcases typeOf_sound r tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                          · rw [hevr] at hsr
                            cases vr with
                            | b _ => cases hvr
                            | u32 b =>
                                have hblt : Nat.blt b u32Limit = true := (nat_blt_true_iff _ _).mpr (by simpa [valHasType] using hvr)
                                simp only [evalExpr, hevr, evalBinOp, portable_mul, Nat.one_mul, hblt, ↓reduceIte]
                                exact hsr
                          · rw [htrapR] at hsr; simp only [evalExpr, htrapR]; exact hsr
                        · cases ht
                  · cases hcheck
              | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cIfConstTrue cS ih =>
      cases e with
      | ifE cond thn els =>
          cases cond with
          | constBool b =>
              cases b with
              | false => simp [checkCert] at hcheck
              | true =>
                  simp only [checkCert, ↓reduceIte] at hcheck
                  simp only [typeOf] at ht
                  cases htt : typeOf tenv thn with
                  | none => rw [htt] at ht; cases ht
                  | some tt =>
                      rw [htt] at ht
                      cases hte : typeOf tenv els with
                      | none => rw [hte] at ht; cases ht
                      | some te =>
                          rw [hte] at ht; dsimp only at ht
                          split at ht
                          · injection ht with htEq; subst htEq
                            simp only [evalExpr, ↓reduceIte]
                            exact ih thn tenv env scratchBase tt w stk locs hcheck htt hm hlocs hlen hel hls
                          · cases ht
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cIfConstFalse cS ih =>
      cases e with
      | ifE cond thn els =>
          cases cond with
          | constBool b =>
              cases b with
              | true => simp [checkCert] at hcheck
              | false =>
                  simp only [checkCert, Bool.false_eq_true, ↓reduceIte] at hcheck
                  simp only [typeOf] at ht
                  cases htt : typeOf tenv thn with
                  | none => rw [htt] at ht; cases ht
                  | some tt =>
                      rw [htt] at ht
                      cases hte : typeOf tenv els with
                      | none => rw [hte] at ht; cases ht
                      | some te =>
                          rw [hte] at ht; dsimp only at ht
                          split at ht
                          · rename_i heq
                            have hteq : tt = te := (srcTypeEq_iff _ _).mp heq
                            injection ht with htEq; subst htEq; subst hteq
                            simp only [evalExpr, Bool.false_eq_true, ↓reduceIte]
                            exact ih els tenv env scratchBase tt w stk locs hcheck hte hm hlocs hlen hel hls
                          · cases ht
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cDoubleNot cS ih =>
      cases e with
      | notE inner =>
          cases inner with
          | notE sub =>
              simp only [checkCert] at hcheck
              simp only [typeOf] at ht
              cases hts : typeOf tenv sub with
              | none => rw [hts] at ht; cases ht
              | some ts =>
                  rw [hts] at ht
                  cases ts with
                  | u32 => cases ht
                  | bool =>
                      have hss := ih sub tenv env scratchBase .bool w stk locs hcheck hts hm hlocs hlen hel hls
                      rcases typeOf_sound sub tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrapS
                      · rw [hevs] at hss
                        cases vs with
                        | u32 _ => cases hvs
                        | b flag => cases flag <;> simp only [evalExpr, hevs] <;> exact hss
                      · rw [htrapS] at hss; simp only [evalExpr, htrapS]; exact hss
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cIfTrueVar cS ih =>
      cases e with
      | ifE cond thn els =>
          cases thn with
          | constBool b1 =>
              cases b1 with
              | false => simp [checkCert] at hcheck
              | true =>
                  cases els with
                  | var idx =>
                      simp only [checkCert, ↓reduceIte, nat_blt_true_iff] at hcheck
                      split at hcheck
                      · rename_i hidx
                        cases hc : checkCert env.length letLimit scratchBase totalLocals cond cS with
                        | none => rw [hc] at hcheck; cases hcheck
                        | some wC =>
                            rw [hc] at hcheck; injection hcheck with hw; subst hw
                            simp only [listAppend_eq]
                            simp only [typeOf] at ht
                            cases htc : typeOf tenv cond with
                            | none => rw [htc] at ht; cases ht
                            | some tc =>
                                rw [htc] at ht
                                cases tc with
                                | u32 => cases ht
                                | bool =>
                                    dsimp only at ht
                                    cases htv : listGet SrcType tenv idx with
                                    | none => rw [htv] at ht; cases ht
                                    | some tv =>
                                        rw [htv] at ht; dsimp only at ht
                                        cases tv with
                                        | u32 => cases ht
                                        | bool =>
                                            have hsc := ih cond tenv env scratchBase .bool wC stk locs hc htc hm hlocs hlen hel hls
                                            have htv' : tenv[idx]? = some .bool := by rwa [← listGet_eq]
                                            rcases hm.2 idx .bool htv' with ⟨vv, hvv, hvty⟩
                                            cases vv with
                                            | u32 _ => cases hvty
                                            | b bv =>
                                                have hgetV : listGet Val env idx = some (Val.b bv) := by rw [listGet_eq]; exact hvv
                                                rcases typeOf_sound cond tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                                                · rw [hevc] at hsc
                                                  rcases hsc with ⟨locs1, hevWC, hpresC⟩
                                                  cases vc with
                                                  | u32 _ => cases hvc
                                                  | b flag =>
                                                      have hlocV : locs1[idx]? = some (valToI32 (Val.b bv)) :=
                                                        locsMatchEnv_of_preserve hlocs hpresC idx (Val.b bv) hvv
                                                      have hstep : evalInstrs (wC ++ [.localGet idx, .i32Or]) stk locs =
                                                          WasmStep.ok (valToI32 (Val.b (flag || bv)) :: stk) locs1 := by
                                                        rw [evalInstrs_append, hevWC]; dsimp only
                                                        rw [evalInstrs_cons]; dsimp only [evalInstr]; rw [hlocV]; dsimp only
                                                        rw [evalInstrs_cons]; dsimp only [evalInstr]
                                                        rw [evalInstrs_nil]
                                                        cases flag <;> cases bv <;> rfl
                                                      cases flag with
                                                      | true =>
                                                          simp only [evalExpr, hevc]
                                                          exact ⟨locs1, by simpa using hstep, hpresC⟩
                                                      | false =>
                                                          simp only [evalExpr, hevc, hgetV]
                                                          exact ⟨locs1, by simpa using hstep, hpresC⟩
                                                · rw [htrapC] at hsc
                                                  simp only [evalExpr, htrapC, evalInstrs_append, hsc]
                      · cases hcheck
                  | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck

/-- Main Soundness Theorem over the LexLean-generated checker (Step 1):
    If the LexLean-generated `OneCheckerWasm.WasmChecker.checkModule` accepts (src, m, cert),
    then for every well-typed input args, evaluating the WebAssembly module m yields the exact
    same result as the LexLean-generated `OneCheckerWasm.WasmChecker.evalFunc`, traps included. -/
theorem checkModule_sound
    (src : SrcFunc) (m : WasmModule) (cert : Cert) (args : List Val)
    (hcheck : checkModule src m cert = true)
    (hargs : envMatches src.paramTypes args) :
    evalModule m (args.map valToI32) = outcomeToWasm (evalFunc src args) := by
  unfold checkModule at hcheck
  dsimp only at hcheck
  simp only [listLen_eq, ite_false_eq_true, nat_beq_true_iff] at hcheck
  rcases hcheck with ⟨⟨hnp, hreq⟩, hcheck⟩
  have hle : src.paramTypes.length + maxLetDepth src.body ≤ m.numParams + m.numExtraLocals := by
    rw [hreq]; exact letLimit_le_requiredTotalLocals _ _
  cases ht : typeOf src.paramTypes src.body with
  | none => rw [ht] at hcheck; cases hcheck
  | some rt =>
      rw [ht] at hcheck; dsimp only at hcheck
      simp only [ite_false_eq_true] at hcheck
      rcases hcheck with ⟨_, hcheck⟩
      cases hc : checkCert src.paramTypes.length (src.paramTypes.length + maxLetDepth src.body)
          (src.paramTypes.length + maxLetDepth src.body) (m.numParams + m.numExtraLocals) src.body cert with
      | none => rw [hc] at hcheck; cases hcheck
      | some wS =>
          rw [hc] at hcheck; dsimp only at hcheck
          have hbodyEq : m.body = wS := instrsEqFuel_eq 100000 m.body wS hcheck
          have hlenArgs : args.length = src.paramTypes.length := hargs.1.symm
          have hlenMap : (args.map valToI32).length = m.numParams := by simp [hlenArgs, hnp]
          let initLocs := args.map valToI32 ++ List.replicate m.numExtraLocals 0
          have hlocs : locsMatchEnv args initLocs := by
            intro i v hv
            have hi : i < args.length := by
              cases Nat.lt_or_ge i args.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
            have hlt : i < (args.map valToI32).length := by simp [hi]
            dsimp [initLocs]
            rw [List.getElem?_append_left hlt, List.getElem?_map, hv]; rfl
          have hinitLen : initLocs.length = m.numParams + m.numExtraLocals := by
            simp [initLocs, hlenArgs, hnp]
          have hc' : checkCert args.length (src.paramTypes.length + maxLetDepth src.body)
              (src.paramTypes.length + maxLetDepth src.body) (m.numParams + m.numExtraLocals)
              src.body cert = some wS := by
            simpa [hlenArgs] using hc
          have hsound := checkCert_sound src.body cert src.paramTypes args
            (src.paramTypes.length + maxLetDepth src.body)
            (src.paramTypes.length + maxLetDepth src.body)
            (m.numParams + m.numExtraLocals)
            rt wS [] initLocs hc' ht hargs hlocs hinitLen
            (by omega) (Nat.le_refl _) hle
          unfold evalModule evalFunc
          simp only [hlenMap, beq_self_eq_true, ↓reduceIte, hbodyEq]
          cases hev : evalExpr args src.body with
          | val v =>
              rw [hev] at hsound
              rcases hsound with ⟨locs', hevW, _⟩
              rw [hevW]; rfl
          | trap =>
              rw [hev] at hsound
              rw [hsound]; rfl
          | stuck =>
              rw [hev] at hsound
              exact False.elim hsound

#print axioms OneCheckerWasm.GenV1.checkModule_sound
#print axioms OneCheckerWasm.GenV1.decodeModule_encodeModule

end OneCheckerWasm.GenV1
