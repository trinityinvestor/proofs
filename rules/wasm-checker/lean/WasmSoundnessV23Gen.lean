module
import OneCheckerWasm.WasmCheckerV23

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.GenV23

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

def validMem (mem : List Nat) : Prop :=
  mem.length < u32Limit ∧ ∀ (i : Nat) (b : Nat), mem[i]? = some b → b < 256

def evalLoop (fuel acc : Nat) (condFn stepFn : Nat → Outcome) : Outcome :=
  match fuel with
  | 0 => .val (.u32 acc)
  | f + 1 =>
      match condFn acc with
      | .val (.b true) =>
          match stepFn acc with
          | .val (.u32 nextAcc) => evalLoop f nextAcc condFn stepFn
          | .val (.b _) => .stuck
          | .trap => .trap
          | .stuck => .stuck
      | .val (.b false) => .val (.u32 acc)
      | .val (.u32 _) => .stuck
      | .trap => .trap
      | .stuck => .stuck

def evalExprFull (mem : List Nat) (env : List Val) : SrcExpr → Outcome
  | .constU32 n => .val (.u32 n)
  | .constBool b => .val (.b b)
  | .var idx => match env[idx]? with | some v => .val v | none => .stuck
  | .letE rhs body =>
      match evalExprFull mem env rhs with
      | .val v => evalExprFull mem (env ++ [v]) body
      | .trap => .trap
      | .stuck => .stuck
  | .ifE cond thn els =>
      match evalExprFull mem env cond with
      | .val (.b true) => evalExprFull mem env thn
      | .val (.b false) => evalExprFull mem env els
      | .val (.u32 _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .notE sub =>
      match evalExprFull mem env sub with
      | .val (.b flag) => .val (.b (!flag))
      | .val (.u32 _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .binE op l r =>
      match evalExprFull mem env l with
      | .val v1 =>
          match evalExprFull mem env r with
          | .val v2 => evalBinOp op v1 v2
          | .trap => .trap
          | .stuck => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .memLen =>
      if mem.length < u32Limit then .val (.u32 mem.length) else .trap
  | .loadByte idxE =>
      match evalExprFull mem env idxE with
      | .val (.u32 idx) =>
          match mem[idx]? with
          | some b => if b < 256 then .val (.u32 b) else .stuck
          | none => .trap
      | .val (.b _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .forLoop initE fuelE condE stepE =>
      match evalExprFull mem env initE with
      | .val (.u32 acc0) =>
          match evalExprFull mem env fuelE with
          | .val (.u32 fuel0) =>
              evalLoop fuel0 acc0
                (fun a => evalExprFull mem (env ++ [.u32 a]) condE)
                (fun a => evalExprFull mem (env ++ [.u32 a]) stepE)
          | .val (.b _) => .stuck
          | .trap => .trap
          | .stuck => .stuck
      | .val (.b _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .call _ _ => .stuck

def evalFuncFull (f : SrcFunc) (mem : List Nat) (args : List Val) : Outcome :=
  evalExprFull mem args f.body

theorem evalExprFull_closed (e : SrcExpr) (hc : isClosed e = true) (mem : List Nat) (env : List Val) :
    evalExprFull mem env e = evalExpr [] [] e := by
  induction e with
  | constU32 n => rfl
  | constBool b => rfl
  | var _ => simp [isClosed] at hc
  | letE _ _ _ _ => simp [isClosed] at hc
  | ifE c t f ihc iht ihf =>
      simp only [isClosed] at hc
      split at hc
      · split at hc
        · simp only [evalExprFull, evalExpr, ihc ‹_›]
          cases evalExpr [] [] c with
          | val v =>
              cases v with
              | b flag => cases flag <;> simp [iht ‹_›, ihf hc]
              | u32 _ => rfl
          | trap => rfl
          | stuck => rfl
        · cases hc
      · cases hc
  | notE s ih =>
      simp only [isClosed] at hc
      simp only [evalExprFull, evalExpr, ih hc]
      cases evalExpr [] [] s with
      | val v => cases v with | b flag => cases flag <;> rfl | u32 _ => rfl
      | trap => rfl
      | stuck => rfl
  | binE op l r ihl ihr =>
      simp only [isClosed] at hc
      split at hc
      · simp only [evalExprFull, evalExpr, ihl ‹_›, ihr hc]; cases evalExpr [] [] l <;> rfl
      · cases hc
  | memLen => simp [isClosed] at hc
  | loadByte _ _ => simp [isClosed] at hc
  | forLoop _ _ _ _ _ _ _ _ => simp [isClosed] at hc
  | call _ _ _ => simp [isClosed] at hc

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

theorem evalLoop_sound (fuel acc : Nat) (condFn stepFn : Nat → Outcome)
    (hacc : acc < u32Limit)
    (hc : ∀ a, a < u32Limit → (∃ b, condFn a = .val (.b b)) ∨ condFn a = .trap)
    (hs : ∀ a, a < u32Limit → (∃ a', stepFn a = .val (.u32 a') ∧ a' < u32Limit) ∨ stepFn a = .trap) :
    (∃ res, evalLoop fuel acc condFn stepFn = .val (.u32 res) ∧ res < u32Limit) ∨
    evalLoop fuel acc condFn stepFn = .trap := by
  induction fuel generalizing acc with
  | zero => left; exact ⟨acc, rfl, hacc⟩
  | succ f ih =>
      simp only [evalLoop]
      rcases hc acc hacc with ⟨flag, hcf⟩ | hctrap
      · rw [hcf]
        cases flag with
        | false => left; exact ⟨acc, rfl, hacc⟩
        | true =>
            rcases hs acc hacc with ⟨nextAcc, hsf, hnextLt⟩ | hstrap
            · rw [hsf]; exact ih nextAcc hnextLt
            · rw [hstrap]; right; rfl
      · rw [hctrap]; right; rfl

theorem typeOf_sound (e : SrcExpr) (mem : List Nat) (hmem : validMem mem)
    (tenv : List SrcType) (env : List Val) (t : SrcType)
    (ht : typeOf [] 0 tenv e = some t) (hm : envMatches tenv env) :
    (∃ v, evalExprFull mem env e = .val v ∧ valHasType v t) ∨ evalExprFull mem env e = .trap := by
  induction e generalizing tenv env t with
  | constU32 n =>
      simp only [typeOf] at ht
      split at ht
      · rename_i hn; injection ht with ht; subst ht
        left; exact ⟨.u32 n, rfl, (nat_blt_true_iff n u32Limit).mp hn⟩
      · cases ht
  | constBool b =>
      simp only [typeOf] at ht; injection ht with ht; subst ht
      left; exact ⟨.b b, rfl, trivial⟩
  | var idx =>
      simp only [typeOf, listGet_eq] at ht
      rcases hm.2 idx t ht with ⟨v, hv, hvt⟩
      left; exact ⟨v, by simp [evalExprFull, hv], hvt⟩
  | letE rhs body ihr ihb =>
      simp only [typeOf] at ht
      cases htr : typeOf [] 0 tenv rhs with
      | none => rw [htr] at ht; cases ht
      | some tr =>
          rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
          rcases ihr tenv env tr htr hm with ⟨vr, hevr, hvr⟩ | htrap
          · rcases ihb (tenv ++ [tr]) (env ++ [vr]) t ht (envMatches_append hm hvr) with ⟨vb, hevb, hvb⟩ | htrapB
            · left; exact ⟨vb, by simp [evalExprFull, hevr, hevb], hvb⟩
            · right; simp [evalExprFull, hevr, htrapB]
          · right; simp [evalExprFull, htrap]
  | ifE cond thn els ihc iht ihe =>
      simp only [typeOf] at ht
      cases htc : typeOf [] 0 tenv cond with
      | none => rw [htc] at ht; cases ht
      | some tc =>
          rw [htc] at ht
          cases tc with
          | u32 => cases ht
          | bool =>
              cases htt : typeOf [] 0 tenv thn with
              | none => rw [htt] at ht; cases ht
              | some tt =>
                  rw [htt] at ht
                  cases hte : typeOf [] 0 tenv els with
                  | none => rw [hte] at ht; cases ht
                  | some te =>
                      rw [hte] at ht; dsimp only at ht
                      split at ht
                      · rename_i heq
                        have htte : tt = te := (srcTypeEq_iff tt te).mp heq
                        subst htte; injection ht with ht; subst ht
                        rcases ihc tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                        · cases vc with
                          | u32 _ => cases hvc
                          | b flag =>
                              cases flag with
                              | true =>
                                  rcases iht tenv env tt htt hm with ⟨vt, hevt, hvt⟩ | htrapT
                                  · left; exact ⟨vt, by simp [evalExprFull, hevc, hevt], hvt⟩
                                  · right; simp [evalExprFull, hevc, htrapT]
                              | false =>
                                  rcases ihe tenv env tt hte hm with ⟨ve, heve, hve⟩ | htrapE
                                  · left; exact ⟨ve, by simp [evalExprFull, hevc, heve], hve⟩
                                  · right; simp [evalExprFull, hevc, htrapE]
                        · right; simp [evalExprFull, htrapC]
                      · cases ht
  | notE sub ih =>
      simp only [typeOf] at ht
      cases hts : typeOf [] 0 tenv sub with
      | none => rw [hts] at ht; cases ht
      | some ts =>
          rw [hts] at ht
          cases ts with
          | u32 => cases ht
          | bool =>
              injection ht with ht; subst ht
              rcases ih tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrap
              · cases vs with
                | u32 _ => cases hvs
                | b flag => left; exact ⟨.b (!flag), by simp [evalExprFull, hevs], trivial⟩
              · right; simp [evalExprFull, htrap]
  | binE op l r ihl ihr =>
      simp only [typeOf] at ht
      cases htl : typeOf [] 0 tenv l with
      | none => rw [htl] at ht; cases ht
      | some tl =>
          rw [htl] at ht; dsimp only at ht
          split at ht
          · rename_i hleq
            have htlEq : tl = binOpLhsType op := (srcTypeEq_iff _ _).mp hleq
            subst htlEq
            cases htr : typeOf [] 0 tenv r with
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
                      · left; exact ⟨vr', by simp [evalExprFull, hevl, hevr, hev'], hvr'⟩
                      · right; simp [evalExprFull, hevl, hevr, htrapB]
                    · right; simp [evalExprFull, hevl, htrapR]
                  · right; simp [evalExprFull, htrapL]
                · cases ht
          · cases ht
  | memLen =>
      simp only [typeOf] at ht; injection ht with ht; subst ht
      left; exact ⟨.u32 mem.length, by simp [evalExprFull, hmem.1], hmem.1⟩
  | loadByte idxE ih =>
      simp only [typeOf] at ht
      cases hti : typeOf [] 0 tenv idxE with
      | none => rw [hti] at ht; cases ht
      | some ti =>
          rw [hti] at ht
          cases ti with
          | bool => cases ht
          | u32 =>
              injection ht with ht; subst ht
              rcases ih tenv env .u32 hti hm with ⟨vi, hevi, hvi⟩ | htrapI
              · cases vi with
                | b _ => cases hvi
                | u32 idx =>
                    cases hget : mem[idx]? with
                    | none => right; simp [evalExprFull, hevi, hget]
                    | some b =>
                        have hb : b < 256 := hmem.2 idx b hget
                        left
                        refine ⟨.u32 b, by simp [evalExprFull, hevi, hget, hb], ?_⟩
                        unfold valHasType u32Limit; omega
              · right; simp [evalExprFull, htrapI]
  | call k a ih =>
      simp only [typeOf, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at ht
      cases ht
  | forLoop initE fuelE condE stepE ihi ihf ihc ihs =>
      simp only [typeOf] at ht
      cases hti : typeOf [] 0 tenv initE with
      | none => rw [hti] at ht; cases ht
      | some ti =>
          rw [hti] at ht; cases ti with
          | bool => cases ht
          | u32 =>
              cases htf : typeOf [] 0 tenv fuelE with
              | none => rw [htf] at ht; cases ht
              | some tf =>
                  rw [htf] at ht; cases tf with
                  | bool => cases ht
                  | u32 =>
                      dsimp only at ht; rw [listSnoc_eq] at ht
                      cases htc : typeOf [] 0 (tenv ++ [.u32]) condE with
                      | none => rw [htc] at ht; cases ht
                      | some tc =>
                          rw [htc] at ht; cases tc with
                          | u32 => cases ht
                          | bool =>
                              cases hts : typeOf [] 0 (tenv ++ [.u32]) stepE with
                              | none => rw [hts] at ht; cases ht
                              | some ts =>
                                  rw [hts] at ht; cases ts with
                                  | bool => cases ht
                                  | u32 =>
                                      injection ht with ht; subst ht
                                      rcases ihi tenv env .u32 hti hm with ⟨vi, hevi, hvi⟩ | htrapI
                                      · cases vi with
                                        | b _ => cases hvi
                                        | u32 acc0 =>
                                            rcases ihf tenv env .u32 htf hm with ⟨vf, hevf, hvf⟩ | htrapF
                                            · cases vf with
                                              | b _ => cases hvf
                                              | u32 fuel0 =>
                                                  have hcFn : ∀ a, a < u32Limit → (∃ b, evalExprFull mem (env ++ [.u32 a]) condE = .val (.b b)) ∨ evalExprFull mem (env ++ [.u32 a]) condE = .trap := by
                                                    intro a ha
                                                    rcases ihc (tenv ++ [.u32]) (env ++ [.u32 a]) .bool htc (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vc, hevc, hvc⟩ | htr
                                                    · cases vc with | u32 _ => cases hvc | b flag => left; exact ⟨flag, hevc⟩
                                                    · right; exact htr
                                                  have hsFn : ∀ a, a < u32Limit → (∃ a', evalExprFull mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨ evalExprFull mem (env ++ [.u32 a]) stepE = .trap := by
                                                    intro a ha
                                                    rcases ihs (tenv ++ [.u32]) (env ++ [.u32 a]) .u32 hts (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vs, hevs, hvs⟩ | htr
                                                    · cases vs with | b _ => cases hvs | u32 a' => left; exact ⟨a', hevs, hvs⟩
                                                    · right; exact htr
                                                  rcases evalLoop_sound fuel0 acc0 _ _ hvi hcFn hsFn with ⟨res, hevL, hres⟩ | htrapL
                                                  · left; exact ⟨.u32 res, by simp [evalExprFull, hevi, hevf, hevL], hres⟩
                                                  · right; simp [evalExprFull, hevi, hevf, htrapL]
                                            · right; simp [evalExprFull, hevi, htrapF]
                                      · right; simp [evalExprFull, htrapI]

/-! ## Stage 2: WebAssembly Semantics (with gas for loopVoid) & Binary Encoder + Round-Trip -/

inductive WasmStep where
  | ok (stk : List Nat) (locs : List Nat)
  | br (depth : Nat) (stk : List Nat) (locs : List Nat)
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
def evalInstr (mem : List Nat) (gas : Nat) : Instr → List Nat → List Nat → WasmStep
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
      if c != 0 then evalInstrs mem gas thn stk locs else evalInstrs mem gas els stk locs
  | .ifVoid thn, c :: stk, locs =>
      if c != 0 then evalInstrs mem gas thn stk locs else .ok stk locs
  | .i32Load8U, addr :: stk, locs =>
      match mem[addr]? with
      | some b => .ok (b :: stk) locs
      | none => .trap
  | .blockVoid b, stk, locs =>
      match evalInstrs mem gas b stk locs with
      | .ok s l => .ok s l
      | .br 0 s l => .ok s l
      | .br (d + 1) s l => .br d s l
      | .trap => .trap
      | .stuck => .stuck
  | .loopVoid b, stk, locs =>
      match gas with
      | 0 => .stuck
      | g + 1 =>
          match evalInstrs mem g b stk locs with
          | .ok s l => .ok s l
          | .br 0 s l => evalInstr mem g (.loopVoid b) s l
          | .br (d + 1) s l => .br d s l
          | .trap => .trap
          | .stuck => .stuck
  | .br d, stk, locs => .br d stk locs
  | .brIf d, c :: stk, locs =>
      if c != 0 then .br d stk locs else .ok stk locs
  | _, _, _ => .stuck
termination_by i _ _ => (gas, sizeOf i)

def evalInstrs (mem : List Nat) (gas : Nat) : List Instr → List Nat → List Nat → WasmStep
  | [], stk, locs => .ok stk locs
  | i :: rest, stk, locs =>
      match evalInstr mem gas i stk locs with
      | .ok stk' locs' => evalInstrs mem gas rest stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck
termination_by is _ _ => (gas, sizeOf is)
end

theorem evalInstrs_nil (mem : List Nat) (gas : Nat) (stk locs : List Nat) :
    evalInstrs mem gas [] stk locs = .ok stk locs := by simp [evalInstrs]

theorem evalInstrs_cons (mem : List Nat) (gas : Nat) (i : Instr) (rest : List Instr) (stk locs : List Nat) :
    evalInstrs mem gas (i :: rest) stk locs =
      match evalInstr mem gas i stk locs with
      | .ok stk' locs' => evalInstrs mem gas rest stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck := by
  simp [evalInstrs]

theorem evalInstrs_append (mem : List Nat) (gas : Nat) (is1 is2 : List Instr) (stk locs : List Nat) :
    evalInstrs mem gas (is1 ++ is2) stk locs =
      match evalInstrs mem gas is1 stk locs with
      | .ok stk' locs' => evalInstrs mem gas is2 stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck := by
  induction is1 generalizing stk locs with
  | nil => simp [evalInstrs_nil]
  | cons i rest ih =>
      simp only [List.cons_append, evalInstrs_cons]
      cases evalInstr mem gas i stk locs with
      | ok stk' locs' => exact ih stk' locs'
      | br d stk' locs' => rfl
      | trap => rfl
      | stuck => rfl

def evalModule (gas : Nat) (m : WasmModule) (mem : List Nat) (args : List Nat) : WasmOutcome :=
  if args.length == m.numParams then
    let locs := mem.length :: args ++ List.replicate m.numExtraLocals 0
    match evalInstrs mem gas m.body [] locs with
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
  | .blockVoid b => validInstrs b
  | .loopVoid b  => validInstrs b
  | .br d        => d < u32Limit
  | .brIf d      => d < u32Limit
  | .call k      => k < u32Limit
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
  | .i32Load8U   => [45, 0, 0]
  | .blockVoid b => 2 :: 64 :: encodeInstrs b ++ [11]
  | .loopVoid b  => 3 :: 64 :: encodeInstrs b ++ [11]
  | .br d        => 12 :: encodeULEB128 d
  | .brIf d      => 13 :: encodeULEB128 d
  | .call k      => 16 :: encodeULEB128 k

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
          | i32Load8U =>
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.nil_append,
                         decodeInstrsAux, List.length_cons, List.length_append] at hf ⊢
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
          | blockVoid b =>
              simp only [validInstr] at hv1
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.nil_append, List.append_assoc,
                         decodeInstrsAux, List.length_cons, List.length_append] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [ih b hv1 11 (Or.inl rfl) (encodeInstrs more ++ term :: rest) (by omega)]
              simp only [nat_beq_true_iff, ↓reduceIte]
              rw [ih more hvm term hterm rest (by omega)]
          | loopVoid b =>
              simp only [validInstr] at hv1
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.nil_append, List.append_assoc,
                         decodeInstrsAux, List.length_cons, List.length_append] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [ih b hv1 11 (Or.inl rfl) (encodeInstrs more ++ term :: rest) (by omega)]
              simp only [nat_beq_true_iff, ↓reduceIte]
              rw [ih more hvm term hterm rest (by omega)]
          | br d =>
              have hd : d < 128 ^ 10 := by unfold validInstr u32Limit at hv1; omega
              have hpos : 0 < (encodeULEB128 d).length := by unfold encodeULEB128 encodeULEB128Aux; split <;> simp
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc,
                         decodeInstrsAux, List.length_cons, List.length_append] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [decodeULEB128_encode d hd]
              dsimp only
              rw [ih more hvm term hterm rest (by omega)]
          | brIf d =>
              have hd : d < 128 ^ 10 := by unfold validInstr u32Limit at hv1; omega
              have hpos : 0 < (encodeULEB128 d).length := by unfold encodeULEB128 encodeULEB128Aux; split <;> simp
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc,
                         decodeInstrsAux, List.length_cons, List.length_append] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [decodeULEB128_encode d hd]
              dsimp only
              rw [ih more hvm term hterm rest (by omega)]
          | call d =>
              have hd : d < 128 ^ 10 := by unfold validInstr u32Limit at hv1; omega
              have hpos : 0 < (encodeULEB128 d).length := by unfold encodeULEB128 encodeULEB128Aux; split <;> simp
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc,
                         decodeInstrsAux, List.length_cons, List.length_append] at hf ⊢
              simp only [nat_beq_true_iff, Nat.reduceEqDiff, ↓reduceIte]
              rw [decodeULEB128_encode d hd]
              dsimp only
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
  let wp := 1 + m.numParams
  let typePay := [1, 96] ++ encodeULEB128 wp ++ List.replicate wp 127 ++ [1, 127]
  let funcPay := [1, 0]
  let memPay  := [1, 0] ++ encodeULEB128 m.memPages
  let expPay  := [2, 1, 102, 0, 0, 3, 109, 101, 109, 2, 0]
  let localsEnc :=
    if m.numExtraLocals == 0 then [0]
    else [1] ++ encodeULEB128 m.numExtraLocals ++ [127]
  let funcBody := localsEnc ++ encodeInstrs m.body ++ [11]
  let codePay := [1] ++ encodeULEB128 funcBody.length ++ funcBody
  wasmHeader ++ encodeSection 1 typePay ++ encodeSection 3 funcPay ++
    encodeSection 5 memPay ++ encodeSection 7 expPay ++ encodeSection 10 codePay

private theorem encodeULEB128_length_le (n : Nat) (_ : n < 128 ^ 10) :
    (encodeULEB128 n).length ≤ 10 := by
  have hUlebLen : ∀ k x, (encodeULEB128Aux k x).length ≤ k := by
    intro k; induction k with
    | zero => intro x; simp [encodeULEB128Aux]
    | succ k ih => intro x; unfold encodeULEB128Aux; split <;> simp; exact ih _
  exact hUlebLen 10 n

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

theorem decodeModule_encodeModule (m : WasmModule) (hv : validInstrs m.body)
    (hnp : 1 + m.numParams < u32Limit) (hnlB : m.numExtraLocals < u32Limit)
    (hmpPos : 0 < m.memPages) (hmpB : m.memPages < u32Limit)
    (hbodyB : (encodeInstrs m.body).length < u32Limit) (hhs : m.helpers = []) :
    decodeModule (encodeModule m) = some m := by
  cases m with | mk np nl mp body hs =>
  subst hhs
  dsimp only at hv hnp hnlB hmpPos hmpB hbodyB
  have h10 : ∀ n, n < u32Limit → n < 128 ^ 10 := by intro n hn; unfold u32Limit at hn; omega
  have hhdr : (wasmHeader ++ (encodeSection 1 ([1, 96] ++ encodeULEB128 (1 + np) ++ List.replicate (1 + np) 127 ++ [1, 127]) ++
      (encodeSection 3 [1, 0] ++ (encodeSection 5 ([1, 0] ++ encodeULEB128 mp) ++
      (encodeSection 7 [2, 1, 102, 0, 0, 3, 109, 101, 109, 2, 0] ++
       encodeSection 10 ([1] ++ encodeULEB128 ((if nl == 0 then [0] else [1] ++ encodeULEB128 nl ++ [127]) ++ encodeInstrs body ++ [11]).length ++
         ((if nl == 0 then [0] else [1] ++ encodeULEB128 nl ++ [127]) ++ encodeInstrs body ++ [11]))))))).take 8 = wasmHeader := by
    rw [List.take_left' (by rfl)]
  have hdrop : (wasmHeader ++ (encodeSection 1 ([1, 96] ++ encodeULEB128 (1 + np) ++ List.replicate (1 + np) 127 ++ [1, 127]) ++
      (encodeSection 3 [1, 0] ++ (encodeSection 5 ([1, 0] ++ encodeULEB128 mp) ++
      (encodeSection 7 [2, 1, 102, 0, 0, 3, 109, 101, 109, 2, 0] ++
       encodeSection 10 ([1] ++ encodeULEB128 ((if nl == 0 then [0] else [1] ++ encodeULEB128 nl ++ [127]) ++ encodeInstrs body ++ [11]).length ++
         ((if nl == 0 then [0] else [1] ++ encodeULEB128 nl ++ [127]) ++ encodeInstrs body ++ [11]))))))).drop 8 =
      encodeSection 1 ([1, 96] ++ encodeULEB128 (1 + np) ++ List.replicate (1 + np) 127 ++ [1, 127]) ++
      (encodeSection 3 [1, 0] ++ (encodeSection 5 ([1, 0] ++ encodeULEB128 mp) ++
      (encodeSection 7 [2, 1, 102, 0, 0, 3, 109, 101, 109, 2, 0] ++
       encodeSection 10 ([1] ++ encodeULEB128 ((if nl == 0 then [0] else [1] ++ encodeULEB128 nl ++ [127]) ++ encodeInstrs body ++ [11]).length ++
         ((if nl == 0 then [0] else [1] ++ encodeULEB128 nl ++ [127]) ++ encodeInstrs body ++ [11]))))) := by
    rw [List.drop_left' (by rfl)]
  have hTypeLen : ([1, 96] ++ encodeULEB128 (1 + np) ++ List.replicate (1 + np) 127 ++ [1, 127]).length < 128 ^ 10 := by
    have hu := encodeULEB128_length_le (1 + np) (h10 _ hnp)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    unfold u32Limit at hnp; omega
  have hMemLen : (1 :: 0 :: encodeULEB128 mp).length < 128 ^ 10 := by
    have hu := encodeULEB128_length_le mp (h10 _ hmpB)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hwpPos : Nat.blt 0 (1 + np) = true := (nat_blt_true_iff 0 (1 + np)).mpr (by omega)
  have hmpPosB : Nat.blt 0 mp = true := (nat_blt_true_iff 0 mp).mpr hmpPos
  have hsubNp : LexLeanRuntime.subtract (1 + np) 1 = np := by change (1 + np) - 1 = np; omega
  cases nl with
  | zero =>
      have hBodyLen : ([0] ++ encodeInstrs body ++ [11]).length < 128 ^ 10 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; unfold u32Limit at hbodyB; omega
      have hCodeLen : ([1] ++ encodeULEB128 ([0] ++ encodeInstrs body ++ [11]).length ++ ([0] ++ encodeInstrs body ++ [11])).length < 128 ^ 10 := by
        have hu := encodeULEB128_length_le ([0] ++ encodeInstrs body ++ [11]).length hBodyLen
        simp only [List.length_append, List.length_cons, List.length_nil] at hu ⊢; unfold u32Limit at hbodyB; omega
      unfold decodeModule decodeModuleSingle encodeModule
      dsimp only [beq_self_eq_true, ↓reduceIte]
      rw [listTake_eq, listDrop_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, hhdr, hdrop, (natListEq_iff _ _).mpr rfl]
      rw [if_pos rfl]
      rw [decodeSection_encode 1 _ _ hTypeLen]; dsimp only
      rw [List.append_assoc, List.append_assoc]
      dsimp only [List.cons_append, List.nil_append]
      rw [Nat.beq_refl, if_pos rfl, Nat.beq_refl, if_pos rfl]
      rw [decodeULEB128_encode (1 + np) (h10 _ hnp)]; dsimp only
      rw [hwpPos, if_pos rfl, listAppend_eq, listReplicateNat_eq, (natListEq_iff _ _).mpr rfl, if_pos rfl, hsubNp]
      rw [decodeSection_encode 3 _ _ (by change 2 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]
      rw [decodeSection_encode 5 _ _ hMemLen]; dsimp only
      rw [Nat.beq_refl, if_pos rfl, Nat.beq_refl, if_pos rfl]
      have hmpDec := decodeULEB128_encode mp (h10 _ hmpB) []
      rw [List.append_nil] at hmpDec
      rw [hmpDec]; dsimp only
      rw [hmpPosB, if_pos rfl]
      rw [decodeSection_encode 7 _ _ (by change 11 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]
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
      have hne : ((k + 1) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero k)
      have hLocsLen : ([1] ++ encodeULEB128 (k + 1) ++ [127]).length ≤ 12 := by
        have hu := encodeULEB128_length_le (k + 1) (h10 _ hnlB)
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hBodyLen : (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11]).length < 128 ^ 10 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hLocsLen ⊢; unfold u32Limit at hbodyB; omega
      have hCodeLen : ([1] ++ encodeULEB128 (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11]).length ++ (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11])).length < 128 ^ 10 := by
        have hu := encodeULEB128_length_le (([1] ++ encodeULEB128 (k + 1) ++ [127]) ++ encodeInstrs body ++ [11]).length hBodyLen
        simp only [List.length_append, List.length_cons, List.length_nil] at hu hLocsLen ⊢; unfold u32Limit at hbodyB; omega
      unfold decodeModule decodeModuleSingle encodeModule
      dsimp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [listTake_eq, listDrop_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, hhdr, hdrop, (natListEq_iff _ _).mpr rfl]
      rw [if_pos rfl]
      rw [decodeSection_encode 1 _ _ hTypeLen]; dsimp only
      rw [List.append_assoc, List.append_assoc]
      dsimp only [List.cons_append, List.nil_append]
      rw [Nat.beq_refl, if_pos rfl, Nat.beq_refl, if_pos rfl]
      rw [decodeULEB128_encode (1 + np) (h10 _ hnp)]; dsimp only
      rw [hwpPos, if_pos rfl, listAppend_eq, listReplicateNat_eq, (natListEq_iff _ _).mpr rfl, if_pos rfl, hsubNp]
      rw [decodeSection_encode 3 _ _ (by change 2 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]
      rw [decodeSection_encode 5 _ _ hMemLen]; dsimp only
      rw [Nat.beq_refl, if_pos rfl, Nat.beq_refl, if_pos rfl]
      have hmpDec := decodeULEB128_encode mp (h10 _ hmpB) []
      rw [List.append_nil] at hmpDec
      rw [hmpDec]; dsimp only
      rw [hmpPosB, if_pos rfl]
      rw [decodeSection_encode 7 _ _ (by change 11 < 128 ^ 10; omega)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]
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

/-! ## Stage 3: Soundness Proof of Generated checkCert and checkModule (Step 2.2: Memory + Bounded Loops) -/

theorem letLimit_le_requiredTotalLocals (l : Nat) (c : Cert) : l ≤ requiredTotalLocals l c := by
  induction c with
  | cConstU32 | cConstBool | cVar | cConstFold _ | cConstTrap | cMemLen => simp [requiredTotalLocals]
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
  | cLoadByte _ _ ih =>
      simp only [requiredTotalLocals, natMax_eq]
      exact Nat.le_trans ih (Nat.le_max_right _ _)
  | cCall _ _ ih => exact ih
  | cForLoop _ _ _ _ _ ih1 _ _ _ =>
      simp only [requiredTotalLocals, natMax_eq]
      exact Nat.le_trans ih1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

def localsPreserve (envLen letLimit scratchBase : Nat) (locs1 locs2 : List Nat) : Prop :=
  locs1.length = locs2.length ∧
  (∀ i, i ≤ envLen → locs1[i]? = locs2[i]?) ∧
  (∀ i, letLimit ≤ i → i < scratchBase → locs1[i]? = locs2[i]?)

def locsMatchEnv (mem : List Nat) (env : List Val) (locs : List Nat) : Prop :=
  locs[0]? = some mem.length ∧
  ∀ (i : Nat) v, env[i]? = some v → locs[i + 1]? = some (valToI32 v)

theorem localsPreserve_refl (e l s : Nat) (locs : List Nat) : localsPreserve e l s locs locs :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem localsPreserve_trans {e l s : Nat} {l1 l2 l3 : List Nat}
    (h1 : localsPreserve e l s l1 l2) (h2 : localsPreserve e l s l2 l3) :
    localsPreserve e l s l1 l3 :=
  ⟨h1.1.trans h2.1,
   fun i hi => (h1.2.1 i hi).trans (h2.2.1 i hi),
   fun i hl hs => (h1.2.2 i hl hs).trans (h2.2.2 i hl hs)⟩

theorem locsMatchEnv_of_preserve {mem : List Nat} {env : List Val} {l s : Nat} {l1 l2 : List Nat}
    (hm : locsMatchEnv mem env l1) (hp : localsPreserve env.length l s l1 l2) :
    locsMatchEnv mem env l2 := by
  refine ⟨by rw [← hp.2.1 0 (Nat.zero_le _)]; exact hm.1, ?_⟩
  intro i v hv
  have hlt : i < env.length := by
    cases Nat.lt_or_ge i env.length with
    | inl h => exact h
    | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
  rw [← hp.2.1 (i + 1) (by omega)]
  exact hm.2 i v hv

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

def stepSound (mem : List Nat) (envLen letLimit scratchBase : Nat) (w : List Instr)
    (stk locs : List Nat) (out : Outcome) : Prop :=
  match out with
  | .val v =>
      ∃ minGas locs', localsPreserve envLen letLimit scratchBase locs locs' ∧
        ∀ gas, minGas ≤ gas → evalInstrs mem gas w stk locs = WasmStep.ok (valToI32 v :: stk) locs'
  | .trap =>
      ∃ minGas, ∀ gas, minGas ≤ gas → evalInstrs mem gas w stk locs = WasmStep.trap
  | .stuck => False

private theorem evalInstrs_checkedAdd_tail
    (mem : List Nat) (gas : Nat) (t1 t2 t3 a b : Nat) (stk locs3 : List Nat)
    (haLt : a < u32Limit) (hbLt : b < u32Limit)
    (ht12 : t1 < t2) (ht23 : t2 < t3) (ht3 : t3 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrs mem gas [.localSet t2, .localGet t1, .localGet t2, .i32Add, .localSet t3,
                .localGet t3, .localGet t1, .i32LtU, .ifVoid [.unreachable], .localGet t3] (b :: stk) locs3 =
      if a + b < u32Limit then WasmStep.ok ((a + b) :: stk) ((locs3.set t2 b).set t3 ((a + b) % u32Limit)) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) (by omega)
  rcases hset2 with ⟨hset2Eq, hset2Len, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  have hset3 := setLocal_spec (locs := locs3.set t2 b) (idx := t3) (v := (a + b) % u32Limit) (by omega)
  rcases hset3 with ⟨hset3Eq, _, hset3At, hset3Ne⟩
  have ht1'' : ((locs3.set t2 b).set t3 ((a + b) % u32Limit))[t1]? = some a := by
    rw [hset3Ne t1 (by omega)]; exact ht1'
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2Eq]; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1']; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2At]; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset3Eq]; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset3At]; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1'']; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]
  have hover := checkedAdd_overflow_iff a b haLt hbLt
  by_cases hsum : a + b < u32Limit
  · have hnotlt : ¬((a + b) % u32Limit < a) := by intro h; exact hover.mp h hsum
    have hcond : boolToNat (decide ((a + b) % u32Limit < a)) = 0 := by simp [hnotlt, boolToNat]
    rw [if_pos hsum, hcond]
    rw [evalInstrs_cons]; simp only [evalInstr]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset3At]; dsimp only
    rw [evalInstrs_nil, Nat.mod_eq_of_lt hsum]
  · have hlt : (a + b) % u32Limit < a := hover.mpr hsum
    have hcond : boolToNat (decide ((a + b) % u32Limit < a)) = 1 := by simp [hlt, boolToNat]
    rw [if_neg hsum, hcond]
    rw [evalInstrs_cons]; simp only [evalInstr]
    simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
    rw [evalInstrs_cons]; simp only [evalInstr]

private theorem evalInstrs_checkedSub_tail
    (mem : List Nat) (gas : Nat) (t1 t2 a b : Nat) (stk locs3 : List Nat)
    (haLt : a < u32Limit) (hbLt : b < u32Limit)
    (ht12 : t1 < t2) (ht2 : t2 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrs mem gas [.localSet t2, .localGet t1, .localGet t2, .i32LtU, .ifVoid [.unreachable],
                .localGet t1, .localGet t2, .i32Sub] (b :: stk) locs3 =
      if b ≤ a then WasmStep.ok ((a - b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) ht2
  rcases hset2 with ⟨hset2Eq, _, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2Eq]; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1']; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2At]; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]
  by_cases hle : b ≤ a
  · have hnotlt : ¬(a < b) := by omega
    have hcond : boolToNat (decide (a < b)) = 0 := by simp [hnotlt, boolToNat]
    have hsubEq : (a + u32Limit - b) % u32Limit = a - b := by
      have h1 : a + u32Limit - b = (a - b) + u32Limit := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos hle, hcond]
    rw [evalInstrs_cons]; simp only [evalInstr]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1']; dsimp only
    rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2At]; dsimp only
    rw [evalInstrs_cons]; simp only [evalInstr]; rw [evalInstrs_nil, hsubEq]
  · have hlt : a < b := by omega
    have hcond : boolToNat (decide (a < b)) = 1 := by simp [hlt, boolToNat]
    rw [if_neg hle, hcond]
    rw [evalInstrs_cons]; simp only [evalInstr]
    simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
    rw [evalInstrs_cons]; simp only [evalInstr]

private theorem evalInstrs_checkedMul_tail
    (mem : List Nat) (gas : Nat) (t1 t2 a b : Nat) (stk locs3 : List Nat)
    (ht12 : t1 < t2) (ht2 : t2 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrs mem gas [.localSet t2, .localGet t1,
                .ifVoid [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]],
                .localGet t1, .localGet t2, .i32Mul] (b :: stk) locs3 =
      if a * b < u32Limit then WasmStep.ok ((a * b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) ht2
  rcases hset2 with ⟨hset2Eq, _, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  have hmaxLt : u32Max < u32Limit := by decide
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2Eq]; dsimp only
  rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1']; dsimp only
  by_cases ha0 : a = 0
  · subst ha0
    have h0lt : 0 * b < u32Limit := by unfold u32Limit; omega
    rw [if_pos h0lt]
    rw [evalInstrs_cons]; simp only [evalInstr]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1']; dsimp only
    rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2At]; dsimp only
    rw [evalInstrs_cons]; simp only [evalInstr]; rw [evalInstrs_nil, Nat.zero_mul, Nat.zero_mod]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have hover := checkedMul_overflow_iff a b hapos
    have hguard : evalInstrs mem gas [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]] stk (locs3.set t2 b) =
        if a * b < u32Limit then WasmStep.ok stk (locs3.set t2 b) else WasmStep.trap := by
      rw [evalInstrs_cons]; simp only [evalInstr]; rw [if_pos hmaxLt]; dsimp only
      rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1']; dsimp only
      rw [evalInstrs_cons]; simp only [evalInstr]; simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
      rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2At]; dsimp only
      rw [evalInstrs_cons]; simp only [evalInstr]
      by_cases hmul : a * b < u32Limit
      · have hnotlt : ¬(u32Max / a < b) := by intro hlt; exact hover.mp hlt hmul
        have hcond : boolToNat (decide (u32Max / a < b)) = 0 := by simp [hnotlt, boolToNat]
        rw [if_pos hmul, hcond]
        rw [evalInstrs_cons]; simp only [evalInstr]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, evalInstrs_nil]
      · have hlt : u32Max / a < b := hover.mpr hmul
        have hcond : boolToNat (decide (u32Max / a < b)) = 1 := by simp [hlt, boolToNat]
        rw [if_neg hmul, hcond]
        rw [evalInstrs_cons]; simp only [evalInstr]
        simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
        rw [evalInstrs_cons]; simp only [evalInstr]
    rw [evalInstrs_cons]; simp only [evalInstr]; simp only [bne_iff_ne, ne_eq, ha0, not_false_eq_true, ↓reduceIte, hguard]
    by_cases hmul : a * b < u32Limit
    · have hmulEq : (a * b) % u32Limit = a * b := Nat.mod_eq_of_lt hmul
      rw [if_pos hmul, if_pos hmul]; dsimp only
      rw [evalInstrs_cons]; simp only [evalInstr]; rw [ht1']; dsimp only
      rw [evalInstrs_cons]; simp only [evalInstr]; rw [hset2At]; dsimp only
      rw [evalInstrs_cons]; simp only [evalInstr]; rw [evalInstrs_nil, hmulEq]
    · rw [if_neg hmul, if_neg hmul]

private theorem evalLoop_wasm_sound
    (mem : List Nat) (env : List Val) (letLimit scratchBase tFuel totalLocals : Nat)
    (condE stepE : SrcExpr) (wCond wStep : List Instr) (stk : List Nat)
    (haccLt : env.length + 1 < letLimit) (hle : letLimit ≤ scratchBase)
    (htfGe : scratchBase ≤ tFuel) (htfLt : tFuel < totalLocals)
    (hCond : ∀ (a : Nat) (locs : List Nat), a < u32Limit →
      locsMatchEnv mem (env ++ [.u32 a]) locs → locs.length = totalLocals →
      stepSound mem (env.length + 1) letLimit (tFuel + 1) wCond stk locs (evalExprFull mem (env ++ [.u32 a]) condE))
    (hStep : ∀ (a : Nat) (locs : List Nat), a < u32Limit →
      locsMatchEnv mem (env ++ [.u32 a]) locs → locs.length = totalLocals →
      stepSound mem (env.length + 1) letLimit (tFuel + 1) wStep stk locs (evalExprFull mem (env ++ [.u32 a]) stepE))
    (hCondTy : ∀ a, a < u32Limit → (∃ b, evalExprFull mem (env ++ [.u32 a]) condE = .val (.b b)) ∨ evalExprFull mem (env ++ [.u32 a]) condE = .trap)
    (hStepTy : ∀ a, a < u32Limit → (∃ a', evalExprFull mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨ evalExprFull mem (env ++ [.u32 a]) stepE = .trap) :
    let loopBody :=
      [.localGet tFuel, .i32Eqz, .brIf 1] ++ wCond ++
      [.i32Eqz, .brIf 1] ++ wStep ++
      [.localSet (env.length + 1), .localGet tFuel, .i32Const 1, .i32Sub, .localSet tFuel, .br 0]
    ∀ (fuel acc : Nat) (locs : List Nat),
      fuel < u32Limit → acc < u32Limit →
      locsMatchEnv mem (env ++ [.u32 acc]) locs → locs.length = totalLocals →
      locs[tFuel]? = some fuel →
      match evalLoop fuel acc
          (fun a => evalExprFull mem (env ++ [.u32 a]) condE)
          (fun a => evalExprFull mem (env ++ [.u32 a]) stepE) with
      | .val (.u32 res) =>
          ∃ minGas locs', localsPreserve env.length letLimit scratchBase locs locs' ∧
            locs'[env.length + 1]? = some res ∧
            ∀ gas, minGas ≤ gas → evalInstr mem gas (.loopVoid loopBody) stk locs = WasmStep.br 0 stk locs'
      | .trap =>
          ∃ minGas, ∀ gas, minGas ≤ gas → evalInstr mem gas (.loopVoid loopBody) stk locs = WasmStep.trap
      | _ => False := by
  intro loopBody fuel
  induction fuel with
  | zero =>
      intro acc locs _ _ hlm _ htf
      simp only [evalLoop]
      have haccAt : locs[env.length + 1]? = some acc := by
        have hv := hlm.2 env.length (.u32 acc) (by simp)
        simpa [valToI32] using hv
      refine ⟨1, locs, localsPreserve_refl _ _ _ _, haccAt, ?_⟩
      intro gas hgas
      cases gas with
      | zero => omega
      | succ g =>
          simp only [evalInstr, loopBody]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [evalInstrs_cons]; simp only [evalInstr]; rw [htf]; dsimp only
          rw [evalInstrs_cons]; simp only [evalInstr]
          rw [evalInstrs_cons]; simp only [evalInstr]
          simp [boolToNat]
  | succ f ih =>
      intro acc locs hflt hacc hlm hlen htf
      have haccAt : locs[env.length + 1]? = some acc := by
        have hv := hlm.2 env.length (.u32 acc) (by simp)
        simpa [valToI32] using hv
      have hne0 : ((f + 1) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero f)
      have hpre : ∀ g, evalInstrs mem g loopBody stk locs =
          evalInstrs mem g (wCond ++ [.i32Eqz, .brIf 1] ++ wStep ++
            [.localSet (env.length + 1), .localGet tFuel, .i32Const 1, .i32Sub, .localSet tFuel, .br 0]) stk locs := by
        intro g
        dsimp only [loopBody]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [evalInstrs_cons]; simp only [evalInstr]; rw [htf]; dsimp only
        rw [evalInstrs_cons]; simp only [evalInstr]; rw [hne0]; dsimp only [boolToNat]
        rw [evalInstrs_cons]; simp only [evalInstr]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      rcases hCondTy acc hacc with ⟨flag, hcf⟩ | hctrap
      · have hsc := hCond acc locs hacc hlm hlen
        rw [hcf] at hsc; dsimp only [stepSound] at hsc
        rcases hsc with ⟨gC, locs1, hpresC, hevC⟩
        have hlen1 : locs1.length = totalLocals := hpresC.1.symm.trans hlen
        have hlm1 : locsMatchEnv mem (env ++ [.u32 acc]) locs1 := by
          have hp' : localsPreserve (env ++ [Val.u32 acc]).length letLimit (tFuel + 1) locs locs1 := by
            simpa using hpresC
          exact locsMatchEnv_of_preserve hlm hp'
        have htf1 : locs1[tFuel]? = some (f + 1) := by
          rw [← hpresC.2.2 tFuel (by omega) (by omega)]; exact htf
        have hacc1 : locs1[env.length + 1]? = some acc := by
          rw [← hpresC.2.1 (env.length + 1) (by omega)]; exact haccAt
        cases flag with
        | false =>
            simp only [evalLoop, hcf]
            refine ⟨gC + 1, locs1, ?_, hacc1, ?_⟩
            · refine ⟨hpresC.1, fun i hi => hpresC.2.1 i (by omega), fun i hli hsi => hpresC.2.2 i hli (by omega)⟩
            · intro gas hgas
              cases gas with
              | zero => omega
              | succ g =>
                  simp only [evalInstr]; rw [hpre g]
                  simp only [List.append_assoc]
                  rw [evalInstrs_append, hevC g (by omega)]; dsimp only [valToI32]
                  simp only [List.cons_append, List.nil_append]
                  rw [evalInstrs_cons]; simp only [evalInstr]
                  rw [evalInstrs_cons]; simp only [evalInstr]
                  simp [boolToNat]
        | true =>
            rcases hStepTy acc hacc with ⟨nextAcc, hsf, hnextLt⟩ | hstrap
            · have hss := hStep acc locs1 hacc hlm1 hlen1
              rw [hsf] at hss; dsimp only [stepSound] at hss
              rcases hss with ⟨gS, locs2, hpresS, hevS⟩
              have hlen2 : locs2.length = totalLocals := hpresS.1.symm.trans hlen1
              have htf2 : locs2[tFuel]? = some (f + 1) := by
                rw [← hpresS.2.2 tFuel (by omega) (by omega)]; exact htf1
              have hsetA := setLocal_spec (locs := locs2) (idx := env.length + 1) (v := nextAcc) (by omega)
              rcases hsetA with ⟨hsetAEq, hsetALen, hsetAAt, hsetANe⟩
              let locs3 := locs2.set (env.length + 1) nextAcc
              have htf3 : locs3[tFuel]? = some (f + 1) := by
                dsimp [locs3]; rw [hsetANe tFuel (by omega)]; exact htf2
              have hsetF := setLocal_spec (locs := locs3) (idx := tFuel) (v := f) (by dsimp [locs3]; rw [hsetALen]; omega)
              rcases hsetF with ⟨hsetFEq, hsetFLen, hsetFAt, hsetFNe⟩
              let locs4 := locs3.set tFuel f
              have hlen4 : locs4.length = totalLocals := by dsimp [locs4, locs3]; rw [hsetFLen, hsetALen, hlen2]
              have hsub1 : (f + 1 + u32Limit - 1) % u32Limit = f := by
                have h1 : f + 1 + u32Limit - 1 = f + u32Limit := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have h1lt : (1 : Nat) < u32Limit := by unfold u32Limit; omega
              have hlm4 : locsMatchEnv mem (env ++ [.u32 nextAcc]) locs4 := by
                refine ⟨?_, ?_⟩
                · dsimp [locs4, locs3]
                  rw [hsetFNe 0 (by omega), hsetANe 0 (by omega), ← hpresS.2.1 0 (by omega), ← hpresC.2.1 0 (by omega)]
                  exact hlm.1
                · intro i v hv
                  by_cases hi : i < env.length
                  · rw [List.getElem?_append_left hi] at hv
                    dsimp [locs4, locs3]
                    rw [hsetFNe (i + 1) (by omega), hsetANe (i + 1) (by omega),
                        ← hpresS.2.1 (i + 1) (by omega), ← hpresC.2.1 (i + 1) (by omega)]
                    exact hlm.2 i v (by rw [List.getElem?_append_left hi]; exact hv)
                  · have hge : env.length ≤ i := Nat.le_of_not_lt hi
                    rw [List.getElem?_append_right hge] at hv
                    have h0 : i - env.length = 0 := by cases hk : i - env.length with | zero => rfl | succ k => simp [hk] at hv
                    have hieq : i = env.length := by omega
                    simp [h0] at hv; subst hv; rw [hieq]
                    dsimp [locs4, locs3]; rw [hsetFNe (env.length + 1) (by omega)]; exact hsetAAt
              have hpres04 : localsPreserve env.length letLimit scratchBase locs locs4 := by
                refine ⟨by omega, ?_, ?_⟩
                · intro i hi
                  dsimp [locs4, locs3]
                  rw [hsetFNe i (by omega), hsetANe i (by omega), ← hpresS.2.1 i (by omega), ← hpresC.2.1 i (by omega)]
                · intro i hli hsi
                  dsimp [locs4, locs3]
                  rw [hsetFNe i (by omega), hsetANe i (by omega), ← hpresS.2.2 i hli (by omega), ← hpresC.2.2 i hli (by omega)]
              have hiter : ∀ g, max gC gS ≤ g →
                  evalInstrs mem g loopBody stk locs = WasmStep.br 0 stk locs4 := by
                intro g hg
                rw [hpre g]
                simp only [List.append_assoc]
                rw [evalInstrs_append, hevC g (by omega)]; dsimp only [valToI32]
                simp only [List.cons_append, List.nil_append]
                rw [evalInstrs_cons]; simp only [evalInstr]
                rw [evalInstrs_cons]; simp only [evalInstr]
                simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, boolToNat, bne_self_eq_false, Bool.false_eq_true]
                rw [evalInstrs_append, hevS g (by omega)]; dsimp only [valToI32]
                rw [evalInstrs_cons]; simp only [evalInstr]; rw [hsetAEq]; dsimp only
                rw [evalInstrs_cons]; simp only [evalInstr]; rw [htf3]; dsimp only
                rw [evalInstrs_cons]; simp only [evalInstr]; rw [if_pos h1lt]; dsimp only
                rw [evalInstrs_cons]; simp only [evalInstr]; rw [hsub1]
                rw [evalInstrs_cons]; simp only [evalInstr]; rw [hsetFEq]; dsimp only
                rw [evalInstrs_cons]; simp only [evalInstr]; rfl
              have hrec := ih nextAcc locs4 (by omega) hnextLt hlm4 hlen4 hsetFAt
              simp only [evalLoop, hcf, hsf]
              cases hres : evalLoop f nextAcc
                  (fun a => evalExprFull mem (env ++ [.u32 a]) condE)
                  (fun a => evalExprFull mem (env ++ [.u32 a]) stepE) with
              | val rv =>
                  rw [hres] at hrec
                  cases rv with
                  | b _ => exact hrec
                  | u32 res =>
                      rcases hrec with ⟨gR, locs5, hpresR, hresAt, hevR⟩
                      refine ⟨max (max gC gS) gR + 1, locs5, localsPreserve_trans hpres04 hpresR, hresAt, ?_⟩
                      intro gas hgas
                      cases gas with
                      | zero => omega
                      | succ g =>
                          simp only [evalInstr]
                          rw [hiter g (by omega)]
                          exact hevR g (by omega)
              | trap =>
                  rw [hres] at hrec
                  rcases hrec with ⟨gR, hevR⟩
                  refine ⟨max (max gC gS) gR + 1, ?_⟩
                  intro gas hgas
                  cases gas with
                  | zero => omega
                  | succ g =>
                      simp only [evalInstr]
                      rw [hiter g (by omega)]
                      exact hevR g (by omega)
              | stuck =>
                  rw [hres] at hrec; exact hrec
            · have hss := hStep acc locs1 hacc hlm1 hlen1
              rw [hstrap] at hss; dsimp only [stepSound] at hss
              rcases hss with ⟨gS, hevS⟩
              simp only [evalLoop, hcf, hstrap]
              refine ⟨max gC gS + 1, ?_⟩
              intro gas hgas
              cases gas with
              | zero => omega
              | succ g =>
                  simp only [evalInstr]; rw [hpre g]
                  simp only [List.append_assoc]
                  rw [evalInstrs_append, hevC g (by omega)]; dsimp only [valToI32]
                  simp only [List.cons_append, List.nil_append]
                  rw [evalInstrs_cons]; simp only [evalInstr]
                  rw [evalInstrs_cons]; simp only [evalInstr]
                  simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, boolToNat, bne_self_eq_false, Bool.false_eq_true]
                  rw [evalInstrs_append, hevS g (by omega)]
      · have hsc := hCond acc locs hacc hlm hlen
        rw [hctrap] at hsc; dsimp only [stepSound] at hsc
        rcases hsc with ⟨gC, hevC⟩
        simp only [evalLoop, hctrap]
        refine ⟨gC + 1, ?_⟩
        intro gas hgas
        cases gas with
        | zero => omega
        | succ g =>
            simp only [evalInstr]; rw [hpre g]
            simp only [List.append_assoc]
            rw [evalInstrs_append, hevC g (by omega)]

theorem checkCert_sound (mem : List Nat) (hmem : validMem mem)
    (e : SrcExpr) (cert : Cert) (tenv : List SrcType) (env : List Val)
    (letLimit scratchBase totalLocals : Nat) (t : SrcType) (w : List Instr)
    (stk locs : List Nat)
    (hcheck : checkCert [] 0 env.length letLimit scratchBase totalLocals e cert = some w)
    (ht : typeOf [] 0 tenv e = some t)
    (hm : envMatches tenv env)
    (hlocs : locsMatchEnv mem env locs)
    (hlen : locs.length = totalLocals)
    (hel : env.length + 1 ≤ letLimit)
    (hls : letLimit ≤ scratchBase)
    (hlo : letLimit ≤ totalLocals) :
    stepSound mem env.length letLimit scratchBase w stk locs (evalExprFull mem env e) := by
  induction cert generalizing e tenv env scratchBase t w stk locs with
  | cConstU32 =>
      cases e with
      | constU32 n =>
          simp only [checkCert] at hcheck
          split at hcheck
          · rename_i hn
            injection hcheck with hw; subst hw
            have hn' : n < u32Limit := (nat_blt_true_iff _ _).mp hn
            simp only [evalExprFull, stepSound, valToI32]
            refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun gas _ => ?_⟩
            rw [evalInstrs_cons]; simp only [evalInstr, hn', ↓reduceIte, evalInstrs_nil]
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cConstBool =>
      cases e with
      | constBool b =>
          simp only [checkCert] at hcheck; injection hcheck with hw; subst hw
          simp only [evalExprFull, stepSound]
          refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun gas _ => ?_⟩
          cases b <;> (rw [evalInstrs_cons]; simp [evalInstr, valToI32, u32Limit, evalInstrs_nil])
      | _ => simp [checkCert] at hcheck
  | cVar =>
      cases e with
      | var idx =>
          simp only [checkCert] at hcheck
          split at hcheck
          · injection hcheck with hw; subst hw
            simp only [typeOf, listGet_eq] at ht
            rcases hm.2 idx t ht with ⟨v, hv, _⟩
            have hl := hlocs.2 idx v hv
            simp only [evalExprFull, hv, stepSound]
            refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun gas _ => ?_⟩
            rw [evalInstrs_cons]; simp only [evalInstr, hl, evalInstrs_nil]
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cLet cRhs cBody ihr ihb =>
      cases e with
      | letE rhs body =>
          simp only [checkCert] at hcheck
          split at hcheck
          · rename_i hltL
            have hltL' : env.length + 1 < letLimit := (nat_blt_true_iff _ _).mp hltL
            cases hr : checkCert [] 0 env.length letLimit scratchBase totalLocals rhs cRhs with
            | none => rw [hr] at hcheck; cases hcheck
            | some wRhs =>
                rw [hr] at hcheck
                cases hb : checkCert [] 0 (env.length + 1) letLimit scratchBase totalLocals body cBody with
                | none => rw [hb] at hcheck; cases hcheck
                | some wBody =>
                    rw [hb] at hcheck; injection hcheck with hw; subst hw
                    simp only [listAppend_eq]
                    simp only [typeOf] at ht
                    cases htr : typeOf [] 0 tenv rhs with
                    | none => rw [htr] at ht; cases ht
                    | some tRhs =>
                        rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
                        have hsoundR := ihr rhs tenv env scratchBase tRhs wRhs stk locs hr htr hm hlocs hlen hel hls
                        rcases typeOf_sound rhs mem hmem tenv env tRhs htr hm with ⟨vR, hevR, hvR⟩ | htrapR
                        · rw [hevR] at hsoundR; dsimp only [stepSound] at hsoundR
                          rcases hsoundR with ⟨gR, locs1, hpresR, hevWR⟩
                          have hlen1 : locs1.length = totalLocals := hpresR.1.symm.trans hlen
                          have hset := setLocal_spec (locs := locs1) (idx := env.length + 1) (v := valToI32 vR) (by omega)
                          rcases hset with ⟨hsetEq, hsetLen, hsetAt, hsetNe⟩
                          let locs2 := locs1.set (env.length + 1) (valToI32 vR)
                          have hlocs2 : locsMatchEnv mem (env ++ [vR]) locs2 := by
                            refine ⟨by dsimp [locs2]; rw [hsetNe 0 (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresR).1, ?_⟩
                            intro i v hv
                            by_cases hi : i < env.length
                            · rw [List.getElem?_append_left hi] at hv
                              dsimp [locs2]; rw [hsetNe (i + 1) (by omega)]
                              exact (locsMatchEnv_of_preserve hlocs hpresR).2 i v hv
                            · have hge : env.length ≤ i := Nat.le_of_not_lt hi
                              rw [List.getElem?_append_right hge] at hv
                              have h0 : i - env.length = 0 := by cases hk : i - env.length with | zero => rfl | succ k => simp [hk] at hv
                              have hieq : i = env.length := by omega
                              simp [h0] at hv; subst hv; rw [hieq]; exact hsetAt
                          have hb' : checkCert [] 0 (env ++ [vR]).length letLimit scratchBase totalLocals body cBody = some wBody := by simpa using hb
                          have hsoundB := ihb body (tenv ++ [tRhs]) (env ++ [vR]) scratchBase t wBody stk locs2
                            hb' ht (envMatches_append hm hvR) hlocs2 (by dsimp [locs2]; rw [hsetLen, ← hpresR.1, hlen]) (by simp [nat_blt_true_iff] at *; omega) hls
                          have hstep : ∀ gas, gR ≤ gas → evalInstrs mem gas (wRhs ++ Instr.localSet (env.length + 1) :: wBody) stk locs = evalInstrs mem gas wBody stk locs2 := by
                            intro gas hgas
                            rw [evalInstrs_append, hevWR gas hgas]; dsimp only
                            rw [evalInstrs_cons]; simp only [evalInstr, hsetEq]; rfl
                          simp only [evalExprFull, hevR]
                          cases hevB : evalExprFull mem (env ++ [vR]) body with
                          | val vB =>
                              rw [hevB] at hsoundB; dsimp only [stepSound] at hsoundB ⊢
                              rcases hsoundB with ⟨gB, locs3, hpresB, hevWB⟩
                              refine ⟨max gR gB, locs3, ?_, fun gas hgas => by rw [hstep gas (by omega), hevWB gas (by omega)]⟩
                              have hlen3 : locs.length = locs3.length := by rw [hpresR.1, ← hsetLen, hpresB.1]
                              refine ⟨hlen3, ?_, ?_⟩
                              · intro i hi; rw [hpresR.2.1 i hi, ← hsetNe i (by omega)]; exact hpresB.2.1 i (by simp; omega)
                              · intro i hli hsi; rw [hpresR.2.2 i hli hsi, ← hsetNe i (by omega)]; exact hpresB.2.2 i hli hsi
                          | trap =>
                              rw [hevB] at hsoundB; dsimp only [stepSound] at hsoundB ⊢
                              rcases hsoundB with ⟨gB, hevWB⟩
                              exact ⟨max gR gB, fun gas hgas => by rw [hstep gas (by omega), hevWB gas (by omega)]⟩
                          | stuck => rw [hevB] at hsoundB; exact hsoundB
                        · rw [htrapR] at hsoundR; dsimp only [stepSound] at hsoundR
                          rcases hsoundR with ⟨gR, hevWR⟩
                          simp only [evalExprFull, htrapR, stepSound]
                          exact ⟨gR, fun gas hgas => by rw [evalInstrs_append, hevWR gas hgas]⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cIf cC cT cE ihc iht ihe =>
      cases e with
      | ifE cond thn els =>
          simp only [checkCert] at hcheck
          cases hc : checkCert [] 0 env.length letLimit scratchBase totalLocals cond cC with
          | none => rw [hc] at hcheck; cases hcheck
          | some wC =>
              rw [hc] at hcheck
              cases htC : checkCert [] 0 env.length letLimit scratchBase totalLocals thn cT with
              | none => rw [htC] at hcheck; cases hcheck
              | some wT =>
                  rw [htC] at hcheck
                  cases heC : checkCert [] 0 env.length letLimit scratchBase totalLocals els cE with
                  | none => rw [heC] at hcheck; cases hcheck
                  | some wE =>
                      rw [heC] at hcheck; injection hcheck with hw; subst hw
                      simp only [listAppend_eq]
                      simp only [typeOf] at ht
                      cases htc : typeOf [] 0 tenv cond with
                      | none => rw [htc] at ht; cases ht
                      | some tc =>
                          rw [htc] at ht; cases tc with
                          | u32 => cases ht
                          | bool =>
                              cases htt : typeOf [] 0 tenv thn with
                              | none => rw [htt] at ht; cases ht
                              | some tt =>
                                  rw [htt] at ht
                                  cases hte : typeOf [] 0 tenv els with
                                  | none => rw [hte] at ht; cases ht
                                  | some te =>
                                      rw [hte] at ht; dsimp only at ht
                                      split at ht
                                      · rename_i heq
                                        have htte : tt = te := (srcTypeEq_iff _ _).mp heq
                                        subst htte; injection ht with htEq; subst htEq
                                        have hsc := ihc cond tenv env scratchBase .bool wC stk locs hc htc hm hlocs hlen hel hls
                                        rcases typeOf_sound cond mem hmem tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                                        · rw [hevc] at hsc; dsimp only [stepSound] at hsc
                                          rcases hsc with ⟨gC, locs1, hpresC, hevWC⟩
                                          have hlocs1 := locsMatchEnv_of_preserve hlocs hpresC
                                          have hlen1 := hpresC.1.symm.trans hlen
                                          cases vc with
                                          | u32 _ => cases hvc
                                          | b flag =>
                                              cases flag with
                                              | true =>
                                                  have hst := iht thn tenv env scratchBase tt wT stk locs1 htC htt hm hlocs1 hlen1 hel hls
                                                  simp only [evalExprFull, hevc]
                                                  have hpre : ∀ gas, gC ≤ gas → evalInstrs mem gas (wC ++ [.ifI32 wT wE]) stk locs = evalInstrs mem gas wT stk locs1 := by
                                                    intro gas hgas
                                                    rw [evalInstrs_append, hevWC gas hgas]; dsimp only
                                                    rw [evalInstrs_cons]; simp only [evalInstr, valToI32, show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
                                                    cases evalInstrs mem gas wT stk locs1 <;> simp [evalInstrs_nil]
                                                  cases hevt : evalExprFull mem env thn with
                                                  | val vt =>
                                                      rw [hevt] at hst; dsimp only [stepSound] at hst ⊢
                                                      rcases hst with ⟨gT, locs2, hpresT, hevWT⟩
                                                      exact ⟨max gC gT, locs2, localsPreserve_trans hpresC hpresT, fun gas hgas => by rw [hpre gas (by omega), hevWT gas (by omega)]⟩
                                                  | trap =>
                                                      rw [hevt] at hst; dsimp only [stepSound] at hst ⊢
                                                      rcases hst with ⟨gT, hevWT⟩
                                                      exact ⟨max gC gT, fun gas hgas => by rw [hpre gas (by omega), hevWT gas (by omega)]⟩
                                                  | stuck => rw [hevt] at hst; exact hst
                                              | false =>
                                                  have hse := ihe els tenv env scratchBase tt wE stk locs1 heC hte hm hlocs1 hlen1 hel hls
                                                  simp only [evalExprFull, hevc]
                                                  have hpre : ∀ gas, gC ≤ gas → evalInstrs mem gas (wC ++ [.ifI32 wT wE]) stk locs = evalInstrs mem gas wE stk locs1 := by
                                                    intro gas hgas
                                                    rw [evalInstrs_append, hevWC gas hgas]; dsimp only
                                                    rw [evalInstrs_cons]; simp only [evalInstr, valToI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                                    cases evalInstrs mem gas wE stk locs1 <;> simp [evalInstrs_nil]
                                                  cases heve : evalExprFull mem env els with
                                                  | val ve =>
                                                      rw [heve] at hse; dsimp only [stepSound] at hse ⊢
                                                      rcases hse with ⟨gE, locs2, hpresE, hevWE⟩
                                                      exact ⟨max gC gE, locs2, localsPreserve_trans hpresC hpresE, fun gas hgas => by rw [hpre gas (by omega), hevWE gas (by omega)]⟩
                                                  | trap =>
                                                      rw [heve] at hse; dsimp only [stepSound] at hse ⊢
                                                      rcases hse with ⟨gE, hevWE⟩
                                                      exact ⟨max gC gE, fun gas hgas => by rw [hpre gas (by omega), hevWE gas (by omega)]⟩
                                                  | stuck => rw [heve] at hse; exact hse
                                        · rw [htrapC] at hsc; dsimp only [stepSound] at hsc
                                          rcases hsc with ⟨gC, hevWC⟩
                                          simp only [evalExprFull, htrapC, stepSound]
                                          exact ⟨gC, fun gas hgas => by rw [evalInstrs_append, hevWC gas hgas]⟩
                                      · cases ht
      | _ => simp [checkCert] at hcheck
  | cNot cS ih =>
      cases e with
      | notE sub =>
          simp only [checkCert] at hcheck
          cases hs : checkCert [] 0 env.length letLimit scratchBase totalLocals sub cS with
          | none => rw [hs] at hcheck; cases hcheck
          | some wS =>
              rw [hs] at hcheck; injection hcheck with hw; subst hw
              simp only [listAppend_eq]
              simp only [typeOf] at ht
              cases hts : typeOf [] 0 tenv sub with
              | none => rw [hts] at ht; cases ht
              | some ts =>
                  rw [hts] at ht; cases ts with
                  | u32 => cases ht
                  | bool =>
                      injection ht with htEq; subst htEq
                      have hss := ih sub tenv env scratchBase .bool wS stk locs hs hts hm hlocs hlen hel hls
                      rcases typeOf_sound sub mem hmem tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrapS
                      · rw [hevs] at hss; dsimp only [stepSound] at hss
                        rcases hss with ⟨gS, locs1, hpresS, hevWS⟩
                        cases vs with
                        | u32 _ => cases hvs
                        | b flag =>
                            simp only [evalExprFull, hevs, stepSound]
                            refine ⟨gS, locs1, hpresS, fun gas hgas => ?_⟩
                            rw [evalInstrs_append, hevWS gas hgas]; dsimp only
                            rw [evalInstrs_cons]; simp only [evalInstr, evalInstrs_nil]
                            cases flag <;> rfl
                      · rw [htrapS] at hss; dsimp only [stepSound] at hss
                        rcases hss with ⟨gS, hevWS⟩
                        simp only [evalExprFull, htrapS, stepSound]
                        exact ⟨gS, fun gas hgas => by rw [evalInstrs_append, hevWS gas hgas]⟩
      | _ => simp [checkCert] at hcheck
  | cSimpleBin cL cR ihl ihr =>
      cases e with
      | binE op l r =>
          simp only [checkCert] at hcheck
          cases hwop : simpleBinWasm op with
          | none => rw [hwop] at hcheck; cases hcheck
          | some wop =>
              rw [hwop] at hcheck
              cases hl : checkCert [] 0 env.length letLimit scratchBase totalLocals l cL with
              | none => rw [hl] at hcheck; cases hcheck
              | some wL =>
                  rw [hl] at hcheck
                  cases hr : checkCert [] 0 env.length letLimit scratchBase totalLocals r cR with
                  | none => rw [hr] at hcheck; cases hcheck
                  | some wR =>
                      rw [hr] at hcheck; injection hcheck with hw; subst hw
                      simp only [listAppend_eq]
                      simp only [typeOf] at ht
                      cases htl : typeOf [] 0 tenv l with
                      | none => rw [htl] at ht; cases ht
                      | some tl =>
                          rw [htl] at ht; dsimp only at ht
                          split at ht
                          · rename_i hleq
                            have htlEq : tl = binOpLhsType op := (srcTypeEq_iff _ _).mp hleq
                            subst htlEq
                            cases htr : typeOf [] 0 tenv r with
                            | none => rw [htr] at ht; cases ht
                            | some tr =>
                                rw [htr] at ht; dsimp only at ht
                                split at ht
                                · rename_i hreq
                                  have htrEq : tr = binOpLhsType op := (srcTypeEq_iff _ _).mp hreq
                                  subst htrEq; injection ht with htEq; subst htEq
                                  have hsl := ihl l tenv env scratchBase (binOpLhsType op) wL stk locs hl htl hm hlocs hlen hel hls
                                  rcases typeOf_sound l mem hmem tenv env (binOpLhsType op) htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                  · rw [hevl] at hsl; dsimp only [stepSound] at hsl
                                    rcases hsl with ⟨gL, locs1, hpresL, hevWL⟩
                                    have hlocs1 := locsMatchEnv_of_preserve hlocs hpresL
                                    have hlen1 := hpresL.1.symm.trans hlen
                                    have hsr := ihr r tenv env scratchBase (binOpLhsType op) wR (valToI32 vl :: stk) locs1 hr htr hm hlocs1 hlen1 hel hls
                                    rcases typeOf_sound r mem hmem tenv env (binOpLhsType op) htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                    · rw [hevr] at hsr; dsimp only [stepSound] at hsr
                                      rcases hsr with ⟨gR, locs2, hpresR, hevWR⟩
                                      have hstep : ∀ gas, max gL gR ≤ gas →
                                          evalInstrs mem gas (wL ++ (wR ++ [wop])) stk locs =
                                          evalInstrs mem gas [wop] (valToI32 vr :: valToI32 vl :: stk) locs2 := by
                                        intro gas hgas
                                        rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only
                                        rw [evalInstrs_append, hevWR gas (by omega)]
                                      simp only [evalExprFull, hevl, hevr]
                                      cases op with
                                      | checkedAdd | checkedSub | checkedMul => simp [simpleBinWasm] at hwop
                                      | checkedDiv =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          by_cases hb0 : b = 0
                                          · subst hb0; simp only [evalBinOp, Nat.beq_refl, ↓reduceIte, stepSound]
                                            refine ⟨max gL gR, fun gas hgas => ?_⟩
                                            rw [hstep gas hgas, evalInstrs_cons]; simp [evalInstr, valToI32]
                                          · have hbeq0 : Nat.beq b 0 = false := by cases h : Nat.beq b 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
                                            have hne : (b == 0) = false := beq_false_of_ne hb0
                                            simp only [evalBinOp, hbeq0, Bool.false_eq_true, ↓reduceIte, portable_quot, hne, stepSound]
                                            refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                            rw [hstep gas hgas, evalInstrs_cons]; simp [evalInstr, valToI32, hne, evalInstrs_nil]
                                      | checkedRem =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          by_cases hb0 : b = 0
                                          · subst hb0; simp only [evalBinOp, Nat.beq_refl, ↓reduceIte, stepSound]
                                            refine ⟨max gL gR, fun gas hgas => ?_⟩
                                            rw [hstep gas hgas, evalInstrs_cons]; simp [evalInstr, valToI32]
                                          · have hbeq0 : Nat.beq b 0 = false := by cases h : Nat.beq b 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
                                            have hne : (b == 0) = false := beq_false_of_ne hb0
                                            simp only [evalBinOp, hbeq0, Bool.false_eq_true, ↓reduceIte, portable_rem, hne, stepSound]
                                            refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                            rw [hstep gas hgas, evalInstrs_cons]; simp [evalInstr, valToI32, hne, evalInstrs_nil]
                                      | eqU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          by_cases h : a = b
                                          · subst h; simp [boolToNat]
                                          · have hbeq : Nat.beq a b = false := by cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
                                            simp [h, hbeq, boolToNat]
                                      | neU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          by_cases h : a = b
                                          · subst h; simp [boolToNat]
                                          · have hbeq : Nat.beq a b = false := by cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
                                            simp [h, hbeq, boolToNat]
                                      | ltU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          by_cases h : a < b
                                          · have hblt : Nat.blt a b = true := (nat_blt_true_iff _ _).mpr h; simp [h, hblt, boolToNat]
                                          · have hblt : Nat.blt a b = false := by cases hb : Nat.blt a b; rfl; exact absurd ((nat_blt_true_iff _ _).mp hb) h
                                            simp [h, hblt, boolToNat]
                                      | leU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          by_cases h : a ≤ b
                                          · have hble : Nat.ble a b = true := (nat_ble_true_iff _ _).mpr h; simp [h, hble, boolToNat]
                                          · have hble : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd ((nat_ble_true_iff _ _).mp hb) h
                                            simp [h, hble, boolToNat]
                                      | gtU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          by_cases h : b < a
                                          · have hblt : Nat.blt b a = true := (nat_blt_true_iff _ _).mpr h; simp [h, hblt, boolToNat]
                                          · have hblt : Nat.blt b a = false := by cases hb : Nat.blt b a; rfl; exact absurd ((nat_blt_true_iff _ _).mp hb) h
                                            simp [h, hblt, boolToNat]
                                      | geU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          by_cases h : b ≤ a
                                          · have hble : Nat.ble b a = true := (nat_ble_true_iff _ _).mpr h; simp [h, hble, boolToNat]
                                          · have hble : Nat.ble b a = false := by cases hb : Nat.ble b a; rfl; exact absurd ((nat_ble_true_iff _ _).mp hb) h
                                            simp [h, hble, boolToNat]
                                      | andBool =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | u32 _ => cases hvl | b b1 =>
                                          cases vr with | u32 _ => cases hvr | b b2 =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          cases b1 <;> cases b2 <;> rfl
                                      | orBool =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | u32 _ => cases hvl | b b1 =>
                                          cases vr with | u32 _ => cases hvr | b b2 =>
                                          simp only [evalBinOp, stepSound]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun gas hgas => ?_⟩
                                          rw [hstep gas hgas, evalInstrs_cons]; simp only [evalInstr, valToI32, evalInstrs_nil]
                                          cases b1 <;> cases b2 <;> rfl
                                    · rw [htrapR] at hsr; dsimp only [stepSound] at hsr
                                      rcases hsr with ⟨gR, hevWR⟩
                                      simp only [evalExprFull, hevl, htrapR, stepSound]
                                      exact ⟨max gL gR, fun gas hgas => by rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only; rw [evalInstrs_append, hevWR gas (by omega)]⟩
                                  · rw [htrapL] at hsl; dsimp only [stepSound] at hsl
                                    rcases hsl with ⟨gL, hevWL⟩
                                    simp only [evalExprFull, htrapL, stepSound]
                                    exact ⟨gL, fun gas hgas => by rw [evalInstrs_append, hevWL gas hgas]⟩
                                · cases ht
                          · cases ht
      | _ => simp [checkCert] at hcheck
  | cCheckedAdd t1 t2 t3 cL cR ihl ihr =>
      cases e with
      | binE op l r =>
          cases op with
          | checkedAdd =>
              simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_blt_true_iff] at hcheck
              split at hcheck
              · rename_i hguard; rcases hguard with ⟨ht1ge, ht12, ht23, ht3lt⟩
                cases hl : checkCert [] 0 env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert [] 0 env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf [] 0 tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht; split at ht
                            · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                              cases htr : typeOf [] 0 tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht; split at ht
                                  · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl; dsimp only [stepSound] at hsl
                                      rcases hsl with ⟨gL, locs1, hpresL, hevWL⟩
                                      cases vl with | b _ => cases hvl | u32 a =>
                                      have hlen1 := hpresL.1.symm.trans hlen
                                      have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := a) (by omega)
                                      rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                                      let locs2 := locs1.set t1 a
                                      have hlen2 : locs2.length = totalLocals := by dsimp [locs2]; omega
                                      have hlocs2 : locsMatchEnv mem env locs2 := by
                                        refine ⟨by dsimp [locs2]; rw [hset1Ne 0 (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresL).1, ?_⟩
                                        intro i v hv
                                        have hi : i < env.length := by cases Nat.lt_or_ge i env.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
                                        dsimp [locs2]; rw [hset1Ne (i + 1) (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresL).2 i v hv
                                      have hsr := ihr r tenv env (t1 + 1) .u32 wR stk locs2 hr htr hm hlocs2 hlen2 hel (by omega)
                                      rcases typeOf_sound r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                      · rw [hevr] at hsr; dsimp only [stepSound] at hsr
                                        rcases hsr with ⟨gR, locs3, hpresR, hevWR⟩
                                        cases vr with | b _ => cases hvr | u32 b =>
                                        have hlen3 := hpresR.1.symm.trans hlen2
                                        have ht1Locs3 : locs3[t1]? = some a := by rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                        have hstep : ∀ gas, max gL gR ≤ gas →
                                            evalInstrs mem gas (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .localGet t2, .i32Add, .localSet t3, .localGet t3, .localGet t1, .i32LtU, .ifVoid [.unreachable], .localGet t3])) stk locs =
                                            if a + b < u32Limit then WasmStep.ok ((a + b) :: stk) ((locs3.set t2 b).set t3 ((a + b) % u32Limit)) else WasmStep.trap := by
                                          intro gas hgas
                                          rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only
                                          rw [evalInstrs_cons]; simp only [evalInstr, valToI32, hset1Eq]
                                          rw [evalInstrs_append, hevWR gas (by omega)]
                                          exact evalInstrs_checkedAdd_tail mem gas t1 t2 t3 a b stk locs3 hvl hvr ht12 ht23 (by omega) ht1Locs3
                                        simp only [evalExprFull, hevl, hevr, evalBinOp]
                                        by_cases hsum : a + b < u32Limit
                                        · have hblt : Nat.blt (a + b) u32Limit = true := (nat_blt_true_iff _ _).mpr hsum
                                          simp only [hblt, ↓reduceIte, stepSound, valToI32]
                                          refine ⟨max gL gR, (locs3.set t2 b).set t3 ((a + b) % u32Limit), ?_, fun gas hgas => by rw [hstep gas hgas, if_pos hsum]⟩
                                          refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                          · intro i hi; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                          · intro i hli hsi; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli hsi]
                                        · have hblt : Nat.blt (a + b) u32Limit = false := by cases h : Nat.blt (a + b) u32Limit; rfl; exact absurd ((nat_blt_true_iff _ _).mp h) hsum
                                          simp only [hblt, Bool.false_eq_true, ↓reduceIte, stepSound]
                                          exact ⟨max gL gR, fun gas hgas => by rw [hstep gas hgas, if_neg hsum]⟩
                                      · rw [htrapR] at hsr; dsimp only [stepSound] at hsr; rcases hsr with ⟨gR, hevWR⟩
                                        simp only [evalExprFull, hevl, htrapR, stepSound]
                                        exact ⟨max gL gR, fun gas hgas => by rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only; rw [evalInstrs_cons]; simp only [evalInstr, valToI32, hset1Eq]; rw [evalInstrs_append, hevWR gas (by omega)]⟩
                                    · rw [htrapL] at hsl; dsimp only [stepSound] at hsl; rcases hsl with ⟨gL, hevWL⟩
                                      simp only [evalExprFull, htrapL, stepSound]
                                      exact ⟨gL, fun gas hgas => by rw [evalInstrs_append, hevWL gas hgas]⟩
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
              simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_blt_true_iff] at hcheck
              split at hcheck
              · rename_i hguard; rcases hguard with ⟨ht1ge, ht12, ht2lt⟩
                cases hl : checkCert [] 0 env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert [] 0 env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf [] 0 tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht; split at ht
                            · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                              cases htr : typeOf [] 0 tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht; split at ht
                                  · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl; dsimp only [stepSound] at hsl
                                      rcases hsl with ⟨gL, locs1, hpresL, hevWL⟩
                                      cases vl with | b _ => cases hvl | u32 a =>
                                      have hlen1 := hpresL.1.symm.trans hlen
                                      have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := a) (by omega)
                                      rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                                      let locs2 := locs1.set t1 a
                                      have hlen2 : locs2.length = totalLocals := by dsimp [locs2]; omega
                                      have hlocs2 : locsMatchEnv mem env locs2 := by
                                        refine ⟨by dsimp [locs2]; rw [hset1Ne 0 (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresL).1, ?_⟩
                                        intro i v hv
                                        have hi : i < env.length := by cases Nat.lt_or_ge i env.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
                                        dsimp [locs2]; rw [hset1Ne (i + 1) (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresL).2 i v hv
                                      have hsr := ihr r tenv env (t1 + 1) .u32 wR stk locs2 hr htr hm hlocs2 hlen2 hel (by omega)
                                      rcases typeOf_sound r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                      · rw [hevr] at hsr; dsimp only [stepSound] at hsr
                                        rcases hsr with ⟨gR, locs3, hpresR, hevWR⟩
                                        cases vr with | b _ => cases hvr | u32 b =>
                                        have hlen3 := hpresR.1.symm.trans hlen2
                                        have ht1Locs3 : locs3[t1]? = some a := by rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                        have hstep : ∀ gas, max gL gR ≤ gas →
                                            evalInstrs mem gas (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .localGet t2, .i32LtU, .ifVoid [.unreachable], .localGet t1, .localGet t2, .i32Sub])) stk locs =
                                            if b ≤ a then WasmStep.ok ((a - b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
                                          intro gas hgas
                                          rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only
                                          rw [evalInstrs_cons]; simp only [evalInstr, valToI32, hset1Eq]
                                          rw [evalInstrs_append, hevWR gas (by omega)]
                                          exact evalInstrs_checkedSub_tail mem gas t1 t2 a b stk locs3 hvl hvr ht12 (by omega) ht1Locs3
                                        simp only [evalExprFull, hevl, hevr, evalBinOp]
                                        by_cases hle' : b ≤ a
                                        · have hble : Nat.ble b a = true := (nat_ble_true_iff _ _).mpr hle'
                                          simp only [hble, ↓reduceIte, portable_sub, stepSound, valToI32]
                                          refine ⟨max gL gR, locs3.set t2 b, ?_, fun gas hgas => by rw [hstep gas hgas, if_pos hle']⟩
                                          refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                          · intro i hi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                          · intro i hli hsi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli hsi]
                                        · have hble : Nat.ble b a = false := by cases h : Nat.ble b a; rfl; exact absurd ((nat_ble_true_iff _ _).mp h) hle'
                                          simp only [hble, Bool.false_eq_true, ↓reduceIte, stepSound]
                                          exact ⟨max gL gR, fun gas hgas => by rw [hstep gas hgas, if_neg hle']⟩
                                      · rw [htrapR] at hsr; dsimp only [stepSound] at hsr; rcases hsr with ⟨gR, hevWR⟩
                                        simp only [evalExprFull, hevl, htrapR, stepSound]
                                        exact ⟨max gL gR, fun gas hgas => by rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only; rw [evalInstrs_cons]; simp only [evalInstr, valToI32, hset1Eq]; rw [evalInstrs_append, hevWR gas (by omega)]⟩
                                    · rw [htrapL] at hsl; dsimp only [stepSound] at hsl; rcases hsl with ⟨gL, hevWL⟩
                                      simp only [evalExprFull, htrapL, stepSound]
                                      exact ⟨gL, fun gas hgas => by rw [evalInstrs_append, hevWL gas hgas]⟩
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
              simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_blt_true_iff] at hcheck
              split at hcheck
              · rename_i hguard; rcases hguard with ⟨ht1ge, ht12, ht2lt⟩
                cases hl : checkCert [] 0 env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert [] 0 env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf [] 0 tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht; split at ht
                            · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                              cases htr : typeOf [] 0 tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht; split at ht
                                  · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl; dsimp only [stepSound] at hsl
                                      rcases hsl with ⟨gL, locs1, hpresL, hevWL⟩
                                      cases vl with | b _ => cases hvl | u32 a =>
                                      have hlen1 := hpresL.1.symm.trans hlen
                                      have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := a) (by omega)
                                      rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                                      let locs2 := locs1.set t1 a
                                      have hlen2 : locs2.length = totalLocals := by dsimp [locs2]; omega
                                      have hlocs2 : locsMatchEnv mem env locs2 := by
                                        refine ⟨by dsimp [locs2]; rw [hset1Ne 0 (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresL).1, ?_⟩
                                        intro i v hv
                                        have hi : i < env.length := by cases Nat.lt_or_ge i env.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
                                        dsimp [locs2]; rw [hset1Ne (i + 1) (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresL).2 i v hv
                                      have hsr := ihr r tenv env (t1 + 1) .u32 wR stk locs2 hr htr hm hlocs2 hlen2 hel (by omega)
                                      rcases typeOf_sound r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                      · rw [hevr] at hsr; dsimp only [stepSound] at hsr
                                        rcases hsr with ⟨gR, locs3, hpresR, hevWR⟩
                                        cases vr with | b _ => cases hvr | u32 b =>
                                        have hlen3 := hpresR.1.symm.trans hlen2
                                        have ht1Locs3 : locs3[t1]? = some a := by rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                        have hstep : ∀ gas, max gL gR ≤ gas →
                                            evalInstrs mem gas (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .ifVoid [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]], .localGet t1, .localGet t2, .i32Mul])) stk locs =
                                            if a * b < u32Limit then WasmStep.ok ((a * b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
                                          intro gas hgas
                                          rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only
                                          rw [evalInstrs_cons]; simp only [evalInstr, valToI32, hset1Eq]
                                          rw [evalInstrs_append, hevWR gas (by omega)]
                                          exact evalInstrs_checkedMul_tail mem gas t1 t2 a b stk locs3 ht12 (by omega) ht1Locs3
                                        simp only [evalExprFull, hevl, hevr, evalBinOp, portable_mul]
                                        by_cases hmul : a * b < u32Limit
                                        · have hblt : Nat.blt (a * b) u32Limit = true := (nat_blt_true_iff _ _).mpr hmul
                                          simp only [hblt, ↓reduceIte, stepSound, valToI32]
                                          refine ⟨max gL gR, locs3.set t2 b, ?_, fun gas hgas => by rw [hstep gas hgas, if_pos hmul]⟩
                                          refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                          · intro i hi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                          · intro i hli hsi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli hsi]
                                        · have hblt : Nat.blt (a * b) u32Limit = false := by cases h : Nat.blt (a * b) u32Limit; rfl; exact absurd ((nat_blt_true_iff _ _).mp h) hmul
                                          simp only [hblt, Bool.false_eq_true, ↓reduceIte, stepSound]
                                          exact ⟨max gL gR, fun gas hgas => by rw [hstep gas hgas, if_neg hmul]⟩
                                      · rw [htrapR] at hsr; dsimp only [stepSound] at hsr; rcases hsr with ⟨gR, hevWR⟩
                                        simp only [evalExprFull, hevl, htrapR, stepSound]
                                        exact ⟨max gL gR, fun gas hgas => by rw [evalInstrs_append, hevWL gas (by omega)]; dsimp only; rw [evalInstrs_cons]; simp only [evalInstr, valToI32, hset1Eq]; rw [evalInstrs_append, hevWR gas (by omega)]⟩
                                    · rw [htrapL] at hsl; dsimp only [stepSound] at hsl; rcases hsl with ⟨gL, hevWL⟩
                                      simp only [evalExprFull, htrapL, stepSound]
                                      exact ⟨gL, fun gas hgas => by rw [evalInstrs_append, hevWL gas hgas]⟩
                                  · cases ht
                            · cases ht
              · cases hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cConstFold n =>
      simp only [checkCert, ite_false_eq_true, nat_blt_true_iff] at hcheck
      split at hcheck
      · rename_i hguard; rcases hguard with ⟨hc, hnlt⟩
        have hcl := evalExprFull_closed e hc mem env
        cases hev : evalExpr [] [] e with
        | val v =>
            rw [hev] at hcheck
            cases v with
            | u32 k =>
                simp only [nat_beq_true_iff] at hcheck; split at hcheck
                · rename_i hkn; subst hkn; injection hcheck with hw; subst hw
                  rw [hcl, hev]; simp only [stepSound, valToI32]
                  exact ⟨0, locs, localsPreserve_refl _ _ _ _, fun gas _ => by rw [evalInstrs_cons]; simp only [evalInstr, hnlt, ↓reduceIte, evalInstrs_nil]⟩
                · cases hcheck
            | b bv =>
                cases bv
                · simp only [Bool.false_eq_true, ↓reduceIte, nat_beq_true_iff] at hcheck
                  by_cases hbn : 0 = n
                  · simp only [hbn, ↓reduceIte] at hcheck; injection hcheck with hw; subst hw
                    rw [hcl, hev]; simp only [stepSound]
                    have hval : valToI32 (Val.b false) = n := by simpa [valToI32] using hbn
                    refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun gas _ => ?_⟩
                    rw [evalInstrs_cons]; simp only [evalInstr, hnlt, ↓reduceIte, evalInstrs_nil, hval]
                  · simp only [hbn, ↓reduceIte] at hcheck; cases hcheck
                · simp only [↓reduceIte, nat_beq_true_iff] at hcheck
                  by_cases hbn : 1 = n
                  · simp only [hbn, ↓reduceIte] at hcheck; injection hcheck with hw; subst hw
                    rw [hcl, hev]; simp only [stepSound]
                    have hval : valToI32 (Val.b true) = n := by simpa [valToI32] using hbn
                    refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun gas _ => ?_⟩
                    rw [evalInstrs_cons]; simp only [evalInstr, hnlt, ↓reduceIte, evalInstrs_nil, hval]
                  · simp only [hbn, ↓reduceIte] at hcheck; cases hcheck
        | trap => rw [hev] at hcheck; cases hcheck
        | stuck => rw [hev] at hcheck; cases hcheck
      · cases hcheck
  | cConstTrap =>
      simp only [checkCert] at hcheck
      split at hcheck
      · rename_i hc
        have hcl := evalExprFull_closed e hc mem env
        cases hev : evalExpr [] [] e with
        | trap =>
            rw [hev] at hcheck; injection hcheck with hw; subst hw
            rw [hcl, hev]; simp only [stepSound]
            exact ⟨0, fun gas _ => by rw [evalInstrs_cons]; simp [evalInstr]⟩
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
                  simp only [checkCert] at hcheck; split at hcheck
                  · rename_i hz; have hzeq : z = 0 := (nat_beq_true_iff _ _).mp hz; subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType] at ht
                    cases htl : typeOf [] 0 tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht; split at ht
                        · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl; cases vl with | b _ => cases hvl | u32 a =>
                            have halt : Nat.blt a u32Limit = true := (nat_blt_true_iff _ _).mpr hvl
                            simp only [evalExprFull, hevl, evalBinOp, Nat.add_zero, halt, ↓reduceIte]; exact hsl
                          · rw [htrapL] at hsl; simp only [evalExprFull, htrapL]; exact hsl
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
                  simp only [checkCert] at hcheck; split at hcheck
                  · rename_i hz; have hzeq : z = 0 := (nat_beq_true_iff _ _).mp hz; subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType, show Nat.blt 0 u32Limit = true from (nat_blt_true_iff _ _).mpr (by unfold u32Limit; omega), show srcTypeEq .u32 .u32 = true from rfl, ↓reduceIte] at ht
                    cases htr : typeOf [] 0 tenv r with
                    | none => rw [htr] at ht; cases ht
                    | some tr =>
                        rw [htr] at ht; dsimp only at ht; split at ht
                        · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                          have hsr := ih r tenv env scratchBase .u32 w stk locs hcheck htr hm hlocs hlen hel hls
                          rcases typeOf_sound r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                          · rw [hevr] at hsr; cases vr with | b _ => cases hvr | u32 b =>
                            have hblt : Nat.blt b u32Limit = true := (nat_blt_true_iff _ _).mpr hvr
                            simp only [evalExprFull, hevr, evalBinOp, Nat.zero_add, hblt, ↓reduceIte]; exact hsr
                          · rw [htrapR] at hsr; simp only [evalExprFull, htrapR]; exact hsr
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
                  simp only [checkCert] at hcheck; split at hcheck
                  · rename_i hz; have hzeq : z = 0 := (nat_beq_true_iff _ _).mp hz; subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType] at ht
                    cases htl : typeOf [] 0 tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht; split at ht
                        · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl; cases vl with | b _ => cases hvl | u32 a =>
                            have h0le : Nat.ble 0 a = true := (nat_ble_true_iff 0 a).mpr (Nat.zero_le a)
                            simp only [evalExprFull, hevl, evalBinOp, h0le, ↓reduceIte, portable_sub, Nat.sub_zero]; exact hsl
                          · rw [htrapL] at hsl; simp only [evalExprFull, htrapL]; exact hsl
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
              | constU32 z =>
                  simp only [checkCert] at hcheck; split at hcheck
                  · rename_i hz; have hzeq : z = 1 := (nat_beq_true_iff _ _).mp hz; subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType] at ht
                    cases htl : typeOf [] 0 tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht; split at ht
                        · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl; cases vl with | b _ => cases hvl | u32 a =>
                            have halt : Nat.blt a u32Limit = true := (nat_blt_true_iff _ _).mpr hvl
                            simp only [evalExprFull, hevl, evalBinOp, portable_mul, Nat.mul_one, halt, ↓reduceIte]; exact hsl
                          · rw [htrapL] at hsl; simp only [evalExprFull, htrapL]; exact hsl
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
              | constU32 z =>
                  simp only [checkCert] at hcheck; split at hcheck
                  · rename_i hz; have hzeq : z = 1 := (nat_beq_true_iff _ _).mp hz; subst hzeq
                    simp only [typeOf, binOpLhsType, binOpRetType, show Nat.blt 1 u32Limit = true from (nat_blt_true_iff _ _).mpr (by unfold u32Limit; omega), show srcTypeEq .u32 .u32 = true from rfl, ↓reduceIte] at ht
                    cases htr : typeOf [] 0 tenv r with
                    | none => rw [htr] at ht; cases ht
                    | some tr =>
                        rw [htr] at ht; dsimp only at ht; split at ht
                        · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                          have hsr := ih r tenv env scratchBase .u32 w stk locs hcheck htr hm hlocs hlen hel hls
                          rcases typeOf_sound r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                          · rw [hevr] at hsr; cases vr with | b _ => cases hvr | u32 b =>
                            have hblt : Nat.blt b u32Limit = true := (nat_blt_true_iff _ _).mpr hvr
                            simp only [evalExprFull, hevr, evalBinOp, portable_mul, Nat.one_mul, hblt, ↓reduceIte]; exact hsr
                          · rw [htrapR] at hsr; simp only [evalExprFull, htrapR]; exact hsr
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
                  cases htt : typeOf [] 0 tenv thn with
                  | none => rw [htt] at ht; cases ht
                  | some tt =>
                      rw [htt] at ht
                      cases hte : typeOf [] 0 tenv els with
                      | none => rw [hte] at ht; cases ht
                      | some te =>
                          rw [hte] at ht; dsimp only at ht; split at ht
                          · injection ht with htEq; subst htEq
                            simp only [evalExprFull]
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
                  cases htt : typeOf [] 0 tenv thn with
                  | none => rw [htt] at ht; cases ht
                  | some tt =>
                      rw [htt] at ht
                      cases hte : typeOf [] 0 tenv els with
                      | none => rw [hte] at ht; cases ht
                      | some te =>
                          rw [hte] at ht; dsimp only at ht; split at ht
                          · rename_i heq; have htte : tt = te := (srcTypeEq_iff _ _).mp heq; subst htte
                            injection ht with htEq; subst htEq
                            simp only [evalExprFull]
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
              cases hts : typeOf [] 0 tenv sub with
              | none => rw [hts] at ht; cases ht
              | some ts =>
                  rw [hts] at ht; cases ts with
                  | u32 => cases ht
                  | bool =>
                      have hss := ih sub tenv env scratchBase .bool w stk locs hcheck hts hm hlocs hlen hel hls
                      rcases typeOf_sound sub mem hmem tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrapS
                      · rw [hevs] at hss; cases vs with | u32 _ => cases hvs | b flag =>
                        cases flag <;> simp only [evalExprFull, hevs] <;> exact hss
                      · rw [htrapS] at hss; simp only [evalExprFull, htrapS]; exact hss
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
                      · cases hc : checkCert [] 0 env.length letLimit scratchBase totalLocals cond cS with
                        | none => rw [hc] at hcheck; cases hcheck
                        | some wC =>
                            rw [hc] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                            simp only [typeOf] at ht
                            cases htc : typeOf [] 0 tenv cond with
                            | none => rw [htc] at ht; cases ht
                            | some tc =>
                                rw [htc] at ht; cases tc with
                                | u32 => cases ht
                                | bool =>
                                    dsimp only at ht
                                    cases htv : listGet SrcType tenv idx with
                                    | none => rw [htv] at ht; cases ht
                                    | some tv =>
                                        rw [htv] at ht; cases tv with
                                        | u32 => cases ht
                                        | bool =>
                                            have hsc := ih cond tenv env scratchBase .bool wC stk locs hc htc hm hlocs hlen hel hls
                                            have htv' : tenv[idx]? = some .bool := by rwa [← listGet_eq]
                                            rcases hm.2 idx .bool htv' with ⟨vv, hvv, hvty⟩
                                            cases vv with | u32 _ => cases hvty | b bv =>
                                            rcases typeOf_sound cond mem hmem tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                                            · rw [hevc] at hsc; dsimp only [stepSound] at hsc
                                              rcases hsc with ⟨gC, locs1, hpresC, hevWC⟩
                                              cases vc with | u32 _ => cases hvc | b flag =>
                                              have hlocV : locs1[idx + 1]? = some (valToI32 (Val.b bv)) :=
                                                (locsMatchEnv_of_preserve hlocs hpresC).2 idx (Val.b bv) hvv
                                              have hstep : ∀ gas, gC ≤ gas →
                                                  evalInstrs mem gas (wC ++ [.localGet (idx + 1), .i32Or]) stk locs =
                                                  WasmStep.ok (valToI32 (Val.b (flag || bv)) :: stk) locs1 := by
                                                intro gas hgas
                                                rw [evalInstrs_append, hevWC gas hgas]; dsimp only
                                                rw [evalInstrs_cons]; simp only [evalInstr, hlocV]
                                                rw [evalInstrs_cons]; simp only [evalInstr, evalInstrs_nil]
                                                cases flag <;> cases bv <;> rfl
                                              cases flag with
                                              | true =>
                                                  simp only [evalExprFull, hevc, stepSound]
                                                  exact ⟨gC, locs1, hpresC, fun gas hgas => by simpa using hstep gas hgas⟩
                                              | false =>
                                                  simp only [evalExprFull, hevc, hvv, stepSound]
                                                  exact ⟨gC, locs1, hpresC, fun gas hgas => by simpa using hstep gas hgas⟩
                                            · rw [htrapC] at hsc; dsimp only [stepSound] at hsc
                                              rcases hsc with ⟨gC, hevWC⟩
                                              simp only [evalExprFull, htrapC, stepSound]
                                              exact ⟨gC, fun gas hgas => by rw [evalInstrs_append, hevWC gas hgas]⟩
                      · cases hcheck
                  | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cMemLen =>
      cases e with
      | memLen =>
          simp only [checkCert] at hcheck; injection hcheck with hw; subst hw
          simp only [evalExprFull, hmem.1, ↓reduceIte, stepSound, valToI32]
          refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun gas _ => ?_⟩
          rw [evalInstrs_cons]; simp only [evalInstr, hlocs.1, evalInstrs_nil]
      | _ => simp [checkCert] at hcheck
  | cLoadByte t1 cIdx ih =>
      cases e with
      | loadByte idxE =>
          simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_blt_true_iff] at hcheck
          split at hcheck
          · rename_i hguard; rcases hguard with ⟨ht1ge, ht1lt⟩
            cases hi : checkCert [] 0 env.length letLimit scratchBase totalLocals idxE cIdx with
            | none => rw [hi] at hcheck; cases hcheck
            | some wIdx =>
                rw [hi] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                simp only [typeOf] at ht
                cases hti : typeOf [] 0 tenv idxE with
                | none => rw [hti] at ht; cases ht
                | some ti =>
                    rw [hti] at ht; cases ti with
                    | bool => cases ht
                    | u32 =>
                        injection ht with htEq; subst htEq
                        have hsi := ih idxE tenv env scratchBase .u32 wIdx stk locs hi hti hm hlocs hlen hel hls
                        rcases typeOf_sound idxE mem hmem tenv env .u32 hti hm with ⟨vi, hevi, hvi⟩ | htrapI
                        · rw [hevi] at hsi; dsimp only [stepSound] at hsi
                          rcases hsi with ⟨gI, locs1, hpresI, hevW⟩
                          cases vi with | b _ => cases hvi | u32 idx =>
                          have hlen1 := hpresI.1.symm.trans hlen
                          have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := idx) (by omega)
                          rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                          have hloc0 : (locs1.set t1 idx)[0]? = some mem.length := by
                            rw [hset1Ne 0 (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresI).1
                          have hpre : ∀ gas, gI ≤ gas →
                              evalInstrs mem gas (wIdx ++ [.localSet t1, .localGet t1, .localGet 0, .i32GeU, .ifVoid [.unreachable], .localGet t1, .i32Load8U]) stk locs =
                              evalInstrs mem gas [.ifVoid [.unreachable], .localGet t1, .i32Load8U] (boolToNat (decide (idx ≥ mem.length)) :: stk) (locs1.set t1 idx) := by
                            intro gas hgas
                            rw [evalInstrs_append, hevW gas hgas]; dsimp only
                            rw [evalInstrs_cons]; simp only [evalInstr, valToI32, hset1Eq]
                            rw [evalInstrs_cons]; simp only [evalInstr, hset1At]
                            rw [evalInstrs_cons]; simp only [evalInstr, hloc0]
                            rw [evalInstrs_cons]; simp only [evalInstr]
                          by_cases hlt : idx < mem.length
                          · have hget : mem[idx]? = some mem[idx] := List.getElem?_eq_getElem hlt
                            have hb : mem[idx] < 256 := hmem.2 idx mem[idx] hget
                            have hnge : ¬(idx ≥ mem.length) := by omega
                            have hcond : boolToNat (decide (idx ≥ mem.length)) = 0 := by simp [hnge, boolToNat]
                            simp only [evalExprFull, hevi, hget, hb, ↓reduceIte, stepSound, valToI32]
                            refine ⟨gI, locs1.set t1 idx, ?_, fun gas hgas => ?_⟩
                            · refine ⟨by simp [hlen1, hlen], fun i hi' => by rw [hset1Ne i (by omega), hpresI.2.1 i hi'], fun i hli hsi' => by rw [hset1Ne i (by omega), hpresI.2.2 i hli hsi']⟩
                            · rw [hpre gas hgas, hcond]
                              rw [evalInstrs_cons]; simp only [evalInstr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                              rw [evalInstrs_cons]; simp only [evalInstr, hset1At]
                              rw [evalInstrs_cons]; simp only [evalInstr, hget, evalInstrs_nil]
                          · have hge : idx ≥ mem.length := by omega
                            have hget : mem[idx]? = none := List.getElem?_eq_none hge
                            have hcond : boolToNat (decide (idx ≥ mem.length)) = 1 := by simp [hge, boolToNat]
                            simp only [evalExprFull, hevi, hget, stepSound]
                            refine ⟨gI, fun gas hgas => ?_⟩
                            rw [hpre gas hgas, hcond]
                            rw [evalInstrs_cons]; simp only [evalInstr, show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
                            rw [evalInstrs_cons]; simp only [evalInstr]
                        · rw [htrapI] at hsi; dsimp only [stepSound] at hsi; rcases hsi with ⟨gI, hevW⟩
                          simp only [evalExprFull, htrapI, stepSound]
                          exact ⟨gI, fun gas hgas => by rw [evalInstrs_append, hevW gas hgas]⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cCall k cA ih =>
      cases e
      case call idx argE =>
        simp only [checkCert] at hcheck
        split at hcheck
        · rename_i hc
          simp [Nat.not_lt_zero] at hcheck
        · cases hcheck
      all_goals (try (simp only [checkCert] at hcheck; cases hcheck))
  | cForLoop tFuel cInit cFuel cCond cStep ihi ihf ihc ihs =>
      cases e with
      | forLoop initE fuelE condE stepE =>
          simp only [checkCert, ite_false_eq_true, nat_blt_true_iff, nat_ble_true_iff] at hcheck
          split at hcheck
          · rename_i hguard; rcases hguard with ⟨haccLt, haccTot, htfGe, htfLt⟩
            cases hi : checkCert [] 0 env.length letLimit scratchBase totalLocals initE cInit with
            | none => rw [hi] at hcheck; cases hcheck
            | some wInit =>
                rw [hi] at hcheck
                cases hf : checkCert [] 0 env.length letLimit scratchBase totalLocals fuelE cFuel with
                | none => rw [hf] at hcheck; cases hcheck
                | some wFuel =>
                    rw [hf] at hcheck
                    cases hc : checkCert [] 0 (env.length + 1) letLimit (tFuel + 1) totalLocals condE cCond with
                    | none => rw [hc] at hcheck; cases hcheck
                    | some wCond =>
                        rw [hc] at hcheck
                        cases hs : checkCert [] 0 (env.length + 1) letLimit (tFuel + 1) totalLocals stepE cStep with
                        | none => rw [hs] at hcheck; cases hcheck
                        | some wStep =>
                            rw [hs] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                            simp only [typeOf] at ht
                            cases hti : typeOf [] 0 tenv initE with
                            | none => rw [hti] at ht; cases ht
                            | some ti =>
                                rw [hti] at ht; cases ti with | bool => cases ht | u32 =>
                                cases htf : typeOf [] 0 tenv fuelE with
                                | none => rw [htf] at ht; cases ht
                                | some tf =>
                                    rw [htf] at ht; cases tf with | bool => cases ht | u32 =>
                                    dsimp only at ht; rw [listSnoc_eq] at ht
                                    cases htc : typeOf [] 0 (tenv ++ [.u32]) condE with
                                    | none => rw [htc] at ht; cases ht
                                    | some tc =>
                                        rw [htc] at ht; cases tc with | u32 => cases ht | bool =>
                                        cases hts : typeOf [] 0 (tenv ++ [.u32]) stepE with
                                        | none => rw [hts] at ht; cases ht
                                        | some ts =>
                                            rw [hts] at ht; cases ts with | bool => cases ht | u32 =>
                                            injection ht with htEq; subst htEq
                                            have hsi := ihi initE tenv env scratchBase .u32 wInit stk locs hi hti hm hlocs hlen hel hls
                                            rcases typeOf_sound initE mem hmem tenv env .u32 hti hm with ⟨vi, hevi, hvi⟩ | htrapI
                                            · rw [hevi] at hsi; dsimp only [stepSound] at hsi
                                              rcases hsi with ⟨gI, locs1, hpresI, hevWI⟩
                                              cases vi with | b _ => cases hvi | u32 acc0 =>
                                              have hlen1 := hpresI.1.symm.trans hlen
                                              have hlocs1 := locsMatchEnv_of_preserve hlocs hpresI
                                              have hsf := ihf fuelE tenv env scratchBase .u32 wFuel (acc0 :: stk) locs1 hf htf hm hlocs1 hlen1 hel hls
                                              rcases typeOf_sound fuelE mem hmem tenv env .u32 htf hm with ⟨vf, hevf, hvf⟩ | htrapF
                                              · rw [hevf] at hsf; dsimp only [stepSound] at hsf
                                                rcases hsf with ⟨gF, locs2, hpresF, hevWF⟩
                                                cases vf with | b _ => cases hvf | u32 fuel0 =>
                                                have hlen2 := hpresF.1.symm.trans hlen1
                                                have hsetF := setLocal_spec (locs := locs2) (idx := tFuel) (v := fuel0) (by omega)
                                                rcases hsetF with ⟨hsetFEq, hsetFLen, hsetFAt, hsetFNe⟩
                                                let locs3 := locs2.set tFuel fuel0
                                                have hsetA := setLocal_spec (locs := locs3) (idx := env.length + 1) (v := acc0) (by dsimp [locs3]; omega)
                                                rcases hsetA with ⟨hsetAEq, hsetALen, hsetAAt, hsetANe⟩
                                                let locs4 := locs3.set (env.length + 1) acc0
                                                have hlen4 : locs4.length = totalLocals := by dsimp [locs4, locs3]; rw [hsetALen, hsetFLen, hlen2]
                                                have htf4 : locs4[tFuel]? = some fuel0 := by dsimp [locs4]; rw [hsetANe tFuel (by omega)]; exact hsetFAt
                                                have hpres02 := localsPreserve_trans hpresI hpresF
                                                have hlm4 : locsMatchEnv mem (env ++ [.u32 acc0]) locs4 := by
                                                  refine ⟨by dsimp [locs4, locs3]; rw [hsetANe 0 (by omega), hsetFNe 0 (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpres02).1, ?_⟩
                                                  intro i v hv
                                                  by_cases hlti : i < env.length
                                                  · rw [List.getElem?_append_left hlti] at hv
                                                    dsimp [locs4, locs3]; rw [hsetANe (i + 1) (by omega), hsetFNe (i + 1) (by omega)]
                                                    exact (locsMatchEnv_of_preserve hlocs hpres02).2 i v hv
                                                  · have hge : env.length ≤ i := Nat.le_of_not_lt hlti
                                                    rw [List.getElem?_append_right hge] at hv
                                                    have h0 : i - env.length = 0 := by cases hk : i - env.length with | zero => rfl | succ k => simp [hk] at hv
                                                    have hieq : i = env.length := by omega
                                                    simp [h0] at hv; subst hv; rw [hieq]; exact hsetAAt
                                                have hpres04 : localsPreserve env.length letLimit scratchBase locs locs4 := by
                                                  refine ⟨by omega, ?_, ?_⟩
                                                  · intro i hi'; dsimp [locs4, locs3]; rw [hsetANe i (by omega), hsetFNe i (by omega), ← hpres02.2.1 i hi']
                                                  · intro i hli hsi'; dsimp [locs4, locs3]; rw [hsetANe i (by omega), hsetFNe i (by omega), ← hpres02.2.2 i hli hsi']
                                                have hCondAll : ∀ (a : Nat) (l : List Nat), a < u32Limit → locsMatchEnv mem (env ++ [.u32 a]) l → l.length = totalLocals →
                                                    stepSound mem (env.length + 1) letLimit (tFuel + 1) wCond stk l (evalExprFull mem (env ++ [.u32 a]) condE) := by
                                                  intro a l ha hlmL hlenL
                                                  have hc' : checkCert [] 0 (env ++ [Val.u32 a]).length letLimit (tFuel + 1) totalLocals condE cCond = some wCond := by simpa using hc
                                                  have := ihc condE (tenv ++ [.u32]) (env ++ [.u32 a]) (tFuel + 1) .bool wCond stk l hc' htc (envMatches_append (t := .u32) (v := .u32 a) hm ha) hlmL hlenL (by simp; omega) (by omega)
                                                  simpa using this
                                                have hStepAll : ∀ (a : Nat) (l : List Nat), a < u32Limit → locsMatchEnv mem (env ++ [.u32 a]) l → l.length = totalLocals →
                                                    stepSound mem (env.length + 1) letLimit (tFuel + 1) wStep stk l (evalExprFull mem (env ++ [.u32 a]) stepE) := by
                                                  intro a l ha hlmL hlenL
                                                  have hs' : checkCert [] 0 (env ++ [Val.u32 a]).length letLimit (tFuel + 1) totalLocals stepE cStep = some wStep := by simpa using hs
                                                  have := ihs stepE (tenv ++ [.u32]) (env ++ [.u32 a]) (tFuel + 1) .u32 wStep stk l hs' hts (envMatches_append (t := .u32) (v := .u32 a) hm ha) hlmL hlenL (by simp; omega) (by omega)
                                                  simpa using this
                                                have hCondTy : ∀ a, a < u32Limit → (∃ b, evalExprFull mem (env ++ [.u32 a]) condE = .val (.b b)) ∨ evalExprFull mem (env ++ [.u32 a]) condE = .trap := by
                                                  intro a ha
                                                  rcases typeOf_sound condE mem hmem (tenv ++ [.u32]) (env ++ [.u32 a]) .bool htc (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vc, hevc, hvc⟩ | htr
                                                  · cases vc with | u32 _ => cases hvc | b fl => left; exact ⟨fl, hevc⟩
                                                  · right; exact htr
                                                have hStepTy : ∀ a, a < u32Limit → (∃ a', evalExprFull mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨ evalExprFull mem (env ++ [.u32 a]) stepE = .trap := by
                                                  intro a ha
                                                  rcases typeOf_sound stepE mem hmem (tenv ++ [.u32]) (env ++ [.u32 a]) .u32 hts (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vs, hevs, hvs⟩ | htr
                                                  · cases vs with | b _ => cases hvs | u32 a' => left; exact ⟨a', hevs, hvs⟩
                                                  · right; exact htr
                                                have hLoop := evalLoop_wasm_sound mem env letLimit scratchBase tFuel totalLocals condE stepE wCond wStep stk haccLt hls htfGe htfLt hCondAll hStepAll hCondTy hStepTy fuel0 acc0 locs4 hvf hvi hlm4 hlen4 htf4
                                                let loopBody :=
                                                  [.localGet tFuel, .i32Eqz, .brIf 1] ++ wCond ++
                                                  [.i32Eqz, .brIf 1] ++ wStep ++
                                                  [.localSet (env.length + 1), .localGet tFuel, .i32Const 1, .i32Sub, .localSet tFuel, .br 0]
                                                have hpre : ∀ gas, max gI gF ≤ gas →
                                                    evalInstrs mem gas (wInit ++ (wFuel ++ [.localSet tFuel, .localSet (env.length + 1), .blockVoid [.loopVoid loopBody], .localGet (env.length + 1)])) stk locs =
                                                    evalInstrs mem gas [.blockVoid [.loopVoid loopBody], .localGet (env.length + 1)] stk locs4 := by
                                                  intro gas hgas
                                                  rw [evalInstrs_append, hevWI gas (by omega)]; dsimp only [valToI32]
                                                  rw [evalInstrs_append, hevWF gas (by omega)]; dsimp only [valToI32]
                                                  rw [evalInstrs_cons]; simp only [evalInstr, hsetFEq]
                                                  dsimp only [locs3, locs4] at hsetAEq ⊢
                                                  rw [evalInstrs_cons]; simp only [evalInstr, hsetAEq]
                                                simp only [evalExprFull, hevi, hevf]
                                                cases hres : evalLoop fuel0 acc0
                                                    (fun a => evalExprFull mem (env ++ [.u32 a]) condE)
                                                    (fun a => evalExprFull mem (env ++ [.u32 a]) stepE) with
                                                | val rv =>
                                                    rw [hres] at hLoop
                                                    cases rv with
                                                    | b _ => exact False.elim hLoop
                                                    | u32 res =>
                                                        rcases hLoop with ⟨gL, locs5, hpresL, hresAt, hevL⟩
                                                        simp only [stepSound, valToI32]
                                                        refine ⟨max (max gI gF) gL, locs5, localsPreserve_trans hpres04 hpresL, fun gas hgas => ?_⟩
                                                        have hpre' := hpre gas (by omega)
                                                        simp only [loopBody, List.append_assoc, List.cons_append, List.nil_append] at hpre' hevL ⊢
                                                        rw [hpre']
                                                        rw [evalInstrs_cons]; simp only [evalInstr]
                                                        rw [evalInstrs_cons, hevL gas (by omega)]; dsimp only
                                                        rw [evalInstrs_cons]; simp only [evalInstr, hresAt, evalInstrs_nil]
                                                | trap =>
                                                    rw [hres] at hLoop
                                                    rcases hLoop with ⟨gL, hevL⟩
                                                    simp only [stepSound]
                                                    refine ⟨max (max gI gF) gL, fun gas hgas => ?_⟩
                                                    have hpre' := hpre gas (by omega)
                                                    simp only [loopBody, List.append_assoc, List.cons_append, List.nil_append] at hpre' hevL ⊢
                                                    rw [hpre']
                                                    rw [evalInstrs_cons]; simp only [evalInstr]
                                                    rw [evalInstrs_cons, hevL gas (by omega)]
                                                | stuck => rw [hres] at hLoop; exact hLoop
                                              · rw [htrapF] at hsf; dsimp only [stepSound] at hsf; rcases hsf with ⟨gF, hevWF⟩
                                                simp only [evalExprFull, hevi, htrapF, stepSound]
                                                exact ⟨max gI gF, fun gas hgas => by rw [evalInstrs_append, hevWI gas (by omega)]; dsimp only [valToI32]; rw [evalInstrs_append, hevWF gas (by omega)]⟩
                                            · rw [htrapI] at hsi; dsimp only [stepSound] at hsi; rcases hsi with ⟨gI, hevWI⟩
                                              simp only [evalExprFull, htrapI, stepSound]
                                              exact ⟨gI, fun gas hgas => by rw [evalInstrs_append, hevWI gas hgas]⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck

/-- Main Soundness Theorem over the LexLean-generated Step 2.2 checker (linear memory + bounded loops): -/
theorem checkModule_sound
    (src : SrcFunc) (m : WasmModule) (cert : Cert) (mem : List Nat) (args : List Val)
    (hcheck : checkModule src m cert = true)
    (hmem : validMem mem)
    (hargs : envMatches src.paramTypes args) :
    ∃ minGas, ∀ gas, minGas ≤ gas →
      evalModule gas m mem (args.map valToI32) = outcomeToWasm (evalFuncFull src mem args) := by
  unfold checkModule at hcheck
  dsimp only at hcheck
  simp only [listLen_eq, ite_false_eq_true, nat_beq_true_iff, nat_blt_true_iff] at hcheck
  rcases hcheck with ⟨⟨hnp, _, hreq⟩, hcheck⟩
  have hle : 1 + src.paramTypes.length + maxLetDepth src.body ≤ 1 + m.numParams + m.numExtraLocals := by
    rw [hreq]; exact letLimit_le_requiredTotalLocals _ _
  cases ht : typeOf [] 0 src.paramTypes src.body with
  | none => rw [ht] at hcheck; cases hcheck
  | some rt =>
      rw [ht] at hcheck; dsimp only at hcheck
      simp only [ite_false_eq_true] at hcheck
      rcases hcheck with ⟨_, hcheck⟩
      cases hc : checkCert [] 0 src.paramTypes.length (1 + src.paramTypes.length + maxLetDepth src.body)
          (1 + src.paramTypes.length + maxLetDepth src.body) (1 + m.numParams + m.numExtraLocals)
          src.body cert with
      | none => rw [hc] at hcheck; cases hcheck
      | some wS =>
          rw [hc] at hcheck; dsimp only at hcheck
          have hbodyEq : m.body = wS := instrsEqFuel_eq 100000 m.body wS hcheck
          have hlenArgs : args.length = src.paramTypes.length := hargs.1.symm
          have hlenMap : (args.map valToI32).length = m.numParams := by simp [hlenArgs, hnp]
          let initLocs := mem.length :: args.map valToI32 ++ List.replicate m.numExtraLocals 0
          have hlocs : locsMatchEnv mem args initLocs := by
            refine ⟨rfl, ?_⟩
            intro i v hv
            have hi : i < args.length := by cases Nat.lt_or_ge i args.length with | inl h => exact h | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
            have hlt : i < (args.map valToI32).length := by simp [hi]
            dsimp [initLocs]; rw [List.getElem?_append_left hlt, List.getElem?_map, hv]; rfl
          have hinitLen : initLocs.length = 1 + m.numParams + m.numExtraLocals := by simp [initLocs, hlenArgs, hnp]; omega
          have hc' : checkCert [] 0 args.length (1 + src.paramTypes.length + maxLetDepth src.body)
              (1 + src.paramTypes.length + maxLetDepth src.body) (1 + m.numParams + m.numExtraLocals)
              src.body cert = some wS := by simpa [hlenArgs] using hc
          have hsound := checkCert_sound mem hmem src.body cert src.paramTypes args
            (1 + src.paramTypes.length + maxLetDepth src.body)
            (1 + src.paramTypes.length + maxLetDepth src.body)
            (1 + m.numParams + m.numExtraLocals)
            rt wS [] initLocs hc' ht hargs hlocs hinitLen (by omega) (Nat.le_refl _) hle
          cases hev : evalExprFull mem args src.body with
          | val v =>
              rw [hev] at hsound; dsimp only [stepSound] at hsound
              rcases hsound with ⟨minGas, locs', _, hevW⟩
              refine ⟨minGas, fun gas hgas => ?_⟩
              unfold evalModule evalFuncFull
              simp only [hlenMap, beq_self_eq_true, ↓reduceIte, hbodyEq, hev]
              dsimp only [initLocs] at hevW
              rw [hevW gas hgas]; rfl
          | trap =>
              rw [hev] at hsound; dsimp only [stepSound] at hsound
              rcases hsound with ⟨minGas, hevW⟩
              refine ⟨minGas, fun gas hgas => ?_⟩
              unfold evalModule evalFuncFull
              simp only [hlenMap, beq_self_eq_true, ↓reduceIte, hbodyEq, hev]
              dsimp only [initLocs] at hevW
              rw [hevW gas hgas]; rfl
          | stuck => rw [hev] at hsound; exact False.elim hsound

end OneCheckerWasm.GenV23

#print axioms OneCheckerWasm.GenV23.checkModule_sound
#print axioms OneCheckerWasm.GenV23.decodeModule_encodeModule
