import OneCheckerWasm.WasmCheckerV23

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.ProgV23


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


/-! ## Environment-parameterized Source Semantics (structural on SrcExpr) -/

abbrev SrcCalleeEnv := List (Val → Outcome)

def evalExprE (senv : SrcCalleeEnv) (mem : List Nat) (env : List Val) : SrcExpr → Outcome
  | .constU32 n => .val (.u32 n)
  | .constBool b => .val (.b b)
  | .var idx => match env[idx]? with | some v => .val v | none => .stuck
  | .letE rhs body =>
      match evalExprE senv mem env rhs with
      | .val v => evalExprE senv mem (env ++ [v]) body
      | .trap => .trap
      | .stuck => .stuck
  | .ifE cond thn els =>
      match evalExprE senv mem env cond with
      | .val (.b true) => evalExprE senv mem env thn
      | .val (.b false) => evalExprE senv mem env els
      | .val (.u32 _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .notE sub =>
      match evalExprE senv mem env sub with
      | .val (.b flag) => .val (.b (!flag))
      | .val (.u32 _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .binE op l r =>
      match evalExprE senv mem env l with
      | .val v1 =>
          match evalExprE senv mem env r with
          | .val v2 => evalBinOp op v1 v2
          | .trap => .trap
          | .stuck => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .memLen =>
      if mem.length < u32Limit then .val (.u32 mem.length) else .trap
  | .loadByte idxE =>
      match evalExprE senv mem env idxE with
      | .val (.u32 idx) =>
          match mem[idx]? with
          | some b => if b < 256 then .val (.u32 b) else .stuck
          | none => .trap
      | .val (.b _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .forLoop initE fuelE condE stepE =>
      match evalExprE senv mem env initE with
      | .val (.u32 acc0) =>
          match evalExprE senv mem env fuelE with
          | .val (.u32 fuel0) =>
              evalLoop fuel0 acc0
                (fun a => evalExprE senv mem (env ++ [.u32 a]) condE)
                (fun a => evalExprE senv mem (env ++ [.u32 a]) stepE)
          | .val (.b _) => .stuck
          | .trap => .trap
          | .stuck => .stuck
      | .val (.b _) => .stuck
      | .trap => .trap
      | .stuck => .stuck
  | .call calleeIdx argE =>
      match evalExprE senv mem env argE with
      | .val v =>
          match senv[calleeIdx]? with
          | some fn => fn v
          | none => .stuck
      | .trap => .trap
      | .stuck => .stuck

def buildSrcEnvAux (mem : List Nat) (acc : SrcCalleeEnv) : List SrcFunc → SrcCalleeEnv
  | [] => acc
  | f :: rest =>
      let fn : Val → Outcome := fun v => evalExprE acc mem [v] f.body
      buildSrcEnvAux mem (acc ++ [fn]) rest

def buildSrcEnv (mem : List Nat) (helpers : List SrcFunc) : SrcCalleeEnv :=
  buildSrcEnvAux mem [] helpers

def evalProgramSrc (src : SrcModule) (mem : List Nat) (args : List Val) : Outcome :=
  evalExprE (buildSrcEnv mem src.helpers) mem args src.entry.body

theorem evalExprE_closed (senv : SrcCalleeEnv) (e : SrcExpr) (hc : isClosed e = true) (mem : List Nat) (env : List Val) :
    evalExprE senv mem env e = evalExpr [] [] e := by
  induction e with
  | constU32 n => rfl
  | constBool b => rfl
  | var _ => simp [isClosed] at hc
  | letE _ _ _ _ => simp [isClosed] at hc
  | ifE c t f ihc iht ihf =>
      simp only [isClosed] at hc
      split at hc
      · split at hc
        · simp only [evalExprE, evalExpr, ihc ‹_›]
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
      simp only [evalExprE, evalExpr, ih hc]
      cases evalExpr [] [] s with
      | val v => cases v with | b flag => cases flag <;> rfl | u32 _ => rfl
      | trap => rfl
      | stuck => rfl
  | binE op l r ihl ihr =>
      simp only [isClosed] at hc
      split at hc
      · simp only [evalExprE, evalExpr, ihl ‹_›, ihr hc]; cases evalExpr [] [] l <;> rfl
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


/-! ## Callee typing invariant and general typeOf_sound_env -/

def srcCalleeTyped (callees : List SrcFunc) (selfIdx : Nat) (senv : SrcCalleeEnv) : Prop :=
  ∀ (i : Nat) (f : SrcFunc) (pt : SrcType),
    i < selfIdx → callees[i]? = some f → f.paramTypes = [pt] →
    ∃ sfn, senv[i]? = some sfn ∧
      ∀ v, valHasType v pt →
        (∃ r, sfn v = .val r ∧ valHasType r f.retType) ∨ sfn v = .trap

theorem typeOf_sound_env (callees : List SrcFunc) (selfIdx : Nat) (senv : SrcCalleeEnv)
    (hsenv : srcCalleeTyped callees selfIdx senv)
    (e : SrcExpr) (mem : List Nat) (hmem : validMem mem)
    (tenv : List SrcType) (env : List Val) (t : SrcType)
    (ht : typeOf callees selfIdx tenv e = some t) (hm : envMatches tenv env) :
    (∃ v, evalExprE senv mem env e = .val v ∧ valHasType v t) ∨ evalExprE senv mem env e = .trap := by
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
      left; exact ⟨v, by simp [evalExprE, hv], hvt⟩
  | letE rhs body ihr ihb =>
      simp only [typeOf] at ht
      cases htr : typeOf callees selfIdx tenv rhs with
      | none => rw [htr] at ht; cases ht
      | some tr =>
          rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
          rcases ihr tenv env tr htr hm with ⟨vr, hevr, hvr⟩ | htrap
          · rcases ihb (tenv ++ [tr]) (env ++ [vr]) t ht (envMatches_append hm hvr) with ⟨vb, hevb, hvb⟩ | htrapB
            · left; exact ⟨vb, by simp [evalExprE, hevr, hevb], hvb⟩
            · right; simp [evalExprE, hevr, htrapB]
          · right; simp [evalExprE, htrap]
  | ifE cond thn els ihc iht ihe =>
      simp only [typeOf] at ht
      cases htc : typeOf callees selfIdx tenv cond with
      | none => rw [htc] at ht; cases ht
      | some tc =>
          rw [htc] at ht
          cases tc with
          | u32 => cases ht
          | bool =>
              cases htt : typeOf callees selfIdx tenv thn with
              | none => rw [htt] at ht; cases ht
              | some tt =>
                  rw [htt] at ht
                  cases hte : typeOf callees selfIdx tenv els with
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
                                  · left; exact ⟨vt, by simp [evalExprE, hevc, hevt], hvt⟩
                                  · right; simp [evalExprE, hevc, htrapT]
                              | false =>
                                  rcases ihe tenv env tt hte hm with ⟨ve, heve, hve⟩ | htrapE
                                  · left; exact ⟨ve, by simp [evalExprE, hevc, heve], hve⟩
                                  · right; simp [evalExprE, hevc, htrapE]
                        · right; simp [evalExprE, htrapC]
                      · cases ht
  | notE sub ih =>
      simp only [typeOf] at ht
      cases hts : typeOf callees selfIdx tenv sub with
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
                | b flag => left; exact ⟨.b (!flag), by simp [evalExprE, hevs], trivial⟩
              · right; simp [evalExprE, htrap]
  | binE op l r ihl ihr =>
      simp only [typeOf] at ht
      cases htl : typeOf callees selfIdx tenv l with
      | none => rw [htl] at ht; cases ht
      | some tl =>
          rw [htl] at ht; dsimp only at ht
          split at ht
          · rename_i hleq
            have htlEq : tl = binOpLhsType op := (srcTypeEq_iff _ _).mp hleq
            subst htlEq
            cases htr : typeOf callees selfIdx tenv r with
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
                      · left; exact ⟨vr', by simp [evalExprE, hevl, hevr, hev'], hvr'⟩
                      · right; simp [evalExprE, hevl, hevr, htrapB]
                    · right; simp [evalExprE, hevl, htrapR]
                  · right; simp [evalExprE, htrapL]
                · cases ht
          · cases ht
  | memLen =>
      simp only [typeOf] at ht; injection ht with ht; subst ht
      left; exact ⟨.u32 mem.length, by simp [evalExprE, hmem.1], hmem.1⟩
  | loadByte idxE ih =>
      simp only [typeOf] at ht
      cases hti : typeOf callees selfIdx tenv idxE with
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
                    | none => right; simp [evalExprE, hevi, hget]
                    | some b =>
                        have hb : b < 256 := hmem.2 idx b hget
                        left
                        refine ⟨.u32 b, by simp [evalExprE, hevi, hget, hb], ?_⟩
                        unfold valHasType u32Limit; omega
              · right; simp [evalExprE, htrapI]
  | call calleeIdx argE iha =>
      simp only [typeOf, listGet_eq] at ht
      split at ht
      · rename_i callee hif
        split at hif
        · rename_i hlt
          have hlt' : calleeIdx < selfIdx := (nat_blt_true_iff _ _).mp hlt
          cases hp : callee.paramTypes with
          | nil => rw [hp] at ht; cases ht
          | cons pt prest =>
              rw [hp] at ht; dsimp only at ht
              cases prest with
              | cons _ _ => cases ht
              | nil =>
                  dsimp only at ht
                  cases hta : typeOf callees selfIdx tenv argE with
                  | none => rw [hta] at ht; cases ht
                  | some ta =>
                      rw [hta] at ht; dsimp only at ht
                      split at ht
                      · rename_i hteq
                        have htaEq : ta = pt := (srcTypeEq_iff _ _).mp hteq
                        subst htaEq
                        injection ht with ht; subst ht
                        rcases hsenv calleeIdx callee ta hlt' hif hp with ⟨sfn, hsfn, hstyp⟩
                        rcases iha tenv env ta hta hm with ⟨va, heva, hva⟩ | htrapA
                        · rcases hstyp va hva with ⟨vr, hevr, hvr⟩ | htrapC
                          · left; exact ⟨vr, by simp [evalExprE, heva, hsfn, hevr], hvr⟩
                          · right; simp [evalExprE, heva, hsfn, htrapC]
                        · right; simp [evalExprE, htrapA]
                      · cases ht
        · cases hif
      · cases ht
  | forLoop initE fuelE condE stepE ihi ihf ihc ihs =>
      simp only [typeOf] at ht
      cases hti : typeOf callees selfIdx tenv initE with
      | none => rw [hti] at ht; cases ht
      | some ti =>
          rw [hti] at ht; cases ti with
          | bool => cases ht
          | u32 =>
              cases htf : typeOf callees selfIdx tenv fuelE with
              | none => rw [htf] at ht; cases ht
              | some tf =>
                  rw [htf] at ht; cases tf with
                  | bool => cases ht
                  | u32 =>
                      dsimp only at ht; rw [listSnoc_eq] at ht
                      cases htc : typeOf callees selfIdx (tenv ++ [.u32]) condE with
                      | none => rw [htc] at ht; cases ht
                      | some tc =>
                          rw [htc] at ht; cases tc with
                          | u32 => cases ht
                          | bool =>
                              cases hts : typeOf callees selfIdx (tenv ++ [.u32]) stepE with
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
                                                  have hcFn : ∀ a, a < u32Limit → (∃ b, evalExprE senv mem (env ++ [.u32 a]) condE = .val (.b b)) ∨ evalExprE senv mem (env ++ [.u32 a]) condE = .trap := by
                                                    intro a ha
                                                    rcases ihc (tenv ++ [.u32]) (env ++ [.u32 a]) .bool htc (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vc, hevc, hvc⟩ | htr
                                                    · cases vc with | u32 _ => cases hvc | b flag => left; exact ⟨flag, hevc⟩
                                                    · right; exact htr
                                                  have hsFn : ∀ a, a < u32Limit → (∃ a', evalExprE senv mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨ evalExprE senv mem (env ++ [.u32 a]) stepE = .trap := by
                                                    intro a ha
                                                    rcases ihs (tenv ++ [.u32]) (env ++ [.u32 a]) .u32 hts (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vs, hevs, hvs⟩ | htr
                                                    · cases vs with | b _ => cases hvs | u32 a' => left; exact ⟨a', hevs, hvs⟩
                                                    · right; exact htr
                                                  rcases evalLoop_sound fuel0 acc0 _ _ hvi hcFn hsFn with ⟨res, hevL, hres⟩ | htrapL
                                                  · left; exact ⟨.u32 res, by simp [evalExprE, hevi, hevf, hevL], hres⟩
                                                  · right; simp [evalExprE, hevi, hevf, htrapL]
                                            · right; simp [evalExprE, hevi, htrapF]
                                      · right; simp [evalExprE, htrapI]


/-! ## Environment-parameterized & Fuel-based WebAssembly Semantics -/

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

abbrev WasmCalleeEnv := List (Nat → Nat → WasmOutcome)

mutual
def evalInstrE (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) : Instr → List Nat → List Nat → WasmStep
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
      if c != 0 then evalInstrsE wenv mem gas thn stk locs else evalInstrsE wenv mem gas els stk locs
  | .ifVoid thn, c :: stk, locs =>
      if c != 0 then evalInstrsE wenv mem gas thn stk locs else .ok stk locs
  | .i32Load8U, addr :: stk, locs =>
      match mem[addr]? with
      | some b => .ok (b :: stk) locs
      | none => .trap
  | .blockVoid b, stk, locs =>
      match evalInstrsE wenv mem gas b stk locs with
      | .ok s l => .ok s l
      | .br 0 s l => .ok s l
      | .br (d + 1) s l => .br d s l
      | .trap => .trap
      | .stuck => .stuck
  | .loopVoid b, stk, locs =>
      match gas with
      | 0 => .stuck
      | g + 1 =>
          match evalInstrsE wenv mem g b stk locs with
          | .ok s l => .ok s l
          | .br 0 s l => evalInstrE wenv mem g (.loopVoid b) s l
          | .br (d + 1) s l => .br d s l
          | .trap => .trap
          | .stuck => .stuck
  | .br d, stk, locs => .br d stk locs
  | .brIf d, c :: stk, locs =>
      if c != 0 then .br d stk locs else .ok stk locs
  | .call idx, arg :: mlen :: stk, locs =>
      match wenv[idx]? with
      | some fn =>
          match fn mlen arg with
          | .val r => .ok (r :: stk) locs
          | .trap => .trap
          | .stuck => .stuck
      | none => .stuck
  | _, _, _ => .stuck
termination_by i _ _ => (gas, sizeOf i)

def evalInstrsE (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) : List Instr → List Nat → List Nat → WasmStep
  | [], stk, locs => .ok stk locs
  | i :: rest, stk, locs =>
      match evalInstrE wenv mem gas i stk locs with
      | .ok stk' locs' => evalInstrsE wenv mem gas rest stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck
termination_by is _ _ => (gas, sizeOf is)
end

theorem evalInstrsE_nil (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (stk locs : List Nat) :
    evalInstrsE wenv mem gas [] stk locs = .ok stk locs := by simp [evalInstrsE]

theorem evalInstrsE_cons (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (i : Instr) (rest : List Instr) (stk locs : List Nat) :
    evalInstrsE wenv mem gas (i :: rest) stk locs =
      match evalInstrE wenv mem gas i stk locs with
      | .ok stk' locs' => evalInstrsE wenv mem gas rest stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck := by
  simp [evalInstrsE]

theorem evalInstrsE_append (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (is1 is2 : List Instr) (stk locs : List Nat) :
    evalInstrsE wenv mem gas (is1 ++ is2) stk locs =
      match evalInstrsE wenv mem gas is1 stk locs with
      | .ok stk' locs' => evalInstrsE wenv mem gas is2 stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck := by
  induction is1 generalizing stk locs with
  | nil => simp [evalInstrsE_nil]
  | cons i rest ih =>
      simp only [List.cons_append, evalInstrsE_cons]
      cases evalInstrE wenv mem gas i stk locs with
      | ok stk' locs' => exact ih stk' locs'
      | br d stk' locs' => rfl
      | trap => rfl
      | stuck => rfl

/-- Concrete fuel-based WebAssembly semantics for multi-function modules (structural on callFuel). -/
def evalInstrsC (helpers : List WasmFunc) (mem : List Nat) :
    Nat → Nat → List Instr → List Nat → List Nat → WasmStep
  | 0, gas, is, stk, locs => evalInstrsE [] mem gas is stk locs
  | c + 1, gas, is, stk, locs =>
      let wenv : WasmCalleeEnv := helpers.map fun wf mlen arg =>
        if wf.numParams == 1 then
          match evalInstrsC helpers mem c gas wf.body [] (mlen :: arg :: List.replicate wf.numExtraLocals 0) with
          | .ok [r] _ => .val r
          | .trap => .trap
          | _ => .stuck
        else .stuck
      evalInstrsE wenv mem gas is stk locs

def wasmCalleeAt (helpers : List WasmFunc) (mem : List Nat) (callFuel gas : Nat) (wf : WasmFunc) :
    Nat → Nat → WasmOutcome :=
  fun mlen arg =>
    if wf.numParams == 1 then
      match evalInstrsC helpers mem callFuel gas wf.body [] (mlen :: arg :: List.replicate wf.numExtraLocals 0) with
      | .ok [r] _ => .val r
      | .trap => .trap
      | _ => .stuck
    else .stuck

theorem evalInstrsC_zero (helpers : List WasmFunc) (mem : List Nat) (gas : Nat)
    (is : List Instr) (stk locs : List Nat) :
    evalInstrsC helpers mem 0 gas is stk locs = evalInstrsE [] mem gas is stk locs := rfl

theorem evalInstrsC_succ (helpers : List WasmFunc) (mem : List Nat) (c gas : Nat)
    (is : List Instr) (stk locs : List Nat) :
    evalInstrsC helpers mem (c + 1) gas is stk locs =
      evalInstrsE (helpers.map (wasmCalleeAt helpers mem c gas)) mem gas is stk locs := rfl

def evalProgramWasm (callFuel gas : Nat) (m : WasmModule) (mem : List Nat) (args : List Nat) : WasmOutcome :=
  if args.length == m.numParams then
    let locs := mem.length :: args ++ List.replicate m.numExtraLocals 0
    match evalInstrsC m.helpers mem callFuel gas m.body [] locs with
    | .ok [res] _ => .val res
    | .trap => .trap
    | _ => .stuck
  else .stuck

/-- Agreement between source callee environment and a fixed WebAssembly callee environment up to selfIdx. -/
def calleeAgreeFixed (callees : List SrcFunc) (selfIdx : Nat) (mem : List Nat)
    (senv : SrcCalleeEnv) (wenv : WasmCalleeEnv) : Prop :=
  ∀ (i : Nat) (f : SrcFunc) (pt : SrcType),
    i < selfIdx → callees[i]? = some f → f.paramTypes = [pt] →
    ∀ sfn, senv[i]? = some sfn →
    ∀ v, valHasType v pt →
      ∃ wfn, wenv[i]? = some wfn ∧ wfn mem.length (valToI32 v) = outcomeToWasm (sfn v)

theorem uniform_nat_bound {N : Nat} {P : Nat → Nat → Prop}
    (h : ∀ n, n < N → ∃ g, ∀ gas, g ≤ gas → P n gas) :
    ∃ G, ∀ n, n < N → ∀ gas, G ≤ gas → P n gas := by
  induction N with
  | zero => exact ⟨0, fun _ hn => by omega⟩
  | succ k ih =>
      rcases ih (fun n hn => h n (by omega)) with ⟨G1, hG1⟩
      rcases h k (by omega) with ⟨G2, hG2⟩
      refine ⟨max G1 G2, fun n hn gas hgas => ?_⟩
      by_cases hlt : n < k
      · exact hG1 n hlt gas (Nat.le_trans (Nat.le_max_left _ _) hgas)
      · have heq : n = k := by omega
        subst heq; exact hG2 gas (Nat.le_trans (Nat.le_max_right _ _) hgas)

theorem uniform_val_bound (pt : SrcType) {P : Val → Nat → Prop}
    (h : ∀ v, valHasType v pt → ∃ g, ∀ gas, g ≤ gas → P v gas) :
    ∃ G, ∀ v, valHasType v pt → ∀ gas, G ≤ gas → P v gas := by
  cases pt with
  | u32 =>
      rcases uniform_nat_bound (N := u32Limit) (P := fun n gas => P (.u32 n) gas)
        (fun n hn => h (.u32 n) hn) with ⟨G, hG⟩
      exact ⟨G, fun v hv gas hgas => by cases v with | u32 n => exact hG n hv gas hgas | b _ => cases hv⟩
  | bool =>
      rcases h (.b false) trivial with ⟨G0, hG0⟩
      rcases h (.b true) trivial with ⟨G1, hG1⟩
      refine ⟨max G0 G1, fun v hv gas hgas => ?_⟩
      cases v with
      | u32 _ => cases hv
      | b fl =>
          cases fl
          · exact hG0 gas (Nat.le_trans (Nat.le_max_left _ _) hgas)
          · exact hG1 gas (Nat.le_trans (Nat.le_max_right _ _) hgas)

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


end OneCheckerWasm.ProgV23
