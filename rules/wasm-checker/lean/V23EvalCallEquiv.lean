import V23ProgSound

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.ProgV23

/-! ## Equivalence between LexLean-generated evalCallFuel and clean evalProgramSrc -/

def evalCallAgree (funcs : List SrcFunc) (selfIdx : Nat) (mem : List Nat) (senv : SrcCalleeEnv) : Prop :=
  ∀ (i : Nat) (f : SrcFunc) (pt : SrcType),
    i < selfIdx → funcs[i]? = some f → f.paramTypes = [pt] →
    ∀ sfn, senv[i]? = some sfn →
    ∀ v, valHasType v pt →
      ∃ minF, ∀ fuel, minF ≤ fuel →
        evalCallFuel fuel funcs mem [v] f.body = sfn v

private theorem evalCallCore_dummy_eq (fuel : Nat) (funcs : List SrcFunc) (mem : List Nat)
    (env : List Val) (e d1 d2 : SrcExpr) :
    evalCallCore fuel funcs mem env e 0 0 0 d1 d1 =
    evalCallCore fuel funcs mem env e 0 0 0 d2 d2 := by
  cases fuel with
  | zero => rfl
  | succ f => simp only [evalCallCore]

private theorem evalCallCore_mode0 (f : Nat) (funcs : List SrcFunc) (mem : List Nat)
    (env : List Val) (e d : SrcExpr) :
    evalCallCore f funcs mem env e 0 0 0 d d = evalCallFuel f funcs mem env e := by
  unfold evalCallFuel
  exact evalCallCore_dummy_eq f funcs mem env e d e

private theorem evalCallCore_loop_eq
    (funcs : List SrcFunc) (senv : SrcCalleeEnv) (mem : List Nat) (env : List Val)
    (condE stepE dummyE : SrcExpr)
    (hCondEq : ∀ a, a < u32Limit → ∃ fc, ∀ f, fc ≤ f →
      evalCallFuel f funcs mem (env ++ [.u32 a]) condE = evalExprE senv mem (env ++ [.u32 a]) condE)
    (hStepEq : ∀ a, a < u32Limit → ∃ fs, ∀ f, fs ≤ f →
      evalCallFuel f funcs mem (env ++ [.u32 a]) stepE = evalExprE senv mem (env ++ [.u32 a]) stepE)
    (hCondTy : ∀ a, a < u32Limit →
      (∃ b, evalExprE senv mem (env ++ [.u32 a]) condE = .val (.b b)) ∨
      evalExprE senv mem (env ++ [.u32 a]) condE = .trap)
    (hStepTy : ∀ a, a < u32Limit →
      (∃ a', evalExprE senv mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨
      evalExprE senv mem (env ++ [.u32 a]) stepE = .trap) :
    ∀ (loopN acc : Nat), acc < u32Limit →
      ∃ minF, ∀ fuel, minF ≤ fuel →
        evalCallCore fuel funcs mem env dummyE 1 loopN acc condE stepE =
        evalLoop loopN acc
          (fun a => evalExprE senv mem (env ++ [.u32 a]) condE)
          (fun a => evalExprE senv mem (env ++ [.u32 a]) stepE) := by
  intro loopN
  induction loopN with
  | zero =>
      intro acc _
      refine ⟨1, fun fuel hfuel => ?_⟩
      cases fuel with
      | zero => omega
      | succ f => simp [evalCallCore, evalLoop]
  | succ k ih =>
      intro acc hacc
      rcases hCondEq acc hacc with ⟨fc, hfc⟩
      rcases hCondTy acc hacc with ⟨flag, hflag⟩ | hctrap
      · cases flag with
        | false =>
            refine ⟨fc + 1, fun fuel hfuel => ?_⟩
            cases fuel with
            | zero => omega
            | succ f =>
                simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalLoop, listSnoc_eq, evalCallCore_mode0]
                rw [hfc f (by omega), hflag]
                simp
        | true =>
            rcases hStepEq acc hacc with ⟨fs, hfs⟩
            rcases hStepTy acc hacc with ⟨nextAcc, hnext, hnextLt⟩ | hstrap
            · rcases ih nextAcc hnextLt with ⟨fl, hfl⟩
              refine ⟨max (max fc fs) fl + 1, fun fuel hfuel => ?_⟩
              cases fuel with
              | zero => omega
              | succ f =>
                  simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalLoop, listSnoc_eq, evalCallCore_mode0]
                  rw [hfc f (by omega), hflag]
                  simp only [↓reduceIte]
                  rw [hfs f (by omega), hnext]
                  exact hfl f (by omega)
            · refine ⟨max fc fs + 1, fun fuel hfuel => ?_⟩
              cases fuel with
              | zero => omega
              | succ f =>
                  simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalLoop, listSnoc_eq, evalCallCore_mode0]
                  rw [hfc f (by omega), hflag]
                  simp only [↓reduceIte]
                  rw [hfs f (by omega), hstrap]
      · refine ⟨fc + 1, fun fuel hfuel => ?_⟩
        cases fuel with
        | zero => omega
        | succ f =>
            simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalLoop, listSnoc_eq, evalCallCore_mode0]
            rw [hfc f (by omega), hctrap]

theorem evalCallFuel_eq_evalExprE
    (funcs : List SrcFunc) (selfIdx : Nat) (senv : SrcCalleeEnv)
    (hsenv : srcCalleeTyped funcs selfIdx senv)
    (hagree : evalCallAgree funcs selfIdx mem senv)
    (e : SrcExpr) (hmem : validMem mem)
    (tenv : List SrcType) (env : List Val) (t : SrcType)
    (ht : typeOf funcs selfIdx tenv e = some t)
    (hm : envMatches tenv env) :
    ∃ minF, ∀ fuel, minF ≤ fuel →
      evalCallFuel fuel funcs mem env e = evalExprE senv mem env e := by
  induction e generalizing tenv env t with
  | constU32 n =>
      refine ⟨1, fun fuel hfuel => ?_⟩
      cases fuel with | zero => omega | succ f => simp [evalCallFuel, evalCallCore, evalExprE]
  | constBool b =>
      refine ⟨1, fun fuel hfuel => ?_⟩
      cases fuel with | zero => omega | succ f => simp [evalCallFuel, evalCallCore, evalExprE]
  | var idx =>
      refine ⟨1, fun fuel hfuel => ?_⟩
      cases fuel with | zero => omega | succ f => simp [evalCallFuel, evalCallCore, evalExprE, listGet_eq]; cases env[idx]? <;> rfl
  | memLen =>
      refine ⟨1, fun fuel hfuel => ?_⟩
      cases fuel with
      | zero => omega
      | succ f =>
          unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, evalExprE, listLen_eq, nat_blt_true_iff]
  | letE rhs body ihr ihb =>
      simp only [typeOf] at ht
      cases htr : typeOf funcs selfIdx tenv rhs with
      | none => rw [htr] at ht; cases ht
      | some tr =>
          rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
          rcases ihr tenv env tr htr hm with ⟨fr, hfr⟩
          rcases typeOf_sound_env funcs selfIdx senv hsenv rhs mem hmem tenv env tr htr hm with ⟨vr, hevr, hvr⟩ | htrapR
          · rcases ihb (tenv ++ [tr]) (env ++ [vr]) t ht (envMatches_append hm hvr) with ⟨fb, hfb⟩
            refine ⟨max fr fb + 1, fun fuel hfuel => ?_⟩
            cases fuel with
            | zero => omega
            | succ f =>
                unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, listSnoc_eq, evalCallCore_mode0]
                rw [hfr f (by omega), hevr]
                exact hfb f (by omega)
          · refine ⟨fr + 1, fun fuel hfuel => ?_⟩
            cases fuel with
            | zero => omega
            | succ f =>
                unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                rw [hfr f (by omega), htrapR]
  | ifE cond thn els ihc iht ihe =>
      simp only [typeOf] at ht
      cases htc : typeOf funcs selfIdx tenv cond with
      | none => rw [htc] at ht; cases ht
      | some tc =>
          rw [htc] at ht; dsimp only at ht
          cases tc with
          | u32 => cases ht
          | bool =>
              cases htt : typeOf funcs selfIdx tenv thn with
              | none => rw [htt] at ht; cases ht
              | some tt =>
                  rw [htt] at ht; dsimp only at ht
                  cases hte : typeOf funcs selfIdx tenv els with
                  | none => rw [hte] at ht; cases ht
                  | some te =>
                      rw [hte] at ht; dsimp only at ht
                      split at ht
                      · rename_i hteq
                        have heq : tt = te := (srcTypeEq_iff _ _).mp hteq
                        subst heq; injection ht with ht; subst ht
                        rcases ihc tenv env .bool htc hm with ⟨fc, hfc⟩
                        rcases typeOf_sound_env funcs selfIdx senv hsenv cond mem hmem tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                        · cases vc with
                          | u32 _ => cases hvc
                          | b flag =>
                              cases flag with
                              | true =>
                                  rcases iht tenv env tt htt hm with ⟨ft, hft⟩
                                  refine ⟨max fc ft + 1, fun fuel hfuel => ?_⟩
                                  cases fuel with
                                  | zero => omega
                                  | succ f =>
                                      unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                                      rw [hfc f (by omega), hevc]
                                      simp only [↓reduceIte]
                                      exact hft f (by omega)
                              | false =>
                                  rcases ihe tenv env tt hte hm with ⟨fe, hfe⟩
                                  refine ⟨max fc fe + 1, fun fuel hfuel => ?_⟩
                                  cases fuel with
                                  | zero => omega
                                  | succ f =>
                                      unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                                      rw [hfc f (by omega), hevc]
                                      simp only [Bool.false_eq_true, ↓reduceIte]
                                      exact hfe f (by omega)
                        · refine ⟨fc + 1, fun fuel hfuel => ?_⟩
                          cases fuel with
                          | zero => omega
                          | succ f =>
                              unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                              rw [hfc f (by omega), htrapC]
                      · cases ht
  | notE sub ihs =>
      simp only [typeOf] at ht
      cases hts : typeOf funcs selfIdx tenv sub with
      | none => rw [hts] at ht; cases ht
      | some ts =>
          rw [hts] at ht; dsimp only at ht
          cases ts with
          | u32 => cases ht
          | bool =>
              rcases ihs tenv env .bool hts hm with ⟨fs, hfs⟩
              refine ⟨fs + 1, fun fuel hfuel => ?_⟩
              cases fuel with
              | zero => omega
              | succ f =>
                  unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                  rw [hfs f (by omega)]
                  cases evalExprE senv mem env sub with
                  | val v => cases v with | b fl => cases fl <;> rfl | u32 _ => rfl
                  | trap => rfl
                  | stuck => rfl
  | binE op l r ihl ihr =>
      simp only [typeOf] at ht
      cases htl : typeOf funcs selfIdx tenv l with
      | none => rw [htl] at ht; cases ht
      | some tl =>
          rw [htl] at ht; dsimp only at ht
          split at ht
          · cases htr : typeOf funcs selfIdx tenv r with
            | none => rw [htr] at ht; cases ht
            | some tr =>
                rcases ihl tenv env tl htl hm with ⟨fl, hfl⟩
                rcases ihr tenv env tr htr hm with ⟨fr, hfr⟩
                refine ⟨max fl fr + 1, fun fuel hfuel => ?_⟩
                cases fuel with
                | zero => omega
                | succ f =>
                    unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                    rw [hfl f (by omega)]
                    cases evalExprE senv mem env l with
                    | val v1 => rw [hfr f (by omega)]; rfl
                    | trap => rfl
                    | stuck => rfl
          · cases ht
  | loadByte idxE ihi =>
      simp only [typeOf] at ht
      cases hti : typeOf funcs selfIdx tenv idxE with
      | none => rw [hti] at ht; cases ht
      | some ti =>
          rw [hti] at ht; dsimp only at ht
          cases ti with
          | bool => cases ht
          | u32 =>
              rcases ihi tenv env .u32 hti hm with ⟨fi, hfi⟩
              refine ⟨fi + 1, fun fuel hfuel => ?_⟩
              cases fuel with
              | zero => omega
              | succ f =>
                  unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, evalExprE, listGet_eq, nat_blt_true_iff, evalCallCore_mode0]
                  rw [hfi f (by omega)]
                  cases evalExprE senv mem env idxE with
                  | val v => cases v <;> rfl
                  | trap => rfl
                  | stuck => rfl
  | forLoop initE fuelE condE stepE ihi ihf ihc ihs =>
      simp only [typeOf] at ht
      cases hti : typeOf funcs selfIdx tenv initE with
      | none => rw [hti] at ht; cases ht
      | some ti =>
          rw [hti] at ht; dsimp only at ht
          cases ti with
          | bool => cases ht
          | u32 =>
              cases htf : typeOf funcs selfIdx tenv fuelE with
              | none => rw [htf] at ht; cases ht
              | some tf =>
                  rw [htf] at ht; dsimp only at ht
                  cases tf with
                  | bool => cases ht
                  | u32 =>
                      dsimp only at ht; rw [listSnoc_eq] at ht
                      cases htc : typeOf funcs selfIdx (tenv ++ [.u32]) condE with
                      | none => rw [htc] at ht; cases ht
                      | some tc =>
                          rw [htc] at ht; dsimp only at ht
                          cases tc with
                          | u32 => cases ht
                          | bool =>
                              cases hts : typeOf funcs selfIdx (tenv ++ [.u32]) stepE with
                              | none => rw [hts] at ht; cases ht
                              | some ts =>
                                  rw [hts] at ht; dsimp only at ht
                                  cases ts with
                                  | bool => cases ht
                                  | u32 =>
                                      rcases ihi tenv env .u32 hti hm with ⟨fi, hfi⟩
                                      rcases typeOf_sound_env funcs selfIdx senv hsenv initE mem hmem tenv env .u32 hti hm with ⟨vi, hevi, hvi⟩ | htrapI
                                      · cases vi with
                                        | b _ => cases hvi
                                        | u32 acc0 =>
                                            rcases ihf tenv env .u32 htf hm with ⟨ff, hff⟩
                                            rcases typeOf_sound_env funcs selfIdx senv hsenv fuelE mem hmem tenv env .u32 htf hm with ⟨vf, hevf, hvf⟩ | htrapF
                                            · cases vf with
                                              | b _ => cases hvf
                                              | u32 n0 =>
                                                  have hCondEq : ∀ a, a < u32Limit → ∃ fc, ∀ f, fc ≤ f →
                                                      evalCallFuel f funcs mem (env ++ [.u32 a]) condE =
                                                      evalExprE senv mem (env ++ [.u32 a]) condE :=
                                                    fun a ha => ihc (tenv ++ [.u32]) (env ++ [.u32 a]) .bool htc
                                                      (envMatches_append (t := .u32) (v := .u32 a) hm ha)
                                                  have hStepEq : ∀ a, a < u32Limit → ∃ fs, ∀ f, fs ≤ f →
                                                      evalCallFuel f funcs mem (env ++ [.u32 a]) stepE =
                                                      evalExprE senv mem (env ++ [.u32 a]) stepE :=
                                                    fun a ha => ihs (tenv ++ [.u32]) (env ++ [.u32 a]) .u32 hts
                                                      (envMatches_append (t := .u32) (v := .u32 a) hm ha)
                                                  have hCondTy : ∀ a, a < u32Limit →
                                                      (∃ b, evalExprE senv mem (env ++ [.u32 a]) condE = .val (.b b)) ∨
                                                      evalExprE senv mem (env ++ [.u32 a]) condE = .trap := by
                                                    intro a ha
                                                    rcases typeOf_sound_env funcs selfIdx senv hsenv condE mem hmem (tenv ++ [.u32]) (env ++ [.u32 a]) .bool htc
                                                      (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vc, hevc, hvc⟩ | htr
                                                    · cases vc with | u32 _ => cases hvc | b fl => exact Or.inl ⟨fl, hevc⟩
                                                    · exact Or.inr htr
                                                  have hStepTy : ∀ a, a < u32Limit →
                                                      (∃ a', evalExprE senv mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨
                                                      evalExprE senv mem (env ++ [.u32 a]) stepE = .trap := by
                                                    intro a ha
                                                    rcases typeOf_sound_env funcs selfIdx senv hsenv stepE mem hmem (tenv ++ [.u32]) (env ++ [.u32 a]) .u32 hts
                                                      (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vs, hevs, hvs⟩ | htr
                                                    · cases vs with | b _ => cases hvs | u32 a' => exact Or.inl ⟨a', hevs, hvs⟩
                                                    · exact Or.inr htr
                                                  rcases evalCallCore_loop_eq funcs senv mem env condE stepE (SrcExpr.forLoop initE fuelE condE stepE)
                                                    hCondEq hStepEq hCondTy hStepTy n0 acc0 hvi with ⟨fl, hfl⟩
                                                  refine ⟨max (max fi ff) fl + 1, fun fuel hfuel => ?_⟩
                                                  cases fuel with
                                                  | zero => omega
                                                  | succ f =>
                                                      unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                                                      rw [hfi f (by omega), hevi, hff f (by omega), hevf]
                                                      exact hfl f (by omega)
                                            · refine ⟨max fi ff + 1, fun fuel hfuel => ?_⟩
                                              cases fuel with
                                              | zero => omega
                                              | succ f =>
                                                  unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                                                  rw [hfi f (by omega), hevi, hff f (by omega), htrapF]
                                      · refine ⟨fi + 1, fun fuel hfuel => ?_⟩
                                        cases fuel with
                                        | zero => omega
                                        | succ f =>
                                            unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                                            rw [hfi f (by omega), htrapI]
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
                  cases hta : typeOf funcs selfIdx tenv argE with
                  | none => rw [hta] at ht; cases ht
                  | some ta =>
                      rw [hta] at ht; dsimp only at ht
                      split at ht
                      · rename_i hteq
                        have htaEq : ta = pt := (srcTypeEq_iff _ _).mp hteq
                        subst htaEq
                        rcases hsenv calleeIdx callee ta hlt' hif hp with ⟨sfn, hsfn, _⟩
                        rcases iha tenv env ta hta hm with ⟨fa, hfa⟩
                        rcases typeOf_sound_env funcs selfIdx senv hsenv argE mem hmem tenv env ta hta hm with ⟨va, heva, hva⟩ | htrapA
                        · rcases hagree calleeIdx callee ta hlt' hif hp sfn hsfn va hva with ⟨fc, hfc⟩
                          refine ⟨max fa fc + 1, fun fuel hfuel => ?_⟩
                          cases fuel with
                          | zero => omega
                          | succ f =>
                              unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, listGet_eq, evalCallCore_mode0]
                              rw [hfa f (by omega), heva, hif, hsfn]
                              exact hfc f (by omega)
                        · refine ⟨fa + 1, fun fuel hfuel => ?_⟩
                          cases fuel with
                          | zero => omega
                          | succ f =>
                              unfold evalCallFuel; simp only [evalCallCore, Nat.beq, ↓reduceIte, Bool.false_eq_true, evalExprE, evalCallCore_mode0]
                              rw [hfa f (by omega), htrapA]
                      · cases ht
        · cases hif
      · cases ht

theorem helpers_evalCallAgree (src : SrcModule) (m : WasmModule) (helperCerts : List Cert)
    (mem : List Nat) (hmem : validMem mem)
    (hspec : ∀ i, i < src.helpers.length →
      ∃ sf wf c, src.helpers[i]? = some sf ∧ m.helpers[i]? = some wf ∧ helperCerts[i]? = some c ∧
        checkFunc src.helpers i sf wf c = true) :
    ∀ k, k ≤ src.helpers.length →
      evalCallAgree src.helpers k mem (buildSrcEnv mem src.helpers) := by
  have htyped := helpers_sound src m helperCerts mem hmem hspec
  intro k
  induction k with
  | zero => intro _ i _ _ hi; omega
  | succ k ih =>
      intro hkLe
      have hagree_k := ih (by omega)
      have hsenv_k := (htyped k (by omega)).1
      rcases hspec k (by omega) with ⟨sfk, wfk, ck, hsfk, _, _, hcheckk⟩
      have htk := checkFunc_typeOf_some src.helpers k sfk wfk ck hcheckk
      have hsfnk := buildSrcEnv_get mem src.helpers k sfk hsfk
      have hprefixEq : ∀ v,
          evalExprE (buildSrcEnv mem (src.helpers.take k)) mem [v] sfk.body =
          evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body := fun v =>
        evalExprE_prefix src.helpers k
          (buildSrcEnv mem (src.helpers.take k)) (buildSrcEnv mem src.helpers)
          (fun j hj => buildSrcEnv_take_prefix mem src.helpers k j hj (by omega))
          sfk.body mem sfk.paramTypes [v] sfk.retType htk
      intro i f pt hi hf hpt sfn hsfn v hv
      by_cases hlt : i < k
      · exact hagree_k i f pt hlt hf hpt sfn hsfn v hv
      · have heq : i = k := by omega
        subst i; rw [hsfk] at hf; injection hf with hf; subst hf
        rw [hsfnk] at hsfn; injection hsfn with hsfn; subst hsfn
        have hargs : envMatches sfk.paramTypes [v] := by
          rw [hpt]
          refine ⟨rfl, fun idx t ht => ?_⟩
          cases idx with
          | zero => simp at ht; subst ht; exact ⟨v, rfl, hv⟩
          | succ _ => simp at ht
        rcases evalCallFuel_eq_evalExprE src.helpers k (buildSrcEnv mem src.helpers) hsenv_k hagree_k
          sfk.body hmem sfk.paramTypes [v] sfk.retType htk hargs with ⟨minF, hminF⟩
        exact ⟨minF, fun fuel hfuel => by rw [hminF fuel hfuel, ← hprefixEq v]⟩

/-- Equivalence between LexLean-generated evalCallFuel and evalProgramSrc for checked programs. -/
theorem evalCallFuel_eq_evalProgramSrc
    (src : SrcModule) (m : WasmModule) (helperCerts : List Cert) (entryCert : Cert)
    (mem : List Nat) (args : List Val)
    (hcheck : checkProgram src m helperCerts entryCert = true)
    (hmem : validMem mem)
    (hargs : envMatches src.entry.paramTypes args) :
    ∃ minFuel, ∀ fuel, minFuel ≤ fuel →
      evalCallFuel fuel src.helpers mem args src.entry.body = evalProgramSrc src mem args := by
  unfold checkProgram at hcheck
  simp only [listLen_eq, ite_false_eq_true, nat_beq_true_iff] at hcheck
  rcases hcheck with ⟨_, hhelpers, hentry⟩
  rcases checkHelpersAux_spec (src.helpers.length + 1) 0 src.helpers src.helpers m.helpers helperCerts hhelpers with
    ⟨_, _, hspec⟩
  have hspec0 : ∀ i, i < src.helpers.length →
      ∃ sf wf c, src.helpers[i]? = some sf ∧ m.helpers[i]? = some wf ∧ helperCerts[i]? = some c ∧
        checkFunc src.helpers i sf wf c = true := by
    intro i hi; simpa using hspec i hi
  have hsenv := (helpers_sound src m helperCerts mem hmem hspec0 src.helpers.length (Nat.le_refl _)).1
  have hagree := helpers_evalCallAgree src m helperCerts mem hmem hspec0 src.helpers.length (Nat.le_refl _)
  have ht := checkFunc_typeOf_some src.helpers src.helpers.length src.entry
    { numParams := m.numParams, numExtraLocals := m.numExtraLocals, body := m.body } entryCert hentry
  exact evalCallFuel_eq_evalExprE src.helpers src.helpers.length (buildSrcEnv mem src.helpers)
    hsenv hagree src.entry.body hmem src.entry.paramTypes args src.entry.retType ht hargs

/-- End-to-end soundness directly connecting WebAssembly execution (evalProgramWasm)
    to the LexLean-generated source evaluator (evalCallFuel). -/
theorem checkProgram_sound_evalCallFuel
    (src : SrcModule) (m : WasmModule) (helperCerts : List Cert) (entryCert : Cert)
    (mem : List Nat) (args : List Val)
    (hcheck : checkProgram src m helperCerts entryCert = true)
    (hmem : validMem mem)
    (hargs : envMatches src.entry.paramTypes args) :
    m.memPages = 1 ∧
    ∃ minGas minFuel,
      ∀ callFuel, m.helpers.length ≤ callFuel →
      ∀ gas, minGas ≤ gas →
      ∀ fuel, minFuel ≤ fuel →
        evalProgramWasm callFuel gas m mem (args.map valToI32) =
          outcomeToWasm (evalCallFuel fuel src.helpers mem args src.entry.body) := by
  rcases checkProgram_sound src m helperCerts entryCert mem args hcheck hmem hargs with ⟨hmp, minGas, hW⟩
  rcases evalCallFuel_eq_evalProgramSrc src m helperCerts entryCert mem args hcheck hmem hargs with ⟨minFuel, hS⟩
  refine ⟨hmp, minGas, minFuel, fun callFuel hcf gas hgas fuel hfuel => ?_⟩
  rw [hW callFuel hcf gas hgas, hS fuel hfuel]

end OneCheckerWasm.ProgV23

#print axioms OneCheckerWasm.ProgV23.evalCallFuel_eq_evalProgramSrc
#print axioms OneCheckerWasm.ProgV23.checkProgram_sound_evalCallFuel
