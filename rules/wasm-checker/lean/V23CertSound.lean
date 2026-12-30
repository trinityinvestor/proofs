import V23ProgDefs

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.ProgV23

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


def stepSoundE (callees : List SrcFunc) (selfIdx : Nat) (senv : SrcCalleeEnv)
    (mem : List Nat) (envLen letLimit scratchBase : Nat) (w : List Instr)
    (stk locs : List Nat) (out : Outcome) : Prop :=
  match out with
  | .val v =>
      ∃ minGas locs', localsPreserve envLen letLimit scratchBase locs locs' ∧
        ∀ wenv, calleeAgreeFixed callees selfIdx mem senv wenv →
        ∀ gas, minGas ≤ gas → evalInstrsE wenv mem gas w stk locs = WasmStep.ok (valToI32 v :: stk) locs'
  | .trap =>
      ∃ minGas,
        ∀ wenv, calleeAgreeFixed callees selfIdx mem senv wenv →
        ∀ gas, minGas ≤ gas → evalInstrsE wenv mem gas w stk locs = WasmStep.trap
  | .stuck => False

private theorem evalInstrs_checkedAdd_tail
    (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (t1 t2 t3 a b : Nat) (stk locs3 : List Nat)
    (haLt : a < u32Limit) (hbLt : b < u32Limit)
    (ht12 : t1 < t2) (ht23 : t2 < t3) (ht3 : t3 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrsE wenv mem gas [.localSet t2, .localGet t1, .localGet t2, .i32Add, .localSet t3,
                .localGet t3, .localGet t1, .i32LtU, .ifVoid [.unreachable], .localGet t3] (b :: stk) locs3 =
      if a + b < u32Limit then WasmStep.ok ((a + b) :: stk) ((locs3.set t2 b).set t3 ((a + b) % u32Limit)) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) (by omega)
  rcases hset2 with ⟨hset2Eq, hset2Len, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  have hset3 := setLocal_spec (locs := locs3.set t2 b) (idx := t3) (v := (a + b) % u32Limit) (by omega)
  rcases hset3 with ⟨hset3Eq, _, hset3At, hset3Ne⟩
  have ht1'' : ((locs3.set t2 b).set t3 ((a + b) % u32Limit))[t1]? = some a := by
    rw [hset3Ne t1 (by omega)]; exact ht1'
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2Eq]; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1']; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2At]; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset3Eq]; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset3At]; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1'']; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]
  have hover := checkedAdd_overflow_iff a b haLt hbLt
  by_cases hsum : a + b < u32Limit
  · have hnotlt : ¬((a + b) % u32Limit < a) := by intro h; exact hover.mp h hsum
    have hcond : boolToNat (decide ((a + b) % u32Limit < a)) = 0 := by simp [hnotlt, boolToNat]
    rw [if_pos hsum, hcond]
    rw [evalInstrsE_cons]; simp only [evalInstrE]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset3At]; dsimp only
    rw [evalInstrsE_nil, Nat.mod_eq_of_lt hsum]
  · have hlt : (a + b) % u32Limit < a := hover.mpr hsum
    have hcond : boolToNat (decide ((a + b) % u32Limit < a)) = 1 := by simp [hlt, boolToNat]
    rw [if_neg hsum, hcond]
    rw [evalInstrsE_cons]; simp only [evalInstrE]
    simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
    rw [evalInstrsE_cons]; simp only [evalInstrE]

private theorem evalInstrs_checkedSub_tail
    (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (t1 t2 a b : Nat) (stk locs3 : List Nat)
    (haLt : a < u32Limit) (hbLt : b < u32Limit)
    (ht12 : t1 < t2) (ht2 : t2 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrsE wenv mem gas [.localSet t2, .localGet t1, .localGet t2, .i32LtU, .ifVoid [.unreachable],
                .localGet t1, .localGet t2, .i32Sub] (b :: stk) locs3 =
      if b ≤ a then WasmStep.ok ((a - b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) ht2
  rcases hset2 with ⟨hset2Eq, _, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2Eq]; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1']; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2At]; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]
  by_cases hle : b ≤ a
  · have hnotlt : ¬(a < b) := by omega
    have hcond : boolToNat (decide (a < b)) = 0 := by simp [hnotlt, boolToNat]
    have hsubEq : (a + u32Limit - b) % u32Limit = a - b := by
      have h1 : a + u32Limit - b = (a - b) + u32Limit := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos hle, hcond]
    rw [evalInstrsE_cons]; simp only [evalInstrE]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1']; dsimp only
    rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2At]; dsimp only
    rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [evalInstrsE_nil, hsubEq]
  · have hlt : a < b := by omega
    have hcond : boolToNat (decide (a < b)) = 1 := by simp [hlt, boolToNat]
    rw [if_neg hle, hcond]
    rw [evalInstrsE_cons]; simp only [evalInstrE]
    simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
    rw [evalInstrsE_cons]; simp only [evalInstrE]

private theorem evalInstrs_checkedMul_tail
    (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (t1 t2 a b : Nat) (stk locs3 : List Nat)
    (ht12 : t1 < t2) (ht2 : t2 < locs3.length)
    (ht1 : locs3[t1]? = some a) :
    evalInstrsE wenv mem gas [.localSet t2, .localGet t1,
                .ifVoid [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]],
                .localGet t1, .localGet t2, .i32Mul] (b :: stk) locs3 =
      if a * b < u32Limit then WasmStep.ok ((a * b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
  have hset2 := setLocal_spec (locs := locs3) (idx := t2) (v := b) ht2
  rcases hset2 with ⟨hset2Eq, _, hset2At, hset2Ne⟩
  have ht1' : (locs3.set t2 b)[t1]? = some a := by rw [hset2Ne t1 (by omega)]; exact ht1
  have hmaxLt : u32Max < u32Limit := by decide
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2Eq]; dsimp only
  rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1']; dsimp only
  by_cases ha0 : a = 0
  · subst ha0
    have h0lt : 0 * b < u32Limit := by unfold u32Limit; omega
    rw [if_pos h0lt]
    rw [evalInstrsE_cons]; simp only [evalInstrE]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1']; dsimp only
    rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2At]; dsimp only
    rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [evalInstrsE_nil, Nat.zero_mul, Nat.zero_mod]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have hover := checkedMul_overflow_iff a b hapos
    have hguard : evalInstrsE wenv mem gas [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]] stk (locs3.set t2 b) =
        if a * b < u32Limit then WasmStep.ok stk (locs3.set t2 b) else WasmStep.trap := by
      rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [if_pos hmaxLt]; dsimp only
      rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1']; dsimp only
      rw [evalInstrsE_cons]; simp only [evalInstrE]; simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
      rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2At]; dsimp only
      rw [evalInstrsE_cons]; simp only [evalInstrE]
      by_cases hmul : a * b < u32Limit
      · have hnotlt : ¬(u32Max / a < b) := by intro hlt; exact hover.mp hlt hmul
        have hcond : boolToNat (decide (u32Max / a < b)) = 0 := by simp [hnotlt, boolToNat]
        rw [if_pos hmul, hcond]
        rw [evalInstrsE_cons]; simp only [evalInstrE]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, evalInstrsE_nil]
      · have hlt : u32Max / a < b := hover.mpr hmul
        have hcond : boolToNat (decide (u32Max / a < b)) = 1 := by simp [hlt, boolToNat]
        rw [if_neg hmul, hcond]
        rw [evalInstrsE_cons]; simp only [evalInstrE]
        simp only [show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
        rw [evalInstrsE_cons]; simp only [evalInstrE]
    rw [evalInstrsE_cons]; simp only [evalInstrE]; simp only [bne_iff_ne, ne_eq, ha0, not_false_eq_true, ↓reduceIte, hguard]
    by_cases hmul : a * b < u32Limit
    · have hmulEq : (a * b) % u32Limit = a * b := Nat.mod_eq_of_lt hmul
      rw [if_pos hmul, if_pos hmul]; dsimp only
      rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [ht1']; dsimp only
      rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hset2At]; dsimp only
      rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [evalInstrsE_nil, hmulEq]
    · rw [if_neg hmul, if_neg hmul]


private theorem evalLoop_wasm_sound
    (callees : List SrcFunc) (selfIdx : Nat) (senv : SrcCalleeEnv)
    (mem : List Nat) (env : List Val) (letLimit scratchBase tFuel totalLocals : Nat)
    (condE stepE : SrcExpr) (wCond wStep : List Instr) (stk : List Nat)
    (haccLt : env.length + 1 < letLimit) (hle : letLimit ≤ scratchBase)
    (htfGe : scratchBase ≤ tFuel) (htfLt : tFuel < totalLocals)
    (hCond : ∀ (a : Nat) (locs : List Nat), a < u32Limit →
      locsMatchEnv mem (env ++ [.u32 a]) locs → locs.length = totalLocals →
      stepSoundE callees selfIdx senv mem (env.length + 1) letLimit (tFuel + 1) wCond stk locs (evalExprE senv mem (env ++ [.u32 a]) condE))
    (hStep : ∀ (a : Nat) (locs : List Nat), a < u32Limit →
      locsMatchEnv mem (env ++ [.u32 a]) locs → locs.length = totalLocals →
      stepSoundE callees selfIdx senv mem (env.length + 1) letLimit (tFuel + 1) wStep stk locs (evalExprE senv mem (env ++ [.u32 a]) stepE))
    (hCondTy : ∀ a, a < u32Limit → (∃ b, evalExprE senv mem (env ++ [.u32 a]) condE = .val (.b b)) ∨ evalExprE senv mem (env ++ [.u32 a]) condE = .trap)
    (hStepTy : ∀ a, a < u32Limit → (∃ a', evalExprE senv mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨ evalExprE senv mem (env ++ [.u32 a]) stepE = .trap) :
    let loopBody :=
      [.localGet tFuel, .i32Eqz, .brIf 1] ++ wCond ++
      [.i32Eqz, .brIf 1] ++ wStep ++
      [.localSet (env.length + 1), .localGet tFuel, .i32Const 1, .i32Sub, .localSet tFuel, .br 0]
    ∀ (fuel acc : Nat) (locs : List Nat),
      fuel < u32Limit → acc < u32Limit →
      locsMatchEnv mem (env ++ [.u32 acc]) locs → locs.length = totalLocals →
      locs[tFuel]? = some fuel →
      match evalLoop fuel acc
          (fun a => evalExprE senv mem (env ++ [.u32 a]) condE)
          (fun a => evalExprE senv mem (env ++ [.u32 a]) stepE) with
      | .val (.u32 res) =>
          ∃ minGas locs', localsPreserve env.length letLimit scratchBase locs locs' ∧
            locs'[env.length + 1]? = some res ∧
            ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, minGas ≤ gas → evalInstrE wenv mem gas (.loopVoid loopBody) stk locs = WasmStep.br 0 stk locs'
      | .trap =>
          ∃ minGas, ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, minGas ≤ gas → evalInstrE wenv mem gas (.loopVoid loopBody) stk locs = WasmStep.trap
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
      intro wenv hw gas hgas
      cases gas with
      | zero => omega
      | succ g =>
          simp only [evalInstrE, loopBody]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [htf]; dsimp only
          rw [evalInstrsE_cons]; simp only [evalInstrE]
          rw [evalInstrsE_cons]; simp only [evalInstrE]
          simp [boolToNat]
  | succ f ih =>
      intro acc locs hflt hacc hlm hlen htf
      have haccAt : locs[env.length + 1]? = some acc := by
        have hv := hlm.2 env.length (.u32 acc) (by simp)
        simpa [valToI32] using hv
      have hne0 : ((f + 1) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero f)
      have hpre : ∀ (wenv : WasmCalleeEnv) g, evalInstrsE wenv mem g loopBody stk locs =
          evalInstrsE wenv mem g (wCond ++ [.i32Eqz, .brIf 1] ++ wStep ++
            [.localSet (env.length + 1), .localGet tFuel, .i32Const 1, .i32Sub, .localSet tFuel, .br 0]) stk locs := by
        intro wenv g
        dsimp only [loopBody]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [htf]; dsimp only
        rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hne0]; dsimp only [boolToNat]
        rw [evalInstrsE_cons]; simp only [evalInstrE]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      rcases hCondTy acc hacc with ⟨flag, hcf⟩ | hctrap
      · have hsc := hCond acc locs hacc hlm hlen
        rw [hcf] at hsc; dsimp only [stepSoundE] at hsc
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
            · intro wenv hw gas hgas
              cases gas with
              | zero => omega
              | succ g =>
                  simp only [evalInstrE]; rw [hpre wenv g]
                  simp only [List.append_assoc]
                  rw [evalInstrsE_append, hevC wenv hw g (by omega)]; dsimp only [valToI32]
                  simp only [List.cons_append, List.nil_append]
                  rw [evalInstrsE_cons]; simp only [evalInstrE]
                  rw [evalInstrsE_cons]; simp only [evalInstrE]
                  simp [boolToNat]
        | true =>
            rcases hStepTy acc hacc with ⟨nextAcc, hsf, hnextLt⟩ | hstrap
            · have hss := hStep acc locs1 hacc hlm1 hlen1
              rw [hsf] at hss; dsimp only [stepSoundE] at hss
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
              have hiter : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) g, max gC gS ≤ g →
                  evalInstrsE wenv mem g loopBody stk locs = WasmStep.br 0 stk locs4 := by
                intro wenv hw g hg
                rw [hpre wenv g]
                simp only [List.append_assoc]
                rw [evalInstrsE_append, hevC wenv hw g (by omega)]; dsimp only [valToI32]
                simp only [List.cons_append, List.nil_append]
                rw [evalInstrsE_cons]; simp only [evalInstrE]
                rw [evalInstrsE_cons]; simp only [evalInstrE]
                simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, boolToNat, bne_self_eq_false, Bool.false_eq_true]
                rw [evalInstrsE_append, hevS wenv hw g (by omega)]; dsimp only [valToI32]
                rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hsetAEq]; dsimp only
                rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [htf3]; dsimp only
                rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [if_pos h1lt]; dsimp only
                rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hsub1]
                rw [evalInstrsE_cons]; simp only [evalInstrE]; rw [hsetFEq]; dsimp only
                rw [evalInstrsE_cons]; simp only [evalInstrE]; rfl
              have hrec := ih nextAcc locs4 (by omega) hnextLt hlm4 hlen4 hsetFAt
              simp only [evalLoop, hcf, hsf]
              cases hres : evalLoop f nextAcc
                  (fun a => evalExprE senv mem (env ++ [.u32 a]) condE)
                  (fun a => evalExprE senv mem (env ++ [.u32 a]) stepE) with
              | val rv =>
                  rw [hres] at hrec
                  cases rv with
                  | b _ => exact hrec
                  | u32 res =>
                      rcases hrec with ⟨gR, locs5, hpresR, hresAt, hevR⟩
                      refine ⟨max (max gC gS) gR + 1, locs5, localsPreserve_trans hpres04 hpresR, hresAt, ?_⟩
                      intro wenv hw gas hgas
                      cases gas with
                      | zero => omega
                      | succ g =>
                          simp only [evalInstrE]
                          rw [hiter wenv hw g (by omega)]
                          exact hevR wenv hw g (by omega)
              | trap =>
                  rw [hres] at hrec
                  rcases hrec with ⟨gR, hevR⟩
                  refine ⟨max (max gC gS) gR + 1, ?_⟩
                  intro wenv hw gas hgas
                  cases gas with
                  | zero => omega
                  | succ g =>
                      simp only [evalInstrE]
                      rw [hiter wenv hw g (by omega)]
                      exact hevR wenv hw g (by omega)
              | stuck =>
                  rw [hres] at hrec; exact hrec
            · have hss := hStep acc locs1 hacc hlm1 hlen1
              rw [hstrap] at hss; dsimp only [stepSoundE] at hss
              rcases hss with ⟨gS, hevS⟩
              simp only [evalLoop, hcf, hstrap]
              refine ⟨max gC gS + 1, ?_⟩
              intro wenv hw gas hgas
              cases gas with
              | zero => omega
              | succ g =>
                  simp only [evalInstrE]; rw [hpre wenv g]
                  simp only [List.append_assoc]
                  rw [evalInstrsE_append, hevC wenv hw g (by omega)]; dsimp only [valToI32]
                  simp only [List.cons_append, List.nil_append]
                  rw [evalInstrsE_cons]; simp only [evalInstrE]
                  rw [evalInstrsE_cons]; simp only [evalInstrE]
                  simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, boolToNat, bne_self_eq_false, Bool.false_eq_true]
                  rw [evalInstrsE_append, hevS wenv hw g (by omega)]
      · have hsc := hCond acc locs hacc hlm hlen
        rw [hctrap] at hsc; dsimp only [stepSoundE] at hsc
        rcases hsc with ⟨gC, hevC⟩
        simp only [evalLoop, hctrap]
        refine ⟨gC + 1, ?_⟩
        intro wenv hw gas hgas
        cases gas with
        | zero => omega
        | succ g =>
            simp only [evalInstrE]; rw [hpre wenv g]
            simp only [List.append_assoc]
            rw [evalInstrsE_append, hevC wenv hw g (by omega)]


theorem checkCert_sound_env (callees : List SrcFunc) (selfIdx : Nat) (senv : SrcCalleeEnv)
    (hsenv : srcCalleeTyped callees selfIdx senv)
    (mem : List Nat) (hmem : validMem mem)
    (e : SrcExpr) (cert : Cert) (tenv : List SrcType) (env : List Val)
    (letLimit scratchBase totalLocals : Nat) (t : SrcType) (w : List Instr)
    (stk locs : List Nat)
    (hcheck : checkCert callees selfIdx env.length letLimit scratchBase totalLocals e cert = some w)
    (ht : typeOf callees selfIdx tenv e = some t)
    (hm : envMatches tenv env)
    (hlocs : locsMatchEnv mem env locs)
    (hlen : locs.length = totalLocals)
    (hel : env.length + 1 ≤ letLimit)
    (hls : letLimit ≤ scratchBase)
    (hlo : letLimit ≤ totalLocals) :
    stepSoundE callees selfIdx senv mem env.length letLimit scratchBase w stk locs (evalExprE senv mem env e) := by
  induction cert generalizing e tenv env scratchBase t w stk locs with
  | cConstU32 =>
      cases e with
      | constU32 n =>
          simp only [checkCert] at hcheck
          split at hcheck
          · rename_i hn
            injection hcheck with hw; subst hw
            have hn' : n < u32Limit := (nat_blt_true_iff _ _).mp hn
            simp only [evalExprE, stepSoundE, valToI32]
            refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun wenv _ gas _ => ?_⟩
            rw [evalInstrsE_cons]; simp only [evalInstrE, hn', ↓reduceIte, evalInstrsE_nil]
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cConstBool =>
      cases e with
      | constBool b =>
          simp only [checkCert] at hcheck; injection hcheck with hw; subst hw
          simp only [evalExprE, stepSoundE]
          refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun wenv _ gas _ => ?_⟩
          cases b <;> (rw [evalInstrsE_cons]; simp [evalInstrE, valToI32, u32Limit, evalInstrsE_nil])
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
            simp only [evalExprE, hv, stepSoundE]
            refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun wenv _ gas _ => ?_⟩
            rw [evalInstrsE_cons]; simp only [evalInstrE, hl, evalInstrsE_nil]
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cLet cRhs cBody ihr ihb =>
      cases e with
      | letE rhs body =>
          simp only [checkCert] at hcheck
          split at hcheck
          · rename_i hltL
            have hltL' : env.length + 1 < letLimit := (nat_blt_true_iff _ _).mp hltL
            cases hr : checkCert callees selfIdx env.length letLimit scratchBase totalLocals rhs cRhs with
            | none => rw [hr] at hcheck; cases hcheck
            | some wRhs =>
                rw [hr] at hcheck
                cases hb : checkCert callees selfIdx (env.length + 1) letLimit scratchBase totalLocals body cBody with
                | none => rw [hb] at hcheck; cases hcheck
                | some wBody =>
                    rw [hb] at hcheck; injection hcheck with hw; subst hw
                    simp only [listAppend_eq]
                    simp only [typeOf] at ht
                    cases htr : typeOf callees selfIdx tenv rhs with
                    | none => rw [htr] at ht; cases ht
                    | some tRhs =>
                        rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
                        have hsoundR := ihr rhs tenv env scratchBase tRhs wRhs stk locs hr htr hm hlocs hlen hel hls
                        rcases typeOf_sound_env callees selfIdx senv hsenv rhs mem hmem tenv env tRhs htr hm with ⟨vR, hevR, hvR⟩ | htrapR
                        · rw [hevR] at hsoundR; dsimp only [stepSoundE] at hsoundR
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
                          have hb' : checkCert callees selfIdx (env ++ [vR]).length letLimit scratchBase totalLocals body cBody = some wBody := by simpa using hb
                          have hsoundB := ihb body (tenv ++ [tRhs]) (env ++ [vR]) scratchBase t wBody stk locs2
                            hb' ht (envMatches_append hm hvR) hlocs2 (by dsimp [locs2]; rw [hsetLen, ← hpresR.1, hlen]) (by simp [nat_blt_true_iff] at *; omega) hls
                          have hstep : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, gR ≤ gas → evalInstrsE wenv mem gas (wRhs ++ Instr.localSet (env.length + 1) :: wBody) stk locs = evalInstrsE wenv mem gas wBody stk locs2 := by
                            intro wenv hw gas hgas
                            rw [evalInstrsE_append, hevWR wenv hw gas hgas]; dsimp only
                            rw [evalInstrsE_cons]; simp only [evalInstrE, hsetEq]; rfl
                          simp only [evalExprE, hevR]
                          cases hevB : evalExprE senv mem (env ++ [vR]) body with
                          | val vB =>
                              rw [hevB] at hsoundB; dsimp only [stepSoundE] at hsoundB ⊢
                              rcases hsoundB with ⟨gB, locs3, hpresB, hevWB⟩
                              refine ⟨max gR gB, locs3, ?_, fun wenv hw gas hgas => by rw [hstep wenv hw gas (by omega), hevWB wenv hw gas (by omega)]⟩
                              have hlen3 : locs.length = locs3.length := by rw [hpresR.1, ← hsetLen, hpresB.1]
                              refine ⟨hlen3, ?_, ?_⟩
                              · intro i hi; rw [hpresR.2.1 i hi, ← hsetNe i (by omega)]; exact hpresB.2.1 i (by simp; omega)
                              · intro i hli hsi; rw [hpresR.2.2 i hli hsi, ← hsetNe i (by omega)]; exact hpresB.2.2 i hli hsi
                          | trap =>
                              rw [hevB] at hsoundB; dsimp only [stepSoundE] at hsoundB ⊢
                              rcases hsoundB with ⟨gB, hevWB⟩
                              exact ⟨max gR gB, fun wenv hw gas hgas => by rw [hstep wenv hw gas (by omega), hevWB wenv hw gas (by omega)]⟩
                          | stuck => rw [hevB] at hsoundB; exact hsoundB
                        · rw [htrapR] at hsoundR; dsimp only [stepSoundE] at hsoundR
                          rcases hsoundR with ⟨gR, hevWR⟩
                          simp only [evalExprE, htrapR, stepSoundE]
                          exact ⟨gR, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWR wenv hw gas hgas]⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cIf cC cT cE ihc iht ihe =>
      cases e with
      | ifE cond thn els =>
          simp only [checkCert] at hcheck
          cases hc : checkCert callees selfIdx env.length letLimit scratchBase totalLocals cond cC with
          | none => rw [hc] at hcheck; cases hcheck
          | some wC =>
              rw [hc] at hcheck
              cases htC : checkCert callees selfIdx env.length letLimit scratchBase totalLocals thn cT with
              | none => rw [htC] at hcheck; cases hcheck
              | some wT =>
                  rw [htC] at hcheck
                  cases heC : checkCert callees selfIdx env.length letLimit scratchBase totalLocals els cE with
                  | none => rw [heC] at hcheck; cases hcheck
                  | some wE =>
                      rw [heC] at hcheck; injection hcheck with hw; subst hw
                      simp only [listAppend_eq]
                      simp only [typeOf] at ht
                      cases htc : typeOf callees selfIdx tenv cond with
                      | none => rw [htc] at ht; cases ht
                      | some tc =>
                          rw [htc] at ht; cases tc with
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
                                        have htte : tt = te := (srcTypeEq_iff _ _).mp heq
                                        subst htte; injection ht with htEq; subst htEq
                                        have hsc := ihc cond tenv env scratchBase .bool wC stk locs hc htc hm hlocs hlen hel hls
                                        rcases typeOf_sound_env callees selfIdx senv hsenv cond mem hmem tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                                        · rw [hevc] at hsc; dsimp only [stepSoundE] at hsc
                                          rcases hsc with ⟨gC, locs1, hpresC, hevWC⟩
                                          have hlocs1 := locsMatchEnv_of_preserve hlocs hpresC
                                          have hlen1 := hpresC.1.symm.trans hlen
                                          cases vc with
                                          | u32 _ => cases hvc
                                          | b flag =>
                                              cases flag with
                                              | true =>
                                                  have hst := iht thn tenv env scratchBase tt wT stk locs1 htC htt hm hlocs1 hlen1 hel hls
                                                  simp only [evalExprE, hevc]
                                                  have hpre : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, gC ≤ gas → evalInstrsE wenv mem gas (wC ++ [.ifI32 wT wE]) stk locs = evalInstrsE wenv mem gas wT stk locs1 := by
                                                    intro wenv hw gas hgas
                                                    rw [evalInstrsE_append, hevWC wenv hw gas hgas]; dsimp only
                                                    rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
                                                    cases evalInstrsE wenv mem gas wT stk locs1 <;> simp [evalInstrsE_nil]
                                                  cases hevt : evalExprE senv mem env thn with
                                                  | val vt =>
                                                      rw [hevt] at hst; dsimp only [stepSoundE] at hst ⊢
                                                      rcases hst with ⟨gT, locs2, hpresT, hevWT⟩
                                                      exact ⟨max gC gT, locs2, localsPreserve_trans hpresC hpresT, fun wenv hw gas hgas => by rw [hpre wenv hw gas (by omega), hevWT wenv hw gas (by omega)]⟩
                                                  | trap =>
                                                      rw [hevt] at hst; dsimp only [stepSoundE] at hst ⊢
                                                      rcases hst with ⟨gT, hevWT⟩
                                                      exact ⟨max gC gT, fun wenv hw gas hgas => by rw [hpre wenv hw gas (by omega), hevWT wenv hw gas (by omega)]⟩
                                                  | stuck => rw [hevt] at hst; exact hst
                                              | false =>
                                                  have hse := ihe els tenv env scratchBase tt wE stk locs1 heC hte hm hlocs1 hlen1 hel hls
                                                  simp only [evalExprE, hevc]
                                                  have hpre : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, gC ≤ gas → evalInstrsE wenv mem gas (wC ++ [.ifI32 wT wE]) stk locs = evalInstrsE wenv mem gas wE stk locs1 := by
                                                    intro wenv hw gas hgas
                                                    rw [evalInstrsE_append, hevWC wenv hw gas hgas]; dsimp only
                                                    rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                                    cases evalInstrsE wenv mem gas wE stk locs1 <;> simp [evalInstrsE_nil]
                                                  cases heve : evalExprE senv mem env els with
                                                  | val ve =>
                                                      rw [heve] at hse; dsimp only [stepSoundE] at hse ⊢
                                                      rcases hse with ⟨gE, locs2, hpresE, hevWE⟩
                                                      exact ⟨max gC gE, locs2, localsPreserve_trans hpresC hpresE, fun wenv hw gas hgas => by rw [hpre wenv hw gas (by omega), hevWE wenv hw gas (by omega)]⟩
                                                  | trap =>
                                                      rw [heve] at hse; dsimp only [stepSoundE] at hse ⊢
                                                      rcases hse with ⟨gE, hevWE⟩
                                                      exact ⟨max gC gE, fun wenv hw gas hgas => by rw [hpre wenv hw gas (by omega), hevWE wenv hw gas (by omega)]⟩
                                                  | stuck => rw [heve] at hse; exact hse
                                        · rw [htrapC] at hsc; dsimp only [stepSoundE] at hsc
                                          rcases hsc with ⟨gC, hevWC⟩
                                          simp only [evalExprE, htrapC, stepSoundE]
                                          exact ⟨gC, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWC wenv hw gas hgas]⟩
                                      · cases ht
      | _ => simp [checkCert] at hcheck
  | cNot cS ih =>
      cases e with
      | notE sub =>
          simp only [checkCert] at hcheck
          cases hs : checkCert callees selfIdx env.length letLimit scratchBase totalLocals sub cS with
          | none => rw [hs] at hcheck; cases hcheck
          | some wS =>
              rw [hs] at hcheck; injection hcheck with hw; subst hw
              simp only [listAppend_eq]
              simp only [typeOf] at ht
              cases hts : typeOf callees selfIdx tenv sub with
              | none => rw [hts] at ht; cases ht
              | some ts =>
                  rw [hts] at ht; cases ts with
                  | u32 => cases ht
                  | bool =>
                      injection ht with htEq; subst htEq
                      have hss := ih sub tenv env scratchBase .bool wS stk locs hs hts hm hlocs hlen hel hls
                      rcases typeOf_sound_env callees selfIdx senv hsenv sub mem hmem tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrapS
                      · rw [hevs] at hss; dsimp only [stepSoundE] at hss
                        rcases hss with ⟨gS, locs1, hpresS, hevWS⟩
                        cases vs with
                        | u32 _ => cases hvs
                        | b flag =>
                            simp only [evalExprE, hevs, stepSoundE]
                            refine ⟨gS, locs1, hpresS, fun wenv hw gas hgas => ?_⟩
                            rw [evalInstrsE_append, hevWS wenv hw gas hgas]; dsimp only
                            rw [evalInstrsE_cons]; simp only [evalInstrE, evalInstrsE_nil]
                            cases flag <;> rfl
                      · rw [htrapS] at hss; dsimp only [stepSoundE] at hss
                        rcases hss with ⟨gS, hevWS⟩
                        simp only [evalExprE, htrapS, stepSoundE]
                        exact ⟨gS, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWS wenv hw gas hgas]⟩
      | _ => simp [checkCert] at hcheck
  | cSimpleBin cL cR ihl ihr =>
      cases e with
      | binE op l r =>
          simp only [checkCert] at hcheck
          cases hwop : simpleBinWasm op with
          | none => rw [hwop] at hcheck; cases hcheck
          | some wop =>
              rw [hwop] at hcheck
              cases hl : checkCert callees selfIdx env.length letLimit scratchBase totalLocals l cL with
              | none => rw [hl] at hcheck; cases hcheck
              | some wL =>
                  rw [hl] at hcheck
                  cases hr : checkCert callees selfIdx env.length letLimit scratchBase totalLocals r cR with
                  | none => rw [hr] at hcheck; cases hcheck
                  | some wR =>
                      rw [hr] at hcheck; injection hcheck with hw; subst hw
                      simp only [listAppend_eq]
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
                                  subst htrEq; injection ht with htEq; subst htEq
                                  have hsl := ihl l tenv env scratchBase (binOpLhsType op) wL stk locs hl htl hm hlocs hlen hel hls
                                  rcases typeOf_sound_env callees selfIdx senv hsenv l mem hmem tenv env (binOpLhsType op) htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                  · rw [hevl] at hsl; dsimp only [stepSoundE] at hsl
                                    rcases hsl with ⟨gL, locs1, hpresL, hevWL⟩
                                    have hlocs1 := locsMatchEnv_of_preserve hlocs hpresL
                                    have hlen1 := hpresL.1.symm.trans hlen
                                    have hsr := ihr r tenv env scratchBase (binOpLhsType op) wR (valToI32 vl :: stk) locs1 hr htr hm hlocs1 hlen1 hel hls
                                    rcases typeOf_sound_env callees selfIdx senv hsenv r mem hmem tenv env (binOpLhsType op) htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                    · rw [hevr] at hsr; dsimp only [stepSoundE] at hsr
                                      rcases hsr with ⟨gR, locs2, hpresR, hevWR⟩
                                      have hstep : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, max gL gR ≤ gas →
                                          evalInstrsE wenv mem gas (wL ++ (wR ++ [wop])) stk locs =
                                          evalInstrsE wenv mem gas [wop] (valToI32 vr :: valToI32 vl :: stk) locs2 := by
                                        intro wenv hw gas hgas
                                        rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only
                                        rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]
                                      simp only [evalExprE, hevl, hevr]
                                      cases op with
                                      | checkedAdd | checkedSub | checkedMul => simp [simpleBinWasm] at hwop
                                      | checkedDiv =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          by_cases hb0 : b = 0
                                          · subst hb0; simp only [evalBinOp, Nat.beq_refl, ↓reduceIte, stepSoundE]
                                            refine ⟨max gL gR, fun wenv hw gas hgas => ?_⟩
                                            rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp [evalInstrE, valToI32]
                                          · have hbeq0 : Nat.beq b 0 = false := by cases h : Nat.beq b 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
                                            have hne : (b == 0) = false := beq_false_of_ne hb0
                                            simp only [evalBinOp, hbeq0, Bool.false_eq_true, ↓reduceIte, portable_quot, hne, stepSoundE]
                                            refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                            rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp [evalInstrE, valToI32, hne, evalInstrsE_nil]
                                      | checkedRem =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          by_cases hb0 : b = 0
                                          · subst hb0; simp only [evalBinOp, Nat.beq_refl, ↓reduceIte, stepSoundE]
                                            refine ⟨max gL gR, fun wenv hw gas hgas => ?_⟩
                                            rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp [evalInstrE, valToI32]
                                          · have hbeq0 : Nat.beq b 0 = false := by cases h : Nat.beq b 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
                                            have hne : (b == 0) = false := beq_false_of_ne hb0
                                            simp only [evalBinOp, hbeq0, Bool.false_eq_true, ↓reduceIte, portable_rem, hne, stepSoundE]
                                            refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                            rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp [evalInstrE, valToI32, hne, evalInstrsE_nil]
                                      | eqU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          by_cases h : a = b
                                          · subst h; simp [boolToNat]
                                          · have hbeq : Nat.beq a b = false := by cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
                                            simp [h, hbeq, boolToNat]
                                      | neU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          by_cases h : a = b
                                          · subst h; simp [boolToNat]
                                          · have hbeq : Nat.beq a b = false := by cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
                                            simp [h, hbeq, boolToNat]
                                      | ltU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          by_cases h : a < b
                                          · have hblt : Nat.blt a b = true := (nat_blt_true_iff _ _).mpr h; simp [h, hblt, boolToNat]
                                          · have hblt : Nat.blt a b = false := by cases hb : Nat.blt a b; rfl; exact absurd ((nat_blt_true_iff _ _).mp hb) h
                                            simp [h, hblt, boolToNat]
                                      | leU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          by_cases h : a ≤ b
                                          · have hble : Nat.ble a b = true := (nat_ble_true_iff _ _).mpr h; simp [h, hble, boolToNat]
                                          · have hble : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd ((nat_ble_true_iff _ _).mp hb) h
                                            simp [h, hble, boolToNat]
                                      | gtU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          by_cases h : b < a
                                          · have hblt : Nat.blt b a = true := (nat_blt_true_iff _ _).mpr h; simp [h, hblt, boolToNat]
                                          · have hblt : Nat.blt b a = false := by cases hb : Nat.blt b a; rfl; exact absurd ((nat_blt_true_iff _ _).mp hb) h
                                            simp [h, hblt, boolToNat]
                                      | geU32 =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | b _ => cases hvl | u32 a =>
                                          cases vr with | b _ => cases hvr | u32 b =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          by_cases h : b ≤ a
                                          · have hble : Nat.ble b a = true := (nat_ble_true_iff _ _).mpr h; simp [h, hble, boolToNat]
                                          · have hble : Nat.ble b a = false := by cases hb : Nat.ble b a; rfl; exact absurd ((nat_ble_true_iff _ _).mp hb) h
                                            simp [h, hble, boolToNat]
                                      | andBool =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | u32 _ => cases hvl | b b1 =>
                                          cases vr with | u32 _ => cases hvr | b b2 =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          cases b1 <;> cases b2 <;> rfl
                                      | orBool =>
                                          simp only [simpleBinWasm, Option.some.injEq] at hwop; subst hwop
                                          cases vl with | u32 _ => cases hvl | b b1 =>
                                          cases vr with | u32 _ => cases hvr | b b2 =>
                                          simp only [evalBinOp, stepSoundE]
                                          refine ⟨max gL gR, locs2, localsPreserve_trans hpresL hpresR, fun wenv hw gas hgas => ?_⟩
                                          rw [hstep wenv hw gas hgas, evalInstrsE_cons]; simp only [evalInstrE, valToI32, evalInstrsE_nil]
                                          cases b1 <;> cases b2 <;> rfl
                                    · rw [htrapR] at hsr; dsimp only [stepSoundE] at hsr
                                      rcases hsr with ⟨gR, hevWR⟩
                                      simp only [evalExprE, hevl, htrapR, stepSoundE]
                                      exact ⟨max gL gR, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only; rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]⟩
                                  · rw [htrapL] at hsl; dsimp only [stepSoundE] at hsl
                                    rcases hsl with ⟨gL, hevWL⟩
                                    simp only [evalExprE, htrapL, stepSoundE]
                                    exact ⟨gL, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas hgas]⟩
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
                cases hl : checkCert callees selfIdx env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert callees selfIdx env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf callees selfIdx tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht; split at ht
                            · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                              cases htr : typeOf callees selfIdx tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht; split at ht
                                  · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound_env callees selfIdx senv hsenv l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl; dsimp only [stepSoundE] at hsl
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
                                      rcases typeOf_sound_env callees selfIdx senv hsenv r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                      · rw [hevr] at hsr; dsimp only [stepSoundE] at hsr
                                        rcases hsr with ⟨gR, locs3, hpresR, hevWR⟩
                                        cases vr with | b _ => cases hvr | u32 b =>
                                        have hlen3 := hpresR.1.symm.trans hlen2
                                        have ht1Locs3 : locs3[t1]? = some a := by rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                        have hstep : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, max gL gR ≤ gas →
                                            evalInstrsE wenv mem gas (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .localGet t2, .i32Add, .localSet t3, .localGet t3, .localGet t1, .i32LtU, .ifVoid [.unreachable], .localGet t3])) stk locs =
                                            if a + b < u32Limit then WasmStep.ok ((a + b) :: stk) ((locs3.set t2 b).set t3 ((a + b) % u32Limit)) else WasmStep.trap := by
                                          intro wenv hw gas hgas
                                          rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only
                                          rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, hset1Eq]
                                          rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]
                                          exact evalInstrs_checkedAdd_tail wenv mem gas t1 t2 t3 a b stk locs3 hvl hvr ht12 ht23 (by omega) ht1Locs3
                                        simp only [evalExprE, hevl, hevr, evalBinOp]
                                        by_cases hsum : a + b < u32Limit
                                        · have hblt : Nat.blt (a + b) u32Limit = true := (nat_blt_true_iff _ _).mpr hsum
                                          simp only [hblt, ↓reduceIte, stepSoundE, valToI32]
                                          refine ⟨max gL gR, (locs3.set t2 b).set t3 ((a + b) % u32Limit), ?_, fun wenv hw gas hgas => by rw [hstep wenv hw gas hgas, if_pos hsum]⟩
                                          refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                          · intro i hi; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                          · intro i hli hsi; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli hsi]
                                        · have hblt : Nat.blt (a + b) u32Limit = false := by cases h : Nat.blt (a + b) u32Limit; rfl; exact absurd ((nat_blt_true_iff _ _).mp h) hsum
                                          simp only [hblt, Bool.false_eq_true, ↓reduceIte, stepSoundE]
                                          exact ⟨max gL gR, fun wenv hw gas hgas => by rw [hstep wenv hw gas hgas, if_neg hsum]⟩
                                      · rw [htrapR] at hsr; dsimp only [stepSoundE] at hsr; rcases hsr with ⟨gR, hevWR⟩
                                        simp only [evalExprE, hevl, htrapR, stepSoundE]
                                        exact ⟨max gL gR, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only; rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, hset1Eq]; rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]⟩
                                    · rw [htrapL] at hsl; dsimp only [stepSoundE] at hsl; rcases hsl with ⟨gL, hevWL⟩
                                      simp only [evalExprE, htrapL, stepSoundE]
                                      exact ⟨gL, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas hgas]⟩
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
                cases hl : checkCert callees selfIdx env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert callees selfIdx env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf callees selfIdx tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht; split at ht
                            · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                              cases htr : typeOf callees selfIdx tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht; split at ht
                                  · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound_env callees selfIdx senv hsenv l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl; dsimp only [stepSoundE] at hsl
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
                                      rcases typeOf_sound_env callees selfIdx senv hsenv r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                      · rw [hevr] at hsr; dsimp only [stepSoundE] at hsr
                                        rcases hsr with ⟨gR, locs3, hpresR, hevWR⟩
                                        cases vr with | b _ => cases hvr | u32 b =>
                                        have hlen3 := hpresR.1.symm.trans hlen2
                                        have ht1Locs3 : locs3[t1]? = some a := by rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                        have hstep : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, max gL gR ≤ gas →
                                            evalInstrsE wenv mem gas (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .localGet t2, .i32LtU, .ifVoid [.unreachable], .localGet t1, .localGet t2, .i32Sub])) stk locs =
                                            if b ≤ a then WasmStep.ok ((a - b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
                                          intro wenv hw gas hgas
                                          rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only
                                          rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, hset1Eq]
                                          rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]
                                          exact evalInstrs_checkedSub_tail wenv mem gas t1 t2 a b stk locs3 hvl hvr ht12 (by omega) ht1Locs3
                                        simp only [evalExprE, hevl, hevr, evalBinOp]
                                        by_cases hle' : b ≤ a
                                        · have hble : Nat.ble b a = true := (nat_ble_true_iff _ _).mpr hle'
                                          simp only [hble, ↓reduceIte, portable_sub, stepSoundE, valToI32]
                                          refine ⟨max gL gR, locs3.set t2 b, ?_, fun wenv hw gas hgas => by rw [hstep wenv hw gas hgas, if_pos hle']⟩
                                          refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                          · intro i hi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                          · intro i hli hsi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli hsi]
                                        · have hble : Nat.ble b a = false := by cases h : Nat.ble b a; rfl; exact absurd ((nat_ble_true_iff _ _).mp h) hle'
                                          simp only [hble, Bool.false_eq_true, ↓reduceIte, stepSoundE]
                                          exact ⟨max gL gR, fun wenv hw gas hgas => by rw [hstep wenv hw gas hgas, if_neg hle']⟩
                                      · rw [htrapR] at hsr; dsimp only [stepSoundE] at hsr; rcases hsr with ⟨gR, hevWR⟩
                                        simp only [evalExprE, hevl, htrapR, stepSoundE]
                                        exact ⟨max gL gR, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only; rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, hset1Eq]; rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]⟩
                                    · rw [htrapL] at hsl; dsimp only [stepSoundE] at hsl; rcases hsl with ⟨gL, hevWL⟩
                                      simp only [evalExprE, htrapL, stepSoundE]
                                      exact ⟨gL, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas hgas]⟩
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
                cases hl : checkCert callees selfIdx env.length letLimit scratchBase totalLocals l cL with
                | none => rw [hl] at hcheck; cases hcheck
                | some wL =>
                    rw [hl] at hcheck
                    cases hr : checkCert callees selfIdx env.length letLimit (t1 + 1) totalLocals r cR with
                    | none => rw [hr] at hcheck; cases hcheck
                    | some wR =>
                        rw [hr] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                        simp only [typeOf, binOpLhsType, binOpRetType] at ht
                        cases htl : typeOf callees selfIdx tenv l with
                        | none => rw [htl] at ht; cases ht
                        | some tl =>
                            rw [htl] at ht; dsimp only at ht; split at ht
                            · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                              cases htr : typeOf callees selfIdx tenv r with
                              | none => rw [htr] at ht; cases ht
                              | some tr =>
                                  rw [htr] at ht; dsimp only at ht; split at ht
                                  · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                                    injection ht with htEq; subst htEq
                                    have hsl := ihl l tenv env scratchBase .u32 wL stk locs hl htl hm hlocs hlen hel hls
                                    rcases typeOf_sound_env callees selfIdx senv hsenv l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                                    · rw [hevl] at hsl; dsimp only [stepSoundE] at hsl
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
                                      rcases typeOf_sound_env callees selfIdx senv hsenv r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                                      · rw [hevr] at hsr; dsimp only [stepSoundE] at hsr
                                        rcases hsr with ⟨gR, locs3, hpresR, hevWR⟩
                                        cases vr with | b _ => cases hvr | u32 b =>
                                        have hlen3 := hpresR.1.symm.trans hlen2
                                        have ht1Locs3 : locs3[t1]? = some a := by rw [← hpresR.2.2 t1 (by omega) (by omega)]; exact hset1At
                                        have hstep : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, max gL gR ≤ gas →
                                            evalInstrsE wenv mem gas (wL ++ Instr.localSet t1 :: (wR ++ [.localSet t2, .localGet t1, .ifVoid [.i32Const u32Max, .localGet t1, .i32DivU, .localGet t2, .i32LtU, .ifVoid [.unreachable]], .localGet t1, .localGet t2, .i32Mul])) stk locs =
                                            if a * b < u32Limit then WasmStep.ok ((a * b) :: stk) (locs3.set t2 b) else WasmStep.trap := by
                                          intro wenv hw gas hgas
                                          rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only
                                          rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, hset1Eq]
                                          rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]
                                          exact evalInstrs_checkedMul_tail wenv mem gas t1 t2 a b stk locs3 ht12 (by omega) ht1Locs3
                                        simp only [evalExprE, hevl, hevr, evalBinOp, portable_mul]
                                        by_cases hmul : a * b < u32Limit
                                        · have hblt : Nat.blt (a * b) u32Limit = true := (nat_blt_true_iff _ _).mpr hmul
                                          simp only [hblt, ↓reduceIte, stepSoundE, valToI32]
                                          refine ⟨max gL gR, locs3.set t2 b, ?_, fun wenv hw gas hgas => by rw [hstep wenv hw gas hgas, if_pos hmul]⟩
                                          refine ⟨by simp [hlen3, hlen], ?_, ?_⟩
                                          · intro i hi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.1 i hi, hset1Ne i (by omega), hpresL.2.1 i hi]
                                          · intro i hli hsi; rw [List.getElem?_set_ne (by omega), ← hpresR.2.2 i hli (by omega), hset1Ne i (by omega), hpresL.2.2 i hli hsi]
                                        · have hblt : Nat.blt (a * b) u32Limit = false := by cases h : Nat.blt (a * b) u32Limit; rfl; exact absurd ((nat_blt_true_iff _ _).mp h) hmul
                                          simp only [hblt, Bool.false_eq_true, ↓reduceIte, stepSoundE]
                                          exact ⟨max gL gR, fun wenv hw gas hgas => by rw [hstep wenv hw gas hgas, if_neg hmul]⟩
                                      · rw [htrapR] at hsr; dsimp only [stepSoundE] at hsr; rcases hsr with ⟨gR, hevWR⟩
                                        simp only [evalExprE, hevl, htrapR, stepSoundE]
                                        exact ⟨max gL gR, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas (by omega)]; dsimp only; rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, hset1Eq]; rw [evalInstrsE_append, hevWR wenv hw gas (by omega)]⟩
                                    · rw [htrapL] at hsl; dsimp only [stepSoundE] at hsl; rcases hsl with ⟨gL, hevWL⟩
                                      simp only [evalExprE, htrapL, stepSoundE]
                                      exact ⟨gL, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWL wenv hw gas hgas]⟩
                                  · cases ht
                            · cases ht
              · cases hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cConstFold n =>
      simp only [checkCert, ite_false_eq_true, nat_blt_true_iff] at hcheck
      split at hcheck
      · rename_i hguard; rcases hguard with ⟨hc, hnlt⟩
        have hcl := evalExprE_closed senv e hc mem env
        cases hev : evalExpr [] [] e with
        | val v =>
            rw [hev] at hcheck
            cases v with
            | u32 k =>
                simp only [nat_beq_true_iff] at hcheck; split at hcheck
                · rename_i hkn; subst hkn; injection hcheck with hw; subst hw
                  rw [hcl, hev]; simp only [stepSoundE, valToI32]
                  exact ⟨0, locs, localsPreserve_refl _ _ _ _, fun wenv _ gas _ => by rw [evalInstrsE_cons]; simp only [evalInstrE, hnlt, ↓reduceIte, evalInstrsE_nil]⟩
                · cases hcheck
            | b bv =>
                cases bv
                · simp only [Bool.false_eq_true, ↓reduceIte, nat_beq_true_iff] at hcheck
                  by_cases hbn : 0 = n
                  · simp only [hbn, ↓reduceIte] at hcheck; injection hcheck with hw; subst hw
                    rw [hcl, hev]; simp only [stepSoundE]
                    have hval : valToI32 (Val.b false) = n := by simpa [valToI32] using hbn
                    refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun wenv _ gas _ => ?_⟩
                    rw [evalInstrsE_cons]; simp only [evalInstrE, hnlt, ↓reduceIte, evalInstrsE_nil, hval]
                  · simp only [hbn, ↓reduceIte] at hcheck; cases hcheck
                · simp only [↓reduceIte, nat_beq_true_iff] at hcheck
                  by_cases hbn : 1 = n
                  · simp only [hbn, ↓reduceIte] at hcheck; injection hcheck with hw; subst hw
                    rw [hcl, hev]; simp only [stepSoundE]
                    have hval : valToI32 (Val.b true) = n := by simpa [valToI32] using hbn
                    refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun wenv _ gas _ => ?_⟩
                    rw [evalInstrsE_cons]; simp only [evalInstrE, hnlt, ↓reduceIte, evalInstrsE_nil, hval]
                  · simp only [hbn, ↓reduceIte] at hcheck; cases hcheck
        | trap => rw [hev] at hcheck; cases hcheck
        | stuck => rw [hev] at hcheck; cases hcheck
      · cases hcheck
  | cConstTrap =>
      simp only [checkCert] at hcheck
      split at hcheck
      · rename_i hc
        have hcl := evalExprE_closed senv e hc mem env
        cases hev : evalExpr [] [] e with
        | trap =>
            rw [hev] at hcheck; injection hcheck with hw; subst hw
            rw [hcl, hev]; simp only [stepSoundE]
            exact ⟨0, fun wenv _ gas _ => by rw [evalInstrsE_cons]; simp [evalInstrE]⟩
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
                    cases htl : typeOf callees selfIdx tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht; split at ht
                        · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound_env callees selfIdx senv hsenv l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl; cases vl with | b _ => cases hvl | u32 a =>
                            have halt : Nat.blt a u32Limit = true := (nat_blt_true_iff _ _).mpr hvl
                            simp only [evalExprE, hevl, evalBinOp, Nat.add_zero, halt, ↓reduceIte]; exact hsl
                          · rw [htrapL] at hsl; simp only [evalExprE, htrapL]; exact hsl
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
                    cases htr : typeOf callees selfIdx tenv r with
                    | none => rw [htr] at ht; cases ht
                    | some tr =>
                        rw [htr] at ht; dsimp only at ht; split at ht
                        · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                          have hsr := ih r tenv env scratchBase .u32 w stk locs hcheck htr hm hlocs hlen hel hls
                          rcases typeOf_sound_env callees selfIdx senv hsenv r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                          · rw [hevr] at hsr; cases vr with | b _ => cases hvr | u32 b =>
                            have hblt : Nat.blt b u32Limit = true := (nat_blt_true_iff _ _).mpr hvr
                            simp only [evalExprE, hevr, evalBinOp, Nat.zero_add, hblt, ↓reduceIte]; exact hsr
                          · rw [htrapR] at hsr; simp only [evalExprE, htrapR]; exact hsr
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
                    cases htl : typeOf callees selfIdx tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht; split at ht
                        · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound_env callees selfIdx senv hsenv l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl; cases vl with | b _ => cases hvl | u32 a =>
                            have h0le : Nat.ble 0 a = true := (nat_ble_true_iff 0 a).mpr (Nat.zero_le a)
                            simp only [evalExprE, hevl, evalBinOp, h0le, ↓reduceIte, portable_sub, Nat.sub_zero]; exact hsl
                          · rw [htrapL] at hsl; simp only [evalExprE, htrapL]; exact hsl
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
                    cases htl : typeOf callees selfIdx tenv l with
                    | none => rw [htl] at ht; cases ht
                    | some tl =>
                        rw [htl] at ht; dsimp only at ht; split at ht
                        · rename_i hleq; have htlEq : tl = .u32 := (srcTypeEq_iff _ _).mp hleq; subst htlEq
                          have hsl := ih l tenv env scratchBase .u32 w stk locs hcheck htl hm hlocs hlen hel hls
                          rcases typeOf_sound_env callees selfIdx senv hsenv l mem hmem tenv env .u32 htl hm with ⟨vl, hevl, hvl⟩ | htrapL
                          · rw [hevl] at hsl; cases vl with | b _ => cases hvl | u32 a =>
                            have halt : Nat.blt a u32Limit = true := (nat_blt_true_iff _ _).mpr hvl
                            simp only [evalExprE, hevl, evalBinOp, portable_mul, Nat.mul_one, halt, ↓reduceIte]; exact hsl
                          · rw [htrapL] at hsl; simp only [evalExprE, htrapL]; exact hsl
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
                    cases htr : typeOf callees selfIdx tenv r with
                    | none => rw [htr] at ht; cases ht
                    | some tr =>
                        rw [htr] at ht; dsimp only at ht; split at ht
                        · rename_i hreq; have htrEq : tr = .u32 := (srcTypeEq_iff _ _).mp hreq; subst htrEq
                          have hsr := ih r tenv env scratchBase .u32 w stk locs hcheck htr hm hlocs hlen hel hls
                          rcases typeOf_sound_env callees selfIdx senv hsenv r mem hmem tenv env .u32 htr hm with ⟨vr, hevr, hvr⟩ | htrapR
                          · rw [hevr] at hsr; cases vr with | b _ => cases hvr | u32 b =>
                            have hblt : Nat.blt b u32Limit = true := (nat_blt_true_iff _ _).mpr hvr
                            simp only [evalExprE, hevr, evalBinOp, portable_mul, Nat.one_mul, hblt, ↓reduceIte]; exact hsr
                          · rw [htrapR] at hsr; simp only [evalExprE, htrapR]; exact hsr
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
                  cases htt : typeOf callees selfIdx tenv thn with
                  | none => rw [htt] at ht; cases ht
                  | some tt =>
                      rw [htt] at ht
                      cases hte : typeOf callees selfIdx tenv els with
                      | none => rw [hte] at ht; cases ht
                      | some te =>
                          rw [hte] at ht; dsimp only at ht; split at ht
                          · injection ht with htEq; subst htEq
                            simp only [evalExprE]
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
                  cases htt : typeOf callees selfIdx tenv thn with
                  | none => rw [htt] at ht; cases ht
                  | some tt =>
                      rw [htt] at ht
                      cases hte : typeOf callees selfIdx tenv els with
                      | none => rw [hte] at ht; cases ht
                      | some te =>
                          rw [hte] at ht; dsimp only at ht; split at ht
                          · rename_i heq; have htte : tt = te := (srcTypeEq_iff _ _).mp heq; subst htte
                            injection ht with htEq; subst htEq
                            simp only [evalExprE]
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
              cases hts : typeOf callees selfIdx tenv sub with
              | none => rw [hts] at ht; cases ht
              | some ts =>
                  rw [hts] at ht; cases ts with
                  | u32 => cases ht
                  | bool =>
                      have hss := ih sub tenv env scratchBase .bool w stk locs hcheck hts hm hlocs hlen hel hls
                      rcases typeOf_sound_env callees selfIdx senv hsenv sub mem hmem tenv env .bool hts hm with ⟨vs, hevs, hvs⟩ | htrapS
                      · rw [hevs] at hss; cases vs with | u32 _ => cases hvs | b flag =>
                        cases flag <;> simp only [evalExprE, hevs] <;> exact hss
                      · rw [htrapS] at hss; simp only [evalExprE, htrapS]; exact hss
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
                      · cases hc : checkCert callees selfIdx env.length letLimit scratchBase totalLocals cond cS with
                        | none => rw [hc] at hcheck; cases hcheck
                        | some wC =>
                            rw [hc] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                            simp only [typeOf] at ht
                            cases htc : typeOf callees selfIdx tenv cond with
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
                                            rcases typeOf_sound_env callees selfIdx senv hsenv cond mem hmem tenv env .bool htc hm with ⟨vc, hevc, hvc⟩ | htrapC
                                            · rw [hevc] at hsc; dsimp only [stepSoundE] at hsc
                                              rcases hsc with ⟨gC, locs1, hpresC, hevWC⟩
                                              cases vc with | u32 _ => cases hvc | b flag =>
                                              have hlocV : locs1[idx + 1]? = some (valToI32 (Val.b bv)) :=
                                                (locsMatchEnv_of_preserve hlocs hpresC).2 idx (Val.b bv) hvv
                                              have hstep : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, gC ≤ gas →
                                                  evalInstrsE wenv mem gas (wC ++ [.localGet (idx + 1), .i32Or]) stk locs =
                                                  WasmStep.ok (valToI32 (Val.b (flag || bv)) :: stk) locs1 := by
                                                intro wenv hw gas hgas
                                                rw [evalInstrsE_append, hevWC wenv hw gas hgas]; dsimp only
                                                rw [evalInstrsE_cons]; simp only [evalInstrE, hlocV]
                                                rw [evalInstrsE_cons]; simp only [evalInstrE, evalInstrsE_nil]
                                                cases flag <;> cases bv <;> rfl
                                              cases flag with
                                              | true =>
                                                  simp only [evalExprE, hevc, stepSoundE]
                                                  exact ⟨gC, locs1, hpresC, fun wenv hw gas hgas => by simpa using hstep wenv hw gas hgas⟩
                                              | false =>
                                                  simp only [evalExprE, hevc, hvv, stepSoundE]
                                                  exact ⟨gC, locs1, hpresC, fun wenv hw gas hgas => by simpa using hstep wenv hw gas hgas⟩
                                            · rw [htrapC] at hsc; dsimp only [stepSoundE] at hsc
                                              rcases hsc with ⟨gC, hevWC⟩
                                              simp only [evalExprE, htrapC, stepSoundE]
                                              exact ⟨gC, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWC wenv hw gas hgas]⟩
                      · cases hcheck
                  | _ => simp [checkCert] at hcheck
          | _ => simp [checkCert] at hcheck
      | _ => simp [checkCert] at hcheck
  | cMemLen =>
      cases e with
      | memLen =>
          simp only [checkCert] at hcheck; injection hcheck with hw; subst hw
          simp only [evalExprE, hmem.1, ↓reduceIte, stepSoundE, valToI32]
          refine ⟨0, locs, localsPreserve_refl _ _ _ _, fun wenv _ gas _ => ?_⟩
          rw [evalInstrsE_cons]; simp only [evalInstrE, hlocs.1, evalInstrsE_nil]
      | _ => simp [checkCert] at hcheck
  | cLoadByte t1 cIdx ih =>
      cases e with
      | loadByte idxE =>
          simp only [checkCert, ite_false_eq_true, nat_ble_true_iff, nat_blt_true_iff] at hcheck
          split at hcheck
          · rename_i hguard; rcases hguard with ⟨ht1ge, ht1lt⟩
            cases hi : checkCert callees selfIdx env.length letLimit scratchBase totalLocals idxE cIdx with
            | none => rw [hi] at hcheck; cases hcheck
            | some wIdx =>
                rw [hi] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                simp only [typeOf] at ht
                cases hti : typeOf callees selfIdx tenv idxE with
                | none => rw [hti] at ht; cases ht
                | some ti =>
                    rw [hti] at ht; cases ti with
                    | bool => cases ht
                    | u32 =>
                        injection ht with htEq; subst htEq
                        have hsi := ih idxE tenv env scratchBase .u32 wIdx stk locs hi hti hm hlocs hlen hel hls
                        rcases typeOf_sound_env callees selfIdx senv hsenv idxE mem hmem tenv env .u32 hti hm with ⟨vi, hevi, hvi⟩ | htrapI
                        · rw [hevi] at hsi; dsimp only [stepSoundE] at hsi
                          rcases hsi with ⟨gI, locs1, hpresI, hevW⟩
                          cases vi with | b _ => cases hvi | u32 idx =>
                          have hlen1 := hpresI.1.symm.trans hlen
                          have hset1 := setLocal_spec (locs := locs1) (idx := t1) (v := idx) (by omega)
                          rcases hset1 with ⟨hset1Eq, hset1Len, hset1At, hset1Ne⟩
                          have hloc0 : (locs1.set t1 idx)[0]? = some mem.length := by
                            rw [hset1Ne 0 (by omega)]; exact (locsMatchEnv_of_preserve hlocs hpresI).1
                          have hpre : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, gI ≤ gas →
                              evalInstrsE wenv mem gas (wIdx ++ [.localSet t1, .localGet t1, .localGet 0, .i32GeU, .ifVoid [.unreachable], .localGet t1, .i32Load8U]) stk locs =
                              evalInstrsE wenv mem gas [.ifVoid [.unreachable], .localGet t1, .i32Load8U] (boolToNat (decide (idx ≥ mem.length)) :: stk) (locs1.set t1 idx) := by
                            intro wenv hw gas hgas
                            rw [evalInstrsE_append, hevW wenv hw gas hgas]; dsimp only
                            rw [evalInstrsE_cons]; simp only [evalInstrE, valToI32, hset1Eq]
                            rw [evalInstrsE_cons]; simp only [evalInstrE, hset1At]
                            rw [evalInstrsE_cons]; simp only [evalInstrE, hloc0]
                            rw [evalInstrsE_cons]; simp only [evalInstrE]
                          by_cases hlt : idx < mem.length
                          · have hget : mem[idx]? = some mem[idx] := List.getElem?_eq_getElem hlt
                            have hb : mem[idx] < 256 := hmem.2 idx mem[idx] hget
                            have hnge : ¬(idx ≥ mem.length) := by omega
                            have hcond : boolToNat (decide (idx ≥ mem.length)) = 0 := by simp [hnge, boolToNat]
                            simp only [evalExprE, hevi, hget, hb, ↓reduceIte, stepSoundE, valToI32]
                            refine ⟨gI, locs1.set t1 idx, ?_, fun wenv hw gas hgas => ?_⟩
                            · refine ⟨by simp [hlen1, hlen], fun i hi' => by rw [hset1Ne i (by omega), hpresI.2.1 i hi'], fun i hli hsi' => by rw [hset1Ne i (by omega), hpresI.2.2 i hli hsi']⟩
                            · rw [hpre wenv hw gas hgas, hcond]
                              rw [evalInstrsE_cons]; simp only [evalInstrE, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                              rw [evalInstrsE_cons]; simp only [evalInstrE, hset1At]
                              rw [evalInstrsE_cons]; simp only [evalInstrE, hget, evalInstrsE_nil]
                          · have hge : idx ≥ mem.length := by omega
                            have hget : mem[idx]? = none := List.getElem?_eq_none hge
                            have hcond : boolToNat (decide (idx ≥ mem.length)) = 1 := by simp [hge, boolToNat]
                            simp only [evalExprE, hevi, hget, stepSoundE]
                            refine ⟨gI, fun wenv hw gas hgas => ?_⟩
                            rw [hpre wenv hw gas hgas, hcond]
                            rw [evalInstrsE_cons]; simp only [evalInstrE, show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
                            rw [evalInstrsE_cons]; simp only [evalInstrE]
                        · rw [htrapI] at hsi; dsimp only [stepSoundE] at hsi; rcases hsi with ⟨gI, hevW⟩
                          simp only [evalExprE, htrapI, stepSoundE]
                          exact ⟨gI, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevW wenv hw gas hgas]⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cCall calleeIdx cArg iha =>
      cases e with
      | call idx argE =>
          simp only [checkCert, listAppend_eq, ite_false_eq_true, nat_beq_true_iff, nat_blt_true_iff] at hcheck
          split at hcheck
          · rename_i hguard; rcases hguard with ⟨hidxEq, hidxLt⟩
            subst hidxEq
            cases hca : checkCert callees selfIdx env.length letLimit scratchBase totalLocals argE cArg with
            | none => rw [hca] at hcheck; cases hcheck
            | some wArg =>
                rw [hca] at hcheck; dsimp only at hcheck
                injection hcheck with hw; subst hw
                simp only [typeOf, listGet_eq] at ht
                split at ht
                · rename_i callee hif
                  split at hif
                  · rename_i _hlt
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
                                  rcases hsenv idx callee ta hidxLt hif hp with ⟨sfn, hsfn, hstyp⟩
                                  have hsArg := iha argE tenv env scratchBase ta wArg (mem.length :: stk) locs
                                    hca hta hm hlocs hlen hel hls
                                  rcases typeOf_sound_env callees selfIdx senv hsenv argE mem hmem tenv env ta hta hm with ⟨va, heva, hva⟩ | htrapA
                                  · rw [heva] at hsArg; dsimp only [stepSoundE] at hsArg
                                    rcases hsArg with ⟨gA, locs1, hpres1, hevA⟩
                                    rcases hstyp va hva with ⟨vr, hevr, hvr⟩ | htrapC
                                    · simp only [evalExprE, heva, hsfn, hevr, stepSoundE]
                                      refine ⟨gA, locs1, hpres1, fun wenv hw gas hgas => ?_⟩
                                      rcases hw idx callee ta hidxLt hif hp sfn hsfn va hva with ⟨wfn, hwfn, hweq⟩
                                      rw [evalInstrsE_cons]; simp only [evalInstrE, hlocs.1]
                                      rw [evalInstrsE_append, hevA wenv hw gas hgas]; dsimp only
                                      rw [evalInstrsE_cons]; simp only [evalInstrE, hwfn, hweq, hevr, outcomeToWasm, evalInstrsE_nil]
                                    · simp only [evalExprE, heva, hsfn, htrapC, stepSoundE]
                                      refine ⟨gA, fun wenv hw gas hgas => ?_⟩
                                      rcases hw idx callee ta hidxLt hif hp sfn hsfn va hva with ⟨wfn, hwfn, hweq⟩
                                      rw [evalInstrsE_cons]; simp only [evalInstrE, hlocs.1]
                                      rw [evalInstrsE_append, hevA wenv hw gas hgas]; dsimp only
                                      rw [evalInstrsE_cons]; simp only [evalInstrE, hwfn, hweq, htrapC, outcomeToWasm]
                                  · rw [htrapA] at hsArg; dsimp only [stepSoundE] at hsArg
                                    rcases hsArg with ⟨gA, hevA⟩
                                    simp only [evalExprE, htrapA, stepSoundE]
                                    refine ⟨gA, fun wenv hw gas hgas => ?_⟩
                                    rw [evalInstrsE_cons]; simp only [evalInstrE, hlocs.1]
                                    rw [evalInstrsE_append, hevA wenv hw gas hgas]
                                · cases ht
                  · cases hif
                · cases ht
          · cases hcheck
      | _ => simp [checkCert] at hcheck
  | cForLoop tFuel cInit cFuel cCond cStep ihi ihf ihc ihs =>
      cases e with
      | forLoop initE fuelE condE stepE =>
          simp only [checkCert, ite_false_eq_true, nat_blt_true_iff, nat_ble_true_iff] at hcheck
          split at hcheck
          · rename_i hguard; rcases hguard with ⟨haccLt, haccTot, htfGe, htfLt⟩
            cases hi : checkCert callees selfIdx env.length letLimit scratchBase totalLocals initE cInit with
            | none => rw [hi] at hcheck; cases hcheck
            | some wInit =>
                rw [hi] at hcheck
                cases hf : checkCert callees selfIdx env.length letLimit scratchBase totalLocals fuelE cFuel with
                | none => rw [hf] at hcheck; cases hcheck
                | some wFuel =>
                    rw [hf] at hcheck
                    cases hc : checkCert callees selfIdx (env.length + 1) letLimit (tFuel + 1) totalLocals condE cCond with
                    | none => rw [hc] at hcheck; cases hcheck
                    | some wCond =>
                        rw [hc] at hcheck
                        cases hs : checkCert callees selfIdx (env.length + 1) letLimit (tFuel + 1) totalLocals stepE cStep with
                        | none => rw [hs] at hcheck; cases hcheck
                        | some wStep =>
                            rw [hs] at hcheck; injection hcheck with hw; subst hw; simp only [listAppend_eq]
                            simp only [typeOf] at ht
                            cases hti : typeOf callees selfIdx tenv initE with
                            | none => rw [hti] at ht; cases ht
                            | some ti =>
                                rw [hti] at ht; cases ti with | bool => cases ht | u32 =>
                                cases htf : typeOf callees selfIdx tenv fuelE with
                                | none => rw [htf] at ht; cases ht
                                | some tf =>
                                    rw [htf] at ht; cases tf with | bool => cases ht | u32 =>
                                    dsimp only at ht; rw [listSnoc_eq] at ht
                                    cases htc : typeOf callees selfIdx (tenv ++ [.u32]) condE with
                                    | none => rw [htc] at ht; cases ht
                                    | some tc =>
                                        rw [htc] at ht; cases tc with | u32 => cases ht | bool =>
                                        cases hts : typeOf callees selfIdx (tenv ++ [.u32]) stepE with
                                        | none => rw [hts] at ht; cases ht
                                        | some ts =>
                                            rw [hts] at ht; cases ts with | bool => cases ht | u32 =>
                                            injection ht with htEq; subst htEq
                                            have hsi := ihi initE tenv env scratchBase .u32 wInit stk locs hi hti hm hlocs hlen hel hls
                                            rcases typeOf_sound_env callees selfIdx senv hsenv initE mem hmem tenv env .u32 hti hm with ⟨vi, hevi, hvi⟩ | htrapI
                                            · rw [hevi] at hsi; dsimp only [stepSoundE] at hsi
                                              rcases hsi with ⟨gI, locs1, hpresI, hevWI⟩
                                              cases vi with | b _ => cases hvi | u32 acc0 =>
                                              have hlen1 := hpresI.1.symm.trans hlen
                                              have hlocs1 := locsMatchEnv_of_preserve hlocs hpresI
                                              have hsf := ihf fuelE tenv env scratchBase .u32 wFuel (acc0 :: stk) locs1 hf htf hm hlocs1 hlen1 hel hls
                                              rcases typeOf_sound_env callees selfIdx senv hsenv fuelE mem hmem tenv env .u32 htf hm with ⟨vf, hevf, hvf⟩ | htrapF
                                              · rw [hevf] at hsf; dsimp only [stepSoundE] at hsf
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
                                                    stepSoundE callees selfIdx senv mem (env.length + 1) letLimit (tFuel + 1) wCond stk l (evalExprE senv mem (env ++ [.u32 a]) condE) := by
                                                  intro a l ha hlmL hlenL
                                                  have hc' : checkCert callees selfIdx (env ++ [Val.u32 a]).length letLimit (tFuel + 1) totalLocals condE cCond = some wCond := by simpa using hc
                                                  have := ihc condE (tenv ++ [.u32]) (env ++ [.u32 a]) (tFuel + 1) .bool wCond stk l hc' htc (envMatches_append (t := .u32) (v := .u32 a) hm ha) hlmL hlenL (by simp; omega) (by omega)
                                                  simpa using this
                                                have hStepAll : ∀ (a : Nat) (l : List Nat), a < u32Limit → locsMatchEnv mem (env ++ [.u32 a]) l → l.length = totalLocals →
                                                    stepSoundE callees selfIdx senv mem (env.length + 1) letLimit (tFuel + 1) wStep stk l (evalExprE senv mem (env ++ [.u32 a]) stepE) := by
                                                  intro a l ha hlmL hlenL
                                                  have hs' : checkCert callees selfIdx (env ++ [Val.u32 a]).length letLimit (tFuel + 1) totalLocals stepE cStep = some wStep := by simpa using hs
                                                  have := ihs stepE (tenv ++ [.u32]) (env ++ [.u32 a]) (tFuel + 1) .u32 wStep stk l hs' hts (envMatches_append (t := .u32) (v := .u32 a) hm ha) hlmL hlenL (by simp; omega) (by omega)
                                                  simpa using this
                                                have hCondTy : ∀ a, a < u32Limit → (∃ b, evalExprE senv mem (env ++ [.u32 a]) condE = .val (.b b)) ∨ evalExprE senv mem (env ++ [.u32 a]) condE = .trap := by
                                                  intro a ha
                                                  rcases typeOf_sound_env callees selfIdx senv hsenv condE mem hmem (tenv ++ [.u32]) (env ++ [.u32 a]) .bool htc (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vc, hevc, hvc⟩ | htr
                                                  · cases vc with | u32 _ => cases hvc | b fl => left; exact ⟨fl, hevc⟩
                                                  · right; exact htr
                                                have hStepTy : ∀ a, a < u32Limit → (∃ a', evalExprE senv mem (env ++ [.u32 a]) stepE = .val (.u32 a') ∧ a' < u32Limit) ∨ evalExprE senv mem (env ++ [.u32 a]) stepE = .trap := by
                                                  intro a ha
                                                  rcases typeOf_sound_env callees selfIdx senv hsenv stepE mem hmem (tenv ++ [.u32]) (env ++ [.u32 a]) .u32 hts (envMatches_append (t := .u32) (v := .u32 a) hm ha) with ⟨vs, hevs, hvs⟩ | htr
                                                  · cases vs with | b _ => cases hvs | u32 a' => left; exact ⟨a', hevs, hvs⟩
                                                  · right; exact htr
                                                have hLoop := evalLoop_wasm_sound callees selfIdx senv mem env letLimit scratchBase tFuel totalLocals condE stepE wCond wStep stk haccLt hls htfGe htfLt hCondAll hStepAll hCondTy hStepTy fuel0 acc0 locs4 hvf hvi hlm4 hlen4 htf4
                                                let loopBody :=
                                                  [.localGet tFuel, .i32Eqz, .brIf 1] ++ wCond ++
                                                  [.i32Eqz, .brIf 1] ++ wStep ++
                                                  [.localSet (env.length + 1), .localGet tFuel, .i32Const 1, .i32Sub, .localSet tFuel, .br 0]
                                                have hpre : ∀ wenv (hw : calleeAgreeFixed callees selfIdx mem senv wenv) gas, max gI gF ≤ gas →
                                                    evalInstrsE wenv mem gas (wInit ++ (wFuel ++ [.localSet tFuel, .localSet (env.length + 1), .blockVoid [.loopVoid loopBody], .localGet (env.length + 1)])) stk locs =
                                                    evalInstrsE wenv mem gas [.blockVoid [.loopVoid loopBody], .localGet (env.length + 1)] stk locs4 := by
                                                  intro wenv hw gas hgas
                                                  rw [evalInstrsE_append, hevWI wenv hw gas (by omega)]; dsimp only [valToI32]
                                                  rw [evalInstrsE_append, hevWF wenv hw gas (by omega)]; dsimp only [valToI32]
                                                  rw [evalInstrsE_cons]; simp only [evalInstrE, hsetFEq]
                                                  dsimp only [locs3, locs4] at hsetAEq ⊢
                                                  rw [evalInstrsE_cons]; simp only [evalInstrE, hsetAEq]
                                                simp only [evalExprE, hevi, hevf]
                                                cases hres : evalLoop fuel0 acc0
                                                    (fun a => evalExprE senv mem (env ++ [.u32 a]) condE)
                                                    (fun a => evalExprE senv mem (env ++ [.u32 a]) stepE) with
                                                | val rv =>
                                                    rw [hres] at hLoop
                                                    cases rv with
                                                    | b _ => exact False.elim hLoop
                                                    | u32 res =>
                                                        rcases hLoop with ⟨gL, locs5, hpresL, hresAt, hevL⟩
                                                        simp only [stepSoundE, valToI32]
                                                        refine ⟨max (max gI gF) gL, locs5, localsPreserve_trans hpres04 hpresL, fun wenv hw gas hgas => ?_⟩
                                                        have hpre' := hpre wenv hw gas (by omega)
                                                        simp only [loopBody, List.append_assoc, List.cons_append, List.nil_append] at hpre' hevL ⊢
                                                        rw [hpre']
                                                        rw [evalInstrsE_cons]; simp only [evalInstrE]
                                                        rw [evalInstrsE_cons, hevL wenv hw gas (by omega)]; dsimp only
                                                        rw [evalInstrsE_cons]; simp only [evalInstrE, hresAt, evalInstrsE_nil]
                                                | trap =>
                                                    rw [hres] at hLoop
                                                    rcases hLoop with ⟨gL, hevL⟩
                                                    simp only [stepSoundE]
                                                    refine ⟨max (max gI gF) gL, fun wenv hw gas hgas => ?_⟩
                                                    have hpre' := hpre wenv hw gas (by omega)
                                                    simp only [loopBody, List.append_assoc, List.cons_append, List.nil_append] at hpre' hevL ⊢
                                                    rw [hpre']
                                                    rw [evalInstrsE_cons]; simp only [evalInstrE]
                                                    rw [evalInstrsE_cons, hevL wenv hw gas (by omega)]
                                                | stuck => rw [hres] at hLoop; exact hLoop
                                              · rw [htrapF] at hsf; dsimp only [stepSoundE] at hsf; rcases hsf with ⟨gF, hevWF⟩
                                                simp only [evalExprE, hevi, htrapF, stepSoundE]
                                                exact ⟨max gI gF, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWI wenv hw gas (by omega)]; dsimp only [valToI32]; rw [evalInstrsE_append, hevWF wenv hw gas (by omega)]⟩
                                            · rw [htrapI] at hsi; dsimp only [stepSoundE] at hsi; rcases hsi with ⟨gI, hevWI⟩
                                              simp only [evalExprE, htrapI, stepSoundE]
                                              exact ⟨gI, fun wenv hw gas hgas => by rw [evalInstrsE_append, hevWI wenv hw gas hgas]⟩
          · cases hcheck
      | _ => simp [checkCert] at hcheck



/-- Function-level soundness relative to a callee environment. -/
theorem checkFunc_sound_env
    (callees : List SrcFunc) (selfIdx : Nat) (senv : SrcCalleeEnv)
    (hsenv : srcCalleeTyped callees selfIdx senv)
    (src : SrcFunc) (wf : WasmFunc) (cert : Cert) (mem : List Nat) (args : List Val)
    (hcheck : checkFunc callees selfIdx src wf cert = true)
    (hmem : validMem mem)
    (hargs : envMatches src.paramTypes args) :
    ((∃ v, evalExprE senv mem args src.body = .val v ∧ valHasType v src.retType) ∨
      evalExprE senv mem args src.body = .trap) ∧
    (wf.numParams = src.paramTypes.length) ∧
    ∃ minGas, ∀ wenv, calleeAgreeFixed callees selfIdx mem senv wenv →
      ∀ gas, minGas ≤ gas →
        (match evalInstrsE wenv mem gas wf.body [] (mem.length :: args.map valToI32 ++ List.replicate wf.numExtraLocals 0) with
         | .ok [res] _ => WasmOutcome.val res
         | .trap => WasmOutcome.trap
         | _ => WasmOutcome.stuck) = outcomeToWasm (evalExprE senv mem args src.body) := by
  unfold checkFunc at hcheck
  dsimp only at hcheck
  simp only [listLen_eq, ite_false_eq_true, nat_beq_true_iff] at hcheck
  rcases hcheck with ⟨⟨hnp, hreq⟩, hcheck⟩
  have hle : 1 + src.paramTypes.length + maxLetDepth src.body ≤ 1 + wf.numParams + wf.numExtraLocals := by
    rw [hreq]; exact letLimit_le_requiredTotalLocals _ _
  cases ht : typeOf callees selfIdx src.paramTypes src.body with
  | none => rw [ht] at hcheck; cases hcheck
  | some rt =>
      rw [ht] at hcheck; dsimp only at hcheck
      simp only [ite_false_eq_true, srcTypeEq_iff] at hcheck
      rcases hcheck with ⟨hrtEq, hcheck⟩
      subst hrtEq
      cases hc : checkCert callees selfIdx src.paramTypes.length (1 + src.paramTypes.length + maxLetDepth src.body)
          (1 + src.paramTypes.length + maxLetDepth src.body) (1 + wf.numParams + wf.numExtraLocals)
          src.body cert with
      | none => rw [hc] at hcheck; cases hcheck
      | some wS =>
          rw [hc] at hcheck; dsimp only at hcheck
          have hbodyEq : wf.body = wS := instrsEqFuel_eq 100000 wf.body wS hcheck
          have hlenArgs : args.length = src.paramTypes.length := hargs.1.symm
          let initLocs := mem.length :: args.map valToI32 ++ List.replicate wf.numExtraLocals 0
          have hlocs : locsMatchEnv mem args initLocs := by
            refine ⟨rfl, ?_⟩
            intro i v hv
            have hi : i < args.length := by
              cases Nat.lt_or_ge i args.length with
              | inl h => exact h
              | inr hge => rw [List.getElem?_eq_none hge] at hv; cases hv
            have hlt : i < (args.map valToI32).length := by simp [hi]
            dsimp [initLocs]; rw [List.getElem?_append_left hlt, List.getElem?_map, hv]; rfl
          have hinitLen : initLocs.length = 1 + wf.numParams + wf.numExtraLocals := by
            simp [initLocs, hlenArgs, hnp]; omega
          have hc' : checkCert callees selfIdx args.length (1 + src.paramTypes.length + maxLetDepth src.body)
              (1 + src.paramTypes.length + maxLetDepth src.body) (1 + wf.numParams + wf.numExtraLocals)
              src.body cert = some wS := by simpa [hlenArgs] using hc
          have hty := typeOf_sound_env callees selfIdx senv hsenv src.body mem hmem src.paramTypes args src.retType ht hargs
          have hsound := checkCert_sound_env callees selfIdx senv hsenv mem hmem src.body cert src.paramTypes args
            (1 + src.paramTypes.length + maxLetDepth src.body)
            (1 + src.paramTypes.length + maxLetDepth src.body)
            (1 + wf.numParams + wf.numExtraLocals)
            src.retType wS [] initLocs hc' ht hargs hlocs hinitLen (by omega) (Nat.le_refl _) hle
          refine ⟨hty, hnp, ?_⟩
          cases hev : evalExprE senv mem args src.body with
          | val v =>
              rw [hev] at hsound; dsimp only [stepSoundE] at hsound
              rcases hsound with ⟨minGas, locs', _, hevW⟩
              refine ⟨minGas, fun wenv hw gas hgas => ?_⟩
              rw [hbodyEq]
              dsimp only [initLocs] at hevW
              rw [hevW wenv hw gas hgas]; rfl
          | trap =>
              rw [hev] at hsound; dsimp only [stepSoundE] at hsound
              rcases hsound with ⟨minGas, hevW⟩
              refine ⟨minGas, fun wenv hw gas hgas => ?_⟩
              rw [hbodyEq]
              dsimp only [initLocs] at hevW
              rw [hevW wenv hw gas hgas]; rfl
          | stuck => rw [hev] at hsound; exact False.elim hsound


end OneCheckerWasm.ProgV23
