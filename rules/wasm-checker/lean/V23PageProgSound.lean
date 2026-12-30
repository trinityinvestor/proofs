import V23PageCertSound
import V23EvalCallEquiv

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.ProgV23

/-! ## Page-faithful Whole-Program Soundness (1 page = 65536 bytes) -/

theorem helpers_sound_page (src : SrcModule) (m : WasmModule) (helperCerts : List Cert)
    (mem : List Nat) (hmemP : validMemPage mem)
    (hspec : ∀ i, i < src.helpers.length →
      ∃ sf wf c, src.helpers[i]? = some sf ∧ m.helpers[i]? = some wf ∧ helperCerts[i]? = some c ∧
        checkFunc src.helpers i sf wf c = true) :
    ∀ k, k ≤ src.helpers.length →
      srcCalleeTyped src.helpers k (buildSrcEnv mem src.helpers) ∧
      ∃ G, ∀ c, k ≤ c + 1 → ∀ gas, G ≤ gas →
        calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers)
          (m.helpers.map (wasmCalleeAtP m.helpers mem c gas)) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨fun i _ _ hi => by omega, 0, fun _ _ _ _ i _ _ hi => by omega⟩
  | succ k ih =>
      intro hkLe
      rcases ih (by omega) with ⟨hsenv_k, Gk, hGk⟩
      rcases hspec k (by omega) with ⟨sfk, wfk, ck, hsfk, hwfk, _, hcheckk⟩
      have htk := checkFunc_typeOf_some src.helpers k sfk wfk ck hcheckk
      have hsfnk := buildSrcEnv_get mem src.helpers k sfk hsfk
      have hprefixEq : ∀ v,
          evalExprE (buildSrcEnv mem (src.helpers.take k)) mem [v] sfk.body =
          evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body := fun v =>
        evalExprE_prefix src.helpers k
          (buildSrcEnv mem (src.helpers.take k)) (buildSrcEnv mem src.helpers)
          (fun j hj => buildSrcEnv_take_prefix mem src.helpers k j hj (by omega))
          sfk.body mem sfk.paramTypes [v] sfk.retType htk
      cases hp : sfk.paramTypes with
      | nil =>
          refine ⟨?_, Gk, fun c hc gas hgas i f pt hi hf hpt sfn hsfn v hv => ?_⟩
          · intro i f pt hi hf hpt
            by_cases hlt : i < k
            · exact hsenv_k i f pt hlt hf hpt
            · have heq : i = k := by omega
              subst i; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
          · by_cases hlt : i < k
            · exact hGk c (by omega) gas hgas i f pt hlt hf hpt sfn hsfn v hv
            · have heq : i = k := by omega
              subst i; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
      | cons pt prest =>
          cases prest with
          | cons _ _ =>
              refine ⟨?_, Gk, fun c hc gas hgas i f pt' hi hf hpt sfn hsfn v hv => ?_⟩
              · intro i f pt' hi hf hpt
                by_cases hlt : i < k
                · exact hsenv_k i f pt' hlt hf hpt
                · have heq : i = k := by omega
                  subst i; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
              · by_cases hlt : i < k
                · exact hGk c (by omega) gas hgas i f pt' hlt hf hpt sfn hsfn v hv
                · have heq : i = k := by omega
                  subst i; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
          | nil =>
              have hperVal : ∀ v, valHasType v pt →
                  ((∃ r, evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body = .val r ∧ valHasType r sfk.retType) ∨
                    evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body = .trap) ∧
                  wfk.numParams = 1 ∧
                  ∃ g_v, ∀ wenv, calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers) wenv →
                    ∀ gas, g_v ≤ gas →
                      (match evalInstrsP wenv mem gas wfk.body [] (mem.length :: valToI32 v :: List.replicate wfk.numExtraLocals 0) with
                       | .ok [res] _ => WasmOutcome.val res
                       | .trap => WasmOutcome.trap
                       | _ => WasmOutcome.stuck) =
                      outcomeToWasm (evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body) := by
                intro v hv
                have hargs : envMatches sfk.paramTypes [v] := by
                  rw [hp]
                  refine ⟨rfl, fun idx t ht => ?_⟩
                  cases idx with
                  | zero => simp at ht; subst ht; exact ⟨v, rfl, hv⟩
                  | succ _ => simp at ht
                have hf := checkFunc_sound_page src.helpers k (buildSrcEnv mem src.helpers) hsenv_k
                  sfk wfk ck mem [v] hcheckk hmemP hargs
                rw [hp] at hf
                exact hf
              have hsenv_succ : srcCalleeTyped src.helpers (k + 1) (buildSrcEnv mem src.helpers) := by
                intro i f pt' hi hf hpt
                by_cases hlt : i < k
                · exact hsenv_k i f pt' hlt hf hpt
                · have heq : i = k := by omega
                  subst i; rw [hsfk] at hf; injection hf with hf; subst hf
                  rw [hp] at hpt; injection hpt with hpt; subst hpt
                  refine ⟨_, hsfnk, fun v hv => ?_⟩
                  rw [hprefixEq v]
                  exact (hperVal v hv).1
              have hU := uniform_val_bound pt
                (P := fun v gas =>
                  ∀ wenv, calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers) wenv →
                    (match evalInstrsP wenv mem gas wfk.body [] (mem.length :: valToI32 v :: List.replicate wfk.numExtraLocals 0) with
                     | .ok [res] _ => WasmOutcome.val res
                     | .trap => WasmOutcome.trap
                     | _ => WasmOutcome.stuck) =
                    outcomeToWasm (evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body))
                (fun v hv => by
                  rcases (hperVal v hv).2.2 with ⟨gv, hgv⟩
                  exact ⟨gv, fun gas hgas wenv hw => hgv wenv hw gas hgas⟩)
              rcases hU with ⟨Gself, hGself⟩
              refine ⟨hsenv_succ, max Gk Gself, fun c hc gas hgas i f pt' hi hf hpt sfn hsfn v hv => ?_⟩
              by_cases hlt : i < k
              · exact hGk c (by omega) gas (Nat.le_trans (Nat.le_max_left _ _) hgas) i f pt' hlt hf hpt sfn hsfn v hv
              · have heq : i = k := by omega
                subst i; rw [hsfk] at hf; injection hf with hf; subst hf
                rw [hp] at hpt; injection hpt with hpt; subst hpt
                rw [hsfnk] at hsfn; injection hsfn with hsfn; subst hsfn
                have hnp1 : wfk.numParams = 1 := (hperVal v hv).2.1
                refine ⟨wasmCalleeAtP m.helpers mem c gas wfk, ?_, ?_⟩
                · rw [List.getElem?_map, hwfk]; rfl
                · unfold wasmCalleeAtP
                  simp only [hnp1, beq_self_eq_true, ↓reduceIte]
                  rw [hprefixEq v]
                  cases c with
                  | zero =>
                      have hk0 : k = 0 := by omega
                      subst hk0
                      rw [evalInstrsPC_zero]
                      exact hGself v hv gas (Nat.le_trans (Nat.le_max_right _ _) hgas) []
                        (fun _ _ _ h0 => by omega)
                  | succ c' =>
                      rw [evalInstrsPC_succ]
                      have hw : calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers)
                          (m.helpers.map (wasmCalleeAtP m.helpers mem c' gas)) :=
                        hGk c' (by omega) gas (Nat.le_trans (Nat.le_max_left _ _) hgas)
                      exact hGself v hv gas (Nat.le_trans (Nat.le_max_right _ _) hgas) _ hw

/-- Page-faithful whole-program soundness: for 1-page (65536-byte) WebAssembly memory
    where uninitialized bytes up to 65536 read as 0 and only addr >= 65536 traps,
    the certificate-enforced bounds check guarantees exact agreement with evalProgramSrc
    whenever mem.length <= 65536. -/
theorem checkProgram_sound_page
    (src : SrcModule) (m : WasmModule) (helperCerts : List Cert) (entryCert : Cert)
    (mem : List Nat) (args : List Val)
    (hcheck : checkProgram src m helperCerts entryCert = true)
    (hmemP : validMemPage mem)
    (hargs : envMatches src.entry.paramTypes args) :
    m.memPages = 1 ∧
    ∃ minGas, ∀ callFuel, m.helpers.length ≤ callFuel →
      ∀ gas, minGas ≤ gas →
        evalProgramWasmPage callFuel gas m mem (args.map valToI32) =
          outcomeToWasm (evalProgramSrc src mem args) := by
  unfold checkProgram at hcheck
  simp only [listLen_eq, ite_false_eq_true, nat_beq_true_iff] at hcheck
  rcases hcheck with ⟨⟨hmemPages, hlenEq⟩, hhelpers, hentry⟩
  rcases checkHelpersAux_spec (src.helpers.length + 1) 0 src.helpers src.helpers m.helpers helperCerts hhelpers with
    ⟨_, _, hspec⟩
  have hspec0 : ∀ i, i < src.helpers.length →
      ∃ sf wf c, src.helpers[i]? = some sf ∧ m.helpers[i]? = some wf ∧ helperCerts[i]? = some c ∧
        checkFunc src.helpers i sf wf c = true := by
    intro i hi; simpa using hspec i hi
  rcases helpers_sound_page src m helperCerts mem hmemP hspec0 src.helpers.length (Nat.le_refl _) with
    ⟨hsenv, Gh, hGh⟩
  let entryWf : WasmFunc := { numParams := m.numParams, numExtraLocals := m.numExtraLocals, body := m.body }
  rcases checkFunc_sound_page src.helpers src.helpers.length (buildSrcEnv mem src.helpers) hsenv
      src.entry entryWf entryCert mem args hentry hmemP hargs with
    ⟨_, hnp, Gentry, hGentry⟩
  have hlenMap : (args.map valToI32).length = m.numParams := by
    dsimp only [entryWf] at hnp; simp [hargs.1.symm, hnp.symm]
  refine ⟨hmemPages, max Gh Gentry, fun callFuel hcf gas hgas => ?_⟩
  unfold evalProgramWasmPage evalProgramSrc
  simp only [hlenMap, beq_self_eq_true, ↓reduceIte]
  cases callFuel with
  | zero =>
      have hlen0 : src.helpers.length = 0 := by omega
      rw [evalInstrsPC_zero]
      have hw : calleeAgreeFixed src.helpers src.helpers.length mem (buildSrcEnv mem src.helpers) [] := by
        rw [hlen0]; intro _ _ _ h0; omega
      exact hGentry [] hw gas (Nat.le_trans (Nat.le_max_right _ _) hgas)
  | succ c' =>
      rw [evalInstrsPC_succ]
      have hw : calleeAgreeFixed src.helpers src.helpers.length mem (buildSrcEnv mem src.helpers)
          (m.helpers.map (wasmCalleeAtP m.helpers mem c' gas)) :=
        hGh c' (by omega) gas (Nat.le_trans (Nat.le_max_left _ _) hgas)
      exact hGentry _ hw gas (Nat.le_trans (Nat.le_max_right _ _) hgas)

/-- Page-faithful soundness directly against the LexLean-generated evalCallFuel. -/
theorem checkProgram_sound_page_evalCallFuel
    (src : SrcModule) (m : WasmModule) (helperCerts : List Cert) (entryCert : Cert)
    (mem : List Nat) (args : List Val)
    (hcheck : checkProgram src m helperCerts entryCert = true)
    (hmemP : validMemPage mem)
    (hargs : envMatches src.entry.paramTypes args) :
    m.memPages = 1 ∧
    ∃ minGas minFuel,
      ∀ callFuel, m.helpers.length ≤ callFuel →
      ∀ gas, minGas ≤ gas →
      ∀ fuel, minFuel ≤ fuel →
        evalProgramWasmPage callFuel gas m mem (args.map valToI32) =
          outcomeToWasm (evalCallFuel fuel src.helpers mem args src.entry.body) := by
  rcases checkProgram_sound_page src m helperCerts entryCert mem args hcheck hmemP hargs with ⟨hmp, minGas, hW⟩
  rcases evalCallFuel_eq_evalProgramSrc src m helperCerts entryCert mem args hcheck (validMemPage_implies_validMem hmemP) hargs with ⟨minFuel, hS⟩
  refine ⟨hmp, minGas, minFuel, fun callFuel hcf gas hgas fuel hfuel => ?_⟩
  rw [hW callFuel hcf gas hgas, hS fuel hfuel]

end OneCheckerWasm.ProgV23

#print axioms OneCheckerWasm.ProgV23.checkProgram_sound_page
#print axioms OneCheckerWasm.ProgV23.checkProgram_sound_page_evalCallFuel
