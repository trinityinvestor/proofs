import V23CertSound

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.ProgV23

/-! ## Prefix invariance of evalExprE and properties of buildSrcEnv -/

theorem evalExprE_prefix (callees : List SrcFunc) (selfIdx : Nat)
    (senv1 senv2 : SrcCalleeEnv)
    (hagree : ∀ i, i < selfIdx → senv1[i]? = senv2[i]?)
    (e : SrcExpr) (mem : List Nat) (tenv : List SrcType) (env : List Val) (t : SrcType)
    (ht : typeOf callees selfIdx tenv e = some t) :
    evalExprE senv1 mem env e = evalExprE senv2 mem env e := by
  induction e generalizing tenv env t with
  | constU32 _ | constBool _ | var _ | memLen => rfl
  | letE rhs body ihr ihb =>
      simp only [typeOf] at ht
      cases htr : typeOf callees selfIdx tenv rhs with
      | none => rw [htr] at ht; cases ht
      | some tr =>
          rw [htr] at ht; dsimp only at ht; rw [listSnoc_eq] at ht
          simp only [evalExprE, ihr tenv env tr htr]
          cases evalExprE senv2 mem env rhs with
          | val v => exact ihb (tenv ++ [tr]) (env ++ [v]) t ht
          | trap => rfl
          | stuck => rfl
  | ifE cond thn els ihc iht ihe =>
      simp only [typeOf] at ht
      cases htc : typeOf callees selfIdx tenv cond with
      | none => rw [htc] at ht; cases ht
      | some tc =>
          rw [htc] at ht; dsimp only at ht
          cases tc with
          | u32 => cases ht
          | bool =>
              cases htt : typeOf callees selfIdx tenv thn with
              | none => rw [htt] at ht; cases ht
              | some tt =>
                  rw [htt] at ht; dsimp only at ht
                  cases hte : typeOf callees selfIdx tenv els with
                  | none => rw [hte] at ht; cases ht
                  | some te =>
                      rw [hte] at ht; dsimp only at ht
                      simp only [evalExprE, ihc tenv env .bool htc]
                      cases evalExprE senv2 mem env cond with
                      | val v =>
                          cases v with
                          | b fl =>
                              cases fl
                              · exact ihe tenv env te hte
                              · exact iht tenv env tt htt
                          | u32 _ => rfl
                      | trap => rfl
                      | stuck => rfl
  | notE sub ihs =>
      simp only [typeOf] at ht
      cases hts : typeOf callees selfIdx tenv sub with
      | none => rw [hts] at ht; cases ht
      | some ts =>
          rw [hts] at ht; dsimp only at ht
          simp only [evalExprE, ihs tenv env ts hts]
  | binE op l r ihl ihr =>
      simp only [typeOf] at ht
      cases htl : typeOf callees selfIdx tenv l with
      | none => rw [htl] at ht; cases ht
      | some tl =>
          rw [htl] at ht; dsimp only at ht
          split at ht
          · cases htr : typeOf callees selfIdx tenv r with
            | none => rw [htr] at ht; cases ht
            | some tr =>
                simp only [evalExprE, ihl tenv env tl htl, ihr tenv env tr htr]
          · cases ht
  | loadByte idxE ihi =>
      simp only [typeOf] at ht
      cases hti : typeOf callees selfIdx tenv idxE with
      | none => rw [hti] at ht; cases ht
      | some ti =>
          simp only [evalExprE, ihi tenv env ti hti]
  | forLoop initE fuelE condE stepE ihi ihf ihc ihs =>
      simp only [typeOf] at ht
      cases hti : typeOf callees selfIdx tenv initE with
      | none => rw [hti] at ht; cases ht
      | some ti =>
          rw [hti] at ht; dsimp only at ht
          cases ti with
          | bool => cases ht
          | u32 =>
              cases htf : typeOf callees selfIdx tenv fuelE with
              | none => rw [htf] at ht; cases ht
              | some tf =>
                  rw [htf] at ht; dsimp only at ht
                  cases tf with
                  | bool => cases ht
                  | u32 =>
                      dsimp only at ht; rw [listSnoc_eq] at ht
                      cases htc : typeOf callees selfIdx (tenv ++ [.u32]) condE with
                      | none => rw [htc] at ht; cases ht
                      | some tc =>
                          rw [htc] at ht; dsimp only at ht
                          cases tc with
                          | u32 => cases ht
                          | bool =>
                              cases hts : typeOf callees selfIdx (tenv ++ [.u32]) stepE with
                              | none => rw [hts] at ht; cases ht
                              | some ts =>
                                  simp only [evalExprE, ihi tenv env .u32 hti, ihf tenv env .u32 htf]
                                  have hcf : (fun a => evalExprE senv1 mem (env ++ [.u32 a]) condE) =
                                      (fun a => evalExprE senv2 mem (env ++ [.u32 a]) condE) := by
                                    funext a; exact ihc (tenv ++ [.u32]) (env ++ [.u32 a]) .bool htc
                                  have hsf : (fun a => evalExprE senv1 mem (env ++ [.u32 a]) stepE) =
                                      (fun a => evalExprE senv2 mem (env ++ [.u32 a]) stepE) := by
                                    funext a; exact ihs (tenv ++ [.u32]) (env ++ [.u32 a]) ts hts
                                  rw [hcf, hsf]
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
                      simp only [evalExprE, iha tenv env ta hta, hagree calleeIdx hlt']
        · cases hif
      · cases ht

theorem buildSrcEnvAux_length (mem : List Nat) (acc : SrcCalleeEnv) (fs : List SrcFunc) :
    (buildSrcEnvAux mem acc fs).length = acc.length + fs.length := by
  induction fs generalizing acc with
  | nil => simp [buildSrcEnvAux]
  | cons f rest ih =>
      simp [buildSrcEnvAux, ih]; omega

theorem buildSrcEnvAux_get_prefix (mem : List Nat) (acc : SrcCalleeEnv) (fs : List SrcFunc)
    (i : Nat) (hi : i < acc.length) :
    (buildSrcEnvAux mem acc fs)[i]? = acc[i]? := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f rest ih =>
      simp only [buildSrcEnvAux]
      have hi' : i < (acc ++ [fun v => evalExprE acc mem [v] f.body]).length := by simp; omega
      rw [ih _ hi', List.getElem?_append_left hi]

theorem buildSrcEnvAux_get_at (mem : List Nat) (acc : SrcCalleeEnv) (fs : List SrcFunc)
    (k : Nat) (f : SrcFunc) (hk : fs[k]? = some f) :
    (buildSrcEnvAux mem acc fs)[acc.length + k]? =
      some (fun v => evalExprE (buildSrcEnvAux mem acc (fs.take k)) mem [v] f.body) := by
  induction fs generalizing acc k with
  | nil => simp at hk
  | cons f0 rest ih =>
      cases k with
      | zero =>
          simp at hk; subst hk
          simp only [buildSrcEnvAux, Nat.add_zero, List.take_zero]
          have hlt : acc.length < (acc ++ [fun v => evalExprE acc mem [v] f0.body]).length := by simp
          rw [buildSrcEnvAux_get_prefix mem _ rest acc.length hlt]
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp
      | succ k' =>
          simp at hk
          simp only [buildSrcEnvAux, List.take_succ_cons]
          have hidx : acc.length + (k' + 1) = (acc ++ [fun v => evalExprE acc mem [v] f0.body]).length + k' := by
            simp; omega
          rw [hidx]
          exact ih (acc ++ [fun v => evalExprE acc mem [v] f0.body]) k' hk

theorem buildSrcEnv_get (mem : List Nat) (helpers : List SrcFunc) (i : Nat) (f : SrcFunc)
    (hi : helpers[i]? = some f) :
    (buildSrcEnv mem helpers)[i]? =
      some (fun v => evalExprE (buildSrcEnv mem (helpers.take i)) mem [v] f.body) := by
  have h := buildSrcEnvAux_get_at mem [] helpers i f hi
  simpa [buildSrcEnv] using h

theorem buildSrcEnv_take_prefix (mem : List Nat) (helpers : List SrcFunc) (i j : Nat)
    (hj : j < i) (hi : i ≤ helpers.length) :
    (buildSrcEnv mem (helpers.take i))[j]? = (buildSrcEnv mem helpers)[j]? := by
  have hsplit : helpers = helpers.take i ++ helpers.drop i := (List.take_append_drop i helpers).symm
  have haux : ∀ (acc : SrcCalleeEnv) (xs ys : List SrcFunc),
      buildSrcEnvAux mem acc (xs ++ ys) = buildSrcEnvAux mem (buildSrcEnvAux mem acc xs) ys := by
    intro acc xs ys
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih => exact ih _
  unfold buildSrcEnv
  have h1 : buildSrcEnvAux mem [] helpers = buildSrcEnvAux mem (buildSrcEnvAux mem [] (helpers.take i)) (helpers.drop i) := by
    rw [← haux, List.take_append_drop]
  rw [h1]
  have hjlen : j < (buildSrcEnvAux mem [] (helpers.take i)).length := by
    rw [buildSrcEnvAux_length]; simp; omega
  exact (buildSrcEnvAux_get_prefix mem _ _ j hjlen).symm

/-! ## Unpacking checkHelpersAux -/

theorem checkHelpersAux_spec (fuel idx : Nat) (helpers srcs : List SrcFunc)
    (wfs : List WasmFunc) (certs : List Cert)
    (h : checkHelpersAux fuel idx helpers srcs wfs certs = true) :
    srcs.length = wfs.length ∧ srcs.length = certs.length ∧
    ∀ k, k < srcs.length →
      ∃ sf wf c, srcs[k]? = some sf ∧ wfs[k]? = some wf ∧ certs[k]? = some c ∧
        checkFunc helpers (idx + k) sf wf c = true := by
  induction fuel generalizing idx srcs wfs certs with
  | zero => simp [checkHelpersAux] at h
  | succ f ih =>
      cases srcs with
      | nil =>
          cases wfs with
          | nil =>
              cases certs with
              | nil => exact ⟨rfl, rfl, fun _ hk => by simp at hk⟩
              | cons _ _ => simp [checkHelpersAux] at h
          | cons _ _ => simp [checkHelpersAux] at h
      | cons sf srest =>
          cases wfs with
          | nil => simp [checkHelpersAux] at h
          | cons wf wrest =>
              cases certs with
              | nil => simp [checkHelpersAux] at h
              | cons c crest =>
                  simp only [checkHelpersAux, ite_false_eq_true] at h
                  rcases h with ⟨hcf, hrest⟩
                  rcases ih (idx + 1) srest wrest crest hrest with ⟨hl1, hl2, hspec⟩
                  refine ⟨by simp [hl1], by simp [hl2], fun k hk => ?_⟩
                  cases k with
                  | zero => exact ⟨sf, wf, c, rfl, rfl, rfl, hcf⟩
                  | succ k' =>
                      have hk' : k' < srest.length := by simp at hk; omega
                      rcases hspec k' hk' with ⟨sf', wf', c', hs', hw', hc', hcf'⟩
                      refine ⟨sf', wf', c', hs', hw', hc', ?_⟩
                      have hadd : idx + 1 + k' = idx + (k' + 1) := by omega
                      rwa [hadd] at hcf'

/-! ## Inductive soundness over helpers -/

theorem checkFunc_typeOf_some (callees : List SrcFunc) (selfIdx : Nat)
    (src : SrcFunc) (wf : WasmFunc) (cert : Cert)
    (h : checkFunc callees selfIdx src wf cert = true) :
    typeOf callees selfIdx src.paramTypes src.body = some src.retType := by
  unfold checkFunc at h; dsimp only at h
  simp only [ite_false_eq_true] at h
  rcases h with ⟨_, h⟩
  cases ht : typeOf callees selfIdx src.paramTypes src.body with
  | none => rw [ht] at h; cases h
  | some rt =>
      rw [ht] at h; dsimp only at h
      simp only [ite_false_eq_true, srcTypeEq_iff] at h
      rw [h.1]

theorem helpers_sound (src : SrcModule) (m : WasmModule) (helperCerts : List Cert)
    (mem : List Nat) (hmem : validMem mem)
    (hspec : ∀ i, i < src.helpers.length →
      ∃ sf wf c, src.helpers[i]? = some sf ∧ m.helpers[i]? = some wf ∧ helperCerts[i]? = some c ∧
        checkFunc src.helpers i sf wf c = true) :
    ∀ k, k ≤ src.helpers.length →
      srcCalleeTyped src.helpers k (buildSrcEnv mem src.helpers) ∧
      ∃ G, ∀ c, k ≤ c + 1 → ∀ gas, G ≤ gas →
        calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers)
          (m.helpers.map (wasmCalleeAt m.helpers mem c gas)) := by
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
              subst heq; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
          · by_cases hlt : i < k
            · exact hGk c (by omega) gas hgas i f pt hlt hf hpt sfn hsfn v hv
            · have heq : i = k := by omega
              subst heq; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
      | cons pt prest =>
          cases prest with
          | cons _ _ =>
              refine ⟨?_, Gk, fun c hc gas hgas i f pt' hi hf hpt sfn hsfn v hv => ?_⟩
              · intro i f pt' hi hf hpt
                by_cases hlt : i < k
                · exact hsenv_k i f pt' hlt hf hpt
                · have heq : i = k := by omega
                  subst heq; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
              · by_cases hlt : i < k
                · exact hGk c (by omega) gas hgas i f pt' hlt hf hpt sfn hsfn v hv
                · have heq : i = k := by omega
                  subst heq; rw [hsfk] at hf; injection hf with hf; subst hf; rw [hp] at hpt; cases hpt
          | nil =>
              have hperVal : ∀ v, valHasType v pt →
                  ((∃ r, evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body = .val r ∧ valHasType r sfk.retType) ∨
                    evalExprE (buildSrcEnv mem src.helpers) mem [v] sfk.body = .trap) ∧
                  wfk.numParams = 1 ∧
                  ∃ g_v, ∀ wenv, calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers) wenv →
                    ∀ gas, g_v ≤ gas →
                      (match evalInstrsE wenv mem gas wfk.body [] (mem.length :: valToI32 v :: List.replicate wfk.numExtraLocals 0) with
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
                have hf := checkFunc_sound_env src.helpers k (buildSrcEnv mem src.helpers) hsenv_k
                  sfk wfk ck mem [v] hcheckk hmem hargs
                rw [hp] at hf
                exact hf
              have hsenv_succ : srcCalleeTyped src.helpers (k + 1) (buildSrcEnv mem src.helpers) := by
                intro i f pt' hi hf hpt
                by_cases hlt : i < k
                · exact hsenv_k i f pt' hlt hf hpt
                · have heq : i = k := by omega
                  subst heq; rw [hsfk] at hf; injection hf with hf; subst hf
                  rw [hp] at hpt; injection hpt with hpt; subst hpt
                  refine ⟨_, hsfnk, fun v hv => ?_⟩
                  rw [hprefixEq v]
                  exact (hperVal v hv).1
              have hU := uniform_val_bound pt
                (P := fun v gas =>
                  ∀ wenv, calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers) wenv →
                    (match evalInstrsE wenv mem gas wfk.body [] (mem.length :: valToI32 v :: List.replicate wfk.numExtraLocals 0) with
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
                refine ⟨wasmCalleeAt m.helpers mem c gas wfk, ?_, ?_⟩
                · rw [List.getElem?_map, hwfk]; rfl
                · unfold wasmCalleeAt
                  simp only [hnp1, beq_self_eq_true, ↓reduceIte]
                  rw [hprefixEq v]
                  cases c with
                  | zero =>
                      have hk0 : k = 0 := by omega
                      subst hk0
                      rw [evalInstrsC_zero]
                      exact hGself v hv gas (Nat.le_trans (Nat.le_max_right _ _) hgas) []
                        (fun _ _ _ h0 => by omega)
                  | succ c' =>
                      rw [evalInstrsC_succ]
                      have hw : calleeAgreeFixed src.helpers k mem (buildSrcEnv mem src.helpers)
                          (m.helpers.map (wasmCalleeAt m.helpers mem c' gas)) :=
                        hGk c' (by omega) gas (Nat.le_trans (Nat.le_max_left _ _) hgas)
                      exact hGself v hv gas (Nat.le_trans (Nat.le_max_right _ _) hgas) _ hw

/-! ## Main Program Soundness Theorems -/

/-- Whole-program soundness of V23 checkProgram (with non-recursive inter-function calls,
    linear memory, and bounded loops). Holds for every callFuel ≥ m.helpers.length
    (independent of extra call fuel) and every gas ≥ minGas. -/
theorem checkProgram_sound
    (src : SrcModule) (m : WasmModule) (helperCerts : List Cert) (entryCert : Cert)
    (mem : List Nat) (args : List Val)
    (hcheck : checkProgram src m helperCerts entryCert = true)
    (hmem : validMem mem)
    (hargs : envMatches src.entry.paramTypes args) :
    m.memPages = 1 ∧
    ∃ minGas, ∀ callFuel, m.helpers.length ≤ callFuel →
      ∀ gas, minGas ≤ gas →
        evalProgramWasm callFuel gas m mem (args.map valToI32) =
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
  rcases helpers_sound src m helperCerts mem hmem hspec0 src.helpers.length (Nat.le_refl _) with
    ⟨hsenv, Gh, hGh⟩
  let entryWf : WasmFunc := { numParams := m.numParams, numExtraLocals := m.numExtraLocals, body := m.body }
  rcases checkFunc_sound_env src.helpers src.helpers.length (buildSrcEnv mem src.helpers) hsenv
      src.entry entryWf entryCert mem args hentry hmem hargs with
    ⟨_, hnp, Gentry, hGentry⟩
  have hlenMap : (args.map valToI32).length = m.numParams := by
    dsimp only [entryWf] at hnp; simp [hargs.1.symm, hnp.symm]
  refine ⟨hmemPages, max Gh Gentry, fun callFuel hcf gas hgas => ?_⟩
  unfold evalProgramWasm evalProgramSrc
  simp only [hlenMap, beq_self_eq_true, ↓reduceIte]
  cases callFuel with
  | zero =>
      have hlen0 : src.helpers.length = 0 := by omega
      rw [evalInstrsC_zero]
      have hw : calleeAgreeFixed src.helpers src.helpers.length mem (buildSrcEnv mem src.helpers) [] := by
        rw [hlen0]; intro _ _ _ h0; omega
      exact hGentry [] hw gas (Nat.le_trans (Nat.le_max_right _ _) hgas)
  | succ c' =>
      rw [evalInstrsC_succ]
      have hw : calleeAgreeFixed src.helpers src.helpers.length mem (buildSrcEnv mem src.helpers)
          (m.helpers.map (wasmCalleeAt m.helpers mem c' gas)) :=
        hGh c' (by omega) gas (Nat.le_trans (Nat.le_max_left _ _) hgas)
      exact hGentry _ hw gas (Nat.le_trans (Nat.le_max_right _ _) hgas)

/-- Byte-level corollary: if decoding bytes yields m and checkProgram accepts, then m is sound. -/
theorem checkProgramBytes_sound
    (bs : List Nat) (src : SrcModule) (m : WasmModule) (helperCerts : List Cert) (entryCert : Cert)
    (mem : List Nat) (args : List Val)
    (_hdec : decodeModule bs = some m)
    (hcheck : checkProgram src m helperCerts entryCert = true)
    (hmem : validMem mem)
    (hargs : envMatches src.entry.paramTypes args) :
    m.memPages = 1 ∧
    ∃ minGas, ∀ callFuel, m.helpers.length ≤ callFuel →
      ∀ gas, minGas ≤ gas →
        evalProgramWasm callFuel gas m mem (args.map valToI32) =
          outcomeToWasm (evalProgramSrc src mem args) :=
  checkProgram_sound src m helperCerts entryCert mem args hcheck hmem hargs

/-- Empty-environment specialization: call-free modules are the helpers = [] case. -/
theorem checkModule_sound_empty_env
    (src : SrcFunc) (m : WasmModule) (cert : Cert) (mem : List Nat) (args : List Val)
    (hcheck : checkModule src m cert = true)
    (hmem : validMem mem)
    (hargs : envMatches src.paramTypes args) :
    ∃ minGas, ∀ gas, minGas ≤ gas →
      evalProgramWasm 0 gas m mem (args.map valToI32) =
        outcomeToWasm (evalExprE [] mem args src.body) := by
  unfold checkModule at hcheck
  simp only [listLen_eq, ite_false_eq_true, nat_beq_true_iff, nat_blt_true_iff] at hcheck
  rcases hcheck with ⟨⟨hnp, _, hreq⟩, hrest⟩
  have hcf : checkFunc [] 0 src { numParams := m.numParams, numExtraLocals := m.numExtraLocals, body := m.body } cert = true := by
    unfold checkFunc; simp only [listLen_eq, ite_false_eq_true, nat_beq_true_iff]
    exact ⟨⟨hnp, hreq⟩, hrest⟩
  have hsenv : srcCalleeTyped [] 0 [] := fun _ _ _ h0 => by omega
  rcases checkFunc_sound_env [] 0 [] hsenv src _ cert mem args hcf hmem hargs with ⟨_, _, minGas, hmin⟩
  have hlenMap : (args.map valToI32).length = m.numParams := by simp [hargs.1.symm, hnp]
  refine ⟨minGas, fun gas hgas => ?_⟩
  unfold evalProgramWasm
  simp only [hlenMap, beq_self_eq_true, ↓reduceIte, evalInstrsC_zero]
  exact hmin [] (fun _ _ _ h0 => by omega) gas hgas

end OneCheckerWasm.ProgV23

#print axioms OneCheckerWasm.ProgV23.checkProgram_sound
#print axioms OneCheckerWasm.ProgV23.checkProgramBytes_sound
#print axioms OneCheckerWasm.ProgV23.checkModule_sound_empty_env
