module
import UniversalKernel.MmKernel

open UniversalKernel.MmKernel

namespace UniversalKernel.MmSoundness

/-!
# Section 1: Independent Declarative Metamath Specification (Metamath Book §§4.2–4.3)

This specification does NOT reference `buildSubst`, `checkEssHyps`, `checkMandDvs`,
`substExpr`, `SubstEntry`, or `NatMap`. It defines Metamath provability directly:
- Substitution is a plain function `σ : Nat → List Nat` applied via `List.flatMap`.
- Mandatory hypotheses are matched as propositions in order (`MatchHyps`).
- Distinct-variable conditions (`$d`) are stated directly for every pair of active
  variables occurring in `σ x` and `σ y`.
-/

/-- A Metamath substitution (Metamath book §4.2.5) is a plain function mapping each
    symbol to a string of symbols. -/
abbrev SpecSubst := Nat → List Nat

/-- Simultaneous substitution of `σ` into an expression `e`: replace each symbol `s` by `σ s`. -/
def specSubst (σ : SpecSubst) (e : List Nat) : List Nat :=
  e.flatMap σ

/-- A Metamath hypothesis in declarative form. -/
inductive SpecHyp where
  | float (tc : Nat) (v : Nat)
  | ess (expr : List Nat)
  deriving DecidableEq

/-- The math-symbol expression of a declarative hypothesis. -/
def SpecHyp.expr : SpecHyp → List Nat
  | .float tc v => [tc, v]
  | .ess e => e

/-- A Metamath assertion (`$a` or `$p`) in declarative form: conclusion,
    mandatory hypotheses in declaration order, and mandatory distinct-variable pairs. -/
structure SpecAssertion where
  stmt : List Nat
  mandHyps : List SpecHyp
  mandDvs : List (Nat × Nat)

/-- Matching a mandatory hypothesis against a derived premise under substitution `σ`
    (Metamath book §4.3):
    - a floating hypothesis (`$f tc v`) matches `tc :: σ v`,
    - an essential hypothesis (`$e hexpr`) matches `specSubst σ hexpr`. -/
def MatchHyp (σ : SpecSubst) : SpecHyp → List Nat → Prop
  | .float tc v, e => e = tc :: σ v
  | .ess hexpr, e => e = specSubst σ hexpr

/-- Pointwise matching of a list of mandatory hypotheses against derived premises in order. -/
inductive MatchHyps (σ : SpecSubst) : List SpecHyp → List (List Nat) → Prop where
  | nil : MatchHyps σ [] []
  | cons {h e hs es} : MatchHyp σ h e → MatchHyps σ hs es → MatchHyps σ (h :: hs) (e :: es)

/-- Distinct-variable condition (Metamath book §§4.2.4, 4.3):
    for every mandatory `$d (x, y)`, every active variable `u` occurring in `σ x`
    and every active variable `w` occurring in `σ y` must be distinct (`u ≠ w`)
    and declared disjoint in the theorem's context (`isDv u w`). -/
def RespectsDvs (isVar : Nat → Prop) (isDv : Nat → Nat → Prop)
    (σ : SpecSubst) (mdvs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ mdvs, ∀ u ∈ σ p.1, isVar u → ∀ w ∈ σ p.2, isVar w → u ≠ w ∧ isDv u w

/-- Single-theorem declarative Metamath derivability from a set of assertions `Rules`,
    active hypotheses `ActiveHyp`, active variables `isVar`, and active `$d` relation `isDv`. -/
inductive SpecDerivable
    (Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop)
    (isVar : Nat → Prop)
    (isDv : Nat → Nat → Prop) : List Nat → Prop where
  | hyp (e : List Nat) :
      ActiveHyp e →
      SpecDerivable Rules ActiveHyp isVar isDv e
  | apply (a : SpecAssertion) (args : List (List Nat)) (σ : SpecSubst) :
      Rules a →
      (∀ e ∈ args, SpecDerivable Rules ActiveHyp isVar isDv e) →
      MatchHyps σ a.mandHyps args →
      RespectsDvs isVar isDv σ a.mandDvs →
      SpecDerivable Rules ActiveHyp isVar isDv (specSubst σ a.stmt)

/-- Declarative Metamath provability from a set of axioms `Axioms` (with lemma/cut
    admissibility for previously proved `$p` theorems whose own mandatory hypotheses
    and `$d` pairs are drawn from their proof context). -/
inductive SpecProvable (Axioms : SpecAssertion → Prop) :
    (List Nat → Prop) → (Nat → Prop) → (Nat → Nat → Prop) → List Nat → Prop where
  | hyp {ActiveHyp isVar isDv} (e : List Nat) :
      ActiveHyp e →
      SpecProvable Axioms ActiveHyp isVar isDv e
  | ax {ActiveHyp isVar isDv} (a : SpecAssertion) (args : List (List Nat)) (σ : SpecSubst) :
      Axioms a →
      (∀ e ∈ args, SpecProvable Axioms ActiveHyp isVar isDv e) →
      MatchHyps σ a.mandHyps args →
      RespectsDvs isVar isDv σ a.mandDvs →
      SpecProvable Axioms ActiveHyp isVar isDv (specSubst σ a.stmt)
  | thm {ActiveHyp isVar isDv} (a : SpecAssertion)
      (thmHyp : List Nat → Prop) (thmVar : Nat → Prop) (thmDv : Nat → Nat → Prop)
      (args : List (List Nat)) (σ : SpecSubst) :
      SpecProvable Axioms thmHyp thmVar thmDv a.stmt →
      (∀ h ∈ a.mandHyps, thmHyp h.expr) →
      (∀ p ∈ a.mandDvs, thmDv p.1 p.2) →
      (∀ e ∈ args, SpecProvable Axioms ActiveHyp isVar isDv e) →
      MatchHyps σ a.mandHyps args →
      RespectsDvs isVar isDv σ a.mandDvs →
      SpecProvable Axioms ActiveHyp isVar isDv (specSubst σ a.stmt)

/-!
# Section 2: Bridge from Kernel Data Types to Declarative Spec
-/

def toSpecHyp : Hyp → SpecHyp
  | Hyp.float _ tc v => SpecHyp.float tc v
  | Hyp.ess _ e => SpecHyp.ess e

def toSpecHyps (hyps : List Hyp) : List SpecHyp :=
  hyps.map toSpecHyp

def toSpecDvs (dvs : List DvPair) : List (Nat × Nat) :=
  dvs.map (fun p => match p with | DvPair.mk x y => (x, y))

def toSpecAssertion : Assertion → SpecAssertion
  | Assertion.mk _ _ stmt mhyps mdvs =>
      { stmt := stmt, mandHyps := toSpecHyps mhyps, mandDvs := toSpecDvs mdvs }

def assertionMandHyps : Assertion → List Hyp
  | Assertion.mk _ _ _ mhyps _ => mhyps

theorem toSpecHyp_expr (h : Hyp) : (toSpecHyp h).expr = hypExpr h := by
  cases h <;> rfl

/-- Plain substitution function induced by the kernel's association list `sigma`. -/
def substToFn (sigma : List SubstEntry) (s : Nat) : List Nat :=
  match substLookup sigma s with
  | none => [s]
  | some repl => repl

theorem natListAppend_eq_append : ∀ (a b : List Nat), natListAppend a b = a ++ b
  | [], _ => rfl
  | h :: t, b => by simp [natListAppend, natListAppend_eq_append t b]

theorem listAppend_eq_append {α : Type} : ∀ (a b : List α), listAppend α a b = a ++ b
  | [], _ => rfl
  | h :: t, b => by simp [listAppend, listAppend_eq_append t b]

theorem listRevAux_eq {α : Type} : ∀ (xs acc : List α), listRevAux α xs acc = xs.reverse ++ acc
  | [], acc => by simp [listRevAux]
  | h :: t, acc => by
    simp [listRevAux, listRevAux_eq t (h :: acc)]

theorem listRev_eq {α : Type} (xs : List α) : listRev α xs = xs.reverse := by
  unfold listRev
  rw [listRevAux_eq]
  simp

theorem natListEq_eq : ∀ (a b : List Nat), natListEq a b = true ↔ a = b
  | [], [] => by simp [natListEq]
  | [], _ :: _ => by simp [natListEq]
  | _ :: _, [] => by simp [natListEq]
  | ha :: ta, hb :: tb => by
    unfold natListEq
    by_cases h : Nat.beq ha hb = true
    · have heq : ha = hb := Nat.eq_of_beq_eq_true h
      subst heq
      simp [natListEq_eq ta tb]
    · have hne : ha ≠ hb := fun heq => h (by subst heq; exact Nat.beq_refl ha)
      simp [h, hne]

theorem natListMem_eq (x : Nat) : ∀ (xs : List Nat), natListMem x xs = true ↔ x ∈ xs
  | [] => by simp [natListMem]
  | h :: t => by
    unfold natListMem
    by_cases heq : Nat.beq x h = true
    · have hx : x = h := Nat.eq_of_beq_eq_true heq
      subst hx
      simp
    · have hne : x ≠ h := fun h' => heq (by subst h'; exact Nat.beq_refl x)
      simp [heq, hne, natListMem_eq x t]

/-- Kernel `substExpr` equals declarative `specSubst (substToFn sigma)`. -/
theorem substExpr_eq_specSubst (sigma : List SubstEntry) :
    ∀ (e : List Nat), substExpr sigma e = specSubst (substToFn sigma) e
  | [] => rfl
  | s :: rest => by
    unfold substExpr specSubst
    rw [List.flatMap_cons]
    have ih := substExpr_eq_specSubst sigma rest
    unfold specSubst at ih
    rw [ih]
    unfold substToFn
    cases h : substLookup sigma s with
    | none => simp
    | some repl => simp [natListAppend_eq_append]

theorem substVarExpr_eq_substToFn (sigma : List SubstEntry) (v : Nat) :
    substVarExpr sigma v = substToFn sigma v := by
  unfold substVarExpr substToFn
  rfl

/-- No two `Hyp.float` entries in `hyps` bind the same variable. -/
def UniqueFloatVars : List Hyp → Prop
  | [] => True
  | Hyp.ess _ _ :: rest => UniqueFloatVars rest
  | Hyp.float _ _ v :: rest =>
      (∀ lbl tc, Hyp.float lbl tc v ∉ rest) ∧ UniqueFloatVars rest

theorem hasActiveFloatForVar_false_iff (v : Nat) :
    ∀ (hyps : List Hyp), hasActiveFloatForVar hyps v = false ↔ (∀ lbl tc, Hyp.float lbl tc v ∉ hyps)
  | [] => by simp [hasActiveFloatForVar]
  | Hyp.ess _ _ :: rest => by
    unfold hasActiveFloatForVar
    rw [hasActiveFloatForVar_false_iff v rest]
    constructor
    · intro h lbl tc hmem
      rcases List.mem_cons.mp hmem with h1 | h2
      · cases h1
      · exact h lbl tc h2
    · intro h lbl tc hmem
      exact h lbl tc (List.mem_cons_of_mem _ hmem)
  | Hyp.float l tc hv :: rest => by
    unfold hasActiveFloatForVar
    by_cases heq : Nat.beq hv v = true
    · have hvv : hv = v := Nat.eq_of_beq_eq_true heq
      subst hvv
      simp only [heq, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; exact absurd (List.mem_cons_self ..) (h l tc)
    · have hne : hv ≠ v := fun h' => heq (by subst h'; exact Nat.beq_refl hv)
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rw [hasActiveFloatForVar_false_iff v rest]
      constructor
      · intro h lbl tc' hmem
        rcases List.mem_cons.mp hmem with h1 | h2
        · injection h1 with _ _ hv'; exact hne hv'.symm
        · exact h lbl tc' h2
      · intro h lbl tc' hmem
        exact h lbl tc' (List.mem_cons_of_mem _ hmem)

/-- If `v` is not bound by any `Hyp.float` in `hyps`, `buildSubst` preserves `substLookup _ v`. -/
theorem buildSubst_lookup_preserved (v : Nat) :
    ∀ (hyps : List Hyp) (exprs : List (List Nat)) (acc sigma : List SubstEntry),
      (∀ lbl tc, Hyp.float lbl tc v ∉ hyps) →
      buildSubst hyps exprs acc = some sigma →
      substLookup sigma v = substLookup acc v
  | [], [], acc, sigma, _, h => by
    simp [buildSubst] at h; subst h; rfl
  | [], _ :: _, _, _, _, h => by
    simp [buildSubst] at h
  | _ :: _, [], _, _, _, h => by
    simp [buildSubst] at h
  | Hyp.ess _ _ :: hrest, _ :: erest, acc, sigma, hnot, h => by
    simp only [buildSubst] at h
    exact buildSubst_lookup_preserved v hrest erest acc sigma
      (fun lbl tc hm => hnot lbl tc (List.mem_cons_of_mem _ hm)) h
  | Hyp.float l tc v' :: hrest, e :: erest, acc, sigma, hnot, h => by
    cases e with
    | nil => simp [buildSubst] at h
    | cons etc ebody =>
      unfold buildSubst at h
      dsimp only at h
      split at h
      · have hne : v' ≠ v := fun heq => by
          subst heq; exact hnot l tc (List.mem_cons_self ..)
        have ih := buildSubst_lookup_preserved v hrest erest (SubstEntry.mk v' ebody :: acc) sigma
          (fun lbl tc' hm => hnot lbl tc' (List.mem_cons_of_mem _ hm)) h
        rw [ih]
        have hbeq : Nat.beq v' v = false := by
          cases hb : Nat.beq v' v with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
        simp [substLookup, hbeq]
      · cases h

/-- Core bridge for hypotheses: if `mhyps` has unique float variables and `buildSubst` +
    `checkEssHyps` succeed, then `MatchHyps (substToFn sigma) (toSpecHyps mhyps) popped`. -/
theorem buildSubst_checkEssHyps_spec :
    ∀ (mhyps : List Hyp) (popped : List (List Nat)) (acc sigma : List SubstEntry),
      UniqueFloatVars mhyps →
      buildSubst mhyps popped acc = some sigma →
      checkEssHyps mhyps popped sigma = true →
      MatchHyps (substToFn sigma) (toSpecHyps mhyps) popped
  | [], [], _, _, _, _, _ => MatchHyps.nil
  | [], _ :: _, _, _, _, hsub, _ => by simp [buildSubst] at hsub
  | _ :: _, [], _, _, _, hsub, _ => by simp [buildSubst] at hsub
  | Hyp.ess _ hexpr :: hrest, e :: erest, acc, sigma, huniq, hsub, hess => by
    simp only [buildSubst] at hsub
    unfold checkEssHyps at hess
    dsimp only at hess
    split at hess
    · rename_i heq
      have hmatch : MatchHyp (substToFn sigma) (SpecHyp.ess hexpr) e := by
        have h1 := (natListEq_eq _ _).mp heq
        simp only [MatchHyp]
        rw [← h1, substExpr_eq_specSubst]
      exact MatchHyps.cons hmatch
        (buildSubst_checkEssHyps_spec hrest erest acc sigma huniq hsub hess)
    · cases hess
  | Hyp.float l tc v :: hrest, e :: erest, acc, sigma, ⟨hnot, huniq⟩, hsub, hess => by
    cases e with
    | nil => simp [buildSubst] at hsub
    | cons etc ebody =>
      unfold buildSubst at hsub
      dsimp only at hsub
      split at hsub
      · rename_i htc
        have htc_eq : etc = tc := Nat.eq_of_beq_eq_true htc
        subst htc_eq
        simp only [checkEssHyps] at hess
        have hlook := buildSubst_lookup_preserved v hrest erest (SubstEntry.mk v ebody :: acc) sigma hnot hsub
        have hval : substToFn sigma v = ebody := by
          unfold substToFn
          rw [hlook]
          simp [substLookup, Nat.beq_refl]
        have hmatch : MatchHyp (substToFn sigma) (SpecHyp.float etc v) (etc :: ebody) := by
          simp [MatchHyp, hval]
        exact MatchHyps.cons hmatch
          (buildSubst_checkEssHyps_spec hrest erest (SubstEntry.mk v ebody :: acc) sigma huniq hsub hess)
      · cases hsub

theorem mem_exprVars (activeVars : NatMap Bool) (u : Nat) :
    ∀ (e : List Nat), u ∈ exprVars activeVars e ↔ u ∈ e ∧ natMapHasBool activeVars u = true
  | [] => by simp [exprVars]
  | s :: rest => by
    unfold exprVars
    by_cases hs : natMapHasBool activeVars s = true
    · simp only [hs, ↓reduceIte, List.mem_cons, mem_exprVars activeVars u rest]
      constructor
      · rintro (rfl | ⟨hm, hv⟩)
        · exact ⟨Or.inl rfl, hs⟩
        · exact ⟨Or.inr hm, hv⟩
      · rintro ⟨rfl | hm, hv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hv⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_exprVars activeVars u rest]
      constructor
      · rintro ⟨hm, hv⟩; exact ⟨Or.inr hm, hv⟩
      · rintro ⟨rfl | hm, hv⟩
        · exact absurd hv hs
        · exact ⟨hm, hv⟩

theorem checkDvOne_sound (dvs : NatMap (List Nat)) (u : Nat) :
    ∀ (vs : List Nat), checkDvOne dvs u vs = true → ∀ w ∈ vs, hasDv dvs u w = true
  | [], _, _, hw => by cases hw
  | v :: rest, h, w, hw => by
    unfold checkDvOne at h
    split at h
    · rcases List.mem_cons.mp hw with rfl | hrest
      · assumption
      · exact checkDvOne_sound dvs u rest h w hrest
    · cases h

theorem checkDvLists_sound (dvs : NatMap (List Nat)) :
    ∀ (us vs : List Nat), checkDvLists dvs us vs = true → ∀ u ∈ us, ∀ w ∈ vs, hasDv dvs u w = true
  | [], _, _, _, hu, _, _ => by cases hu
  | u :: rest, vs, h, u', hu', w, hw => by
    unfold checkDvLists at h
    split at h
    · rcases List.mem_cons.mp hu' with rfl | hrest
      · exact checkDvOne_sound dvs u' vs ‹_› w hw
      · exact checkDvLists_sound dvs rest vs h u' hrest w hw
    · cases h

/-- Core bridge for distinct-variable checks: `checkMandDvs = true` implies declarative `RespectsDvs`. -/
theorem checkMandDvs_spec
    (sigma : List SubstEntry) (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat))
    (isDv : Nat → Nat → Prop)
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w) :
    ∀ (mdvs : List DvPair),
      checkMandDvs mdvs sigma activeVars activeDvs = true →
      RespectsDvs (fun s => natMapHasBool activeVars s = true) isDv (substToFn sigma) (toSpecDvs mdvs)
  | [], _ => by
    intro p hp; cases hp
  | DvPair.mk x y :: rest, h => by
    unfold checkMandDvs at h
    dsimp only at h
    split at h
    · rename_i hchk
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · intro u hu huv w hw hwv
        have hu' : u ∈ exprVars activeVars (substVarExpr sigma x) :=
          (mem_exprVars activeVars u _).mpr ⟨by rw [substVarExpr_eq_substToFn]; exact hu, huv⟩
        have hw' : w ∈ exprVars activeVars (substVarExpr sigma y) :=
          (mem_exprVars activeVars w _).mpr ⟨by rw [substVarExpr_eq_substToFn]; exact hw, hwv⟩
        exact hdv_sound u w (checkDvLists_sound activeDvs _ _ hchk u hu' w hw')
      · exact checkMandDvs_spec sigma activeVars activeDvs isDv hdv_sound rest h p hrest
    · cases h

/-!
# Section 3: NatMap & Stack Helpers
-/

theorem popNAux_mem : ∀ (n : Nat) (stack acc popped rest : List (List Nat)),
    popNAux n stack acc = some (PopRes.mk popped rest) →
    (∀ e ∈ popped, e ∈ stack ∨ e ∈ acc) ∧ (∀ e ∈ rest, e ∈ stack)
  | 0, stack, acc, popped, rest, h => by
    simp [popNAux] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun e he => Or.inr he, fun e he => he⟩
  | n + 1, [], acc, popped, rest, h => by
    simp [popNAux] at h
  | n + 1, top :: srest, acc, popped, rest, h => by
    simp [popNAux] at h
    have ⟨hp, hr⟩ := popNAux_mem n srest (top :: acc) popped rest h
    refine ⟨?_, ?_⟩
    · intro e he
      rcases hp e he with hs | ha
      · exact Or.inl (List.mem_cons_of_mem top hs)
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr ha'
    · intro e he
      exact List.mem_cons_of_mem top (hr e he)

def AllInMap {Val : Type} (P : Val → Prop) : NatMap Val → Prop
  | NatMap.empty => True
  | NatMap.node v l r => (∀ x, v = some x → P x) ∧ AllInMap P l ∧ AllInMap P r

theorem allInMap_empty {Val : Type} (P : Val → Prop) : AllInMap P (natMapEmpty Val) :=
  trivial

theorem allInMap_getFuel {Val : Type} (P : Val → Prop) :
    ∀ (fuel : Nat) (m : NatMap Val) (k : Nat) (x : Val),
      AllInMap P m → natMapGetFuel Val fuel m k = some x → P x
  | 0, _, _, _, _, h => by simp [natMapGetFuel] at h
  | _ + 1, NatMap.empty, _, _, _, h => by simp [natMapGetFuel] at h
  | f + 1, NatMap.node v l r, k, x, ⟨hv, hl, hr⟩, h => by
    unfold natMapGetFuel at h
    dsimp only at h
    split at h
    · exact hv x h
    · split at h
      · exact allInMap_getFuel P f l _ x hl h
      · exact allInMap_getFuel P f r _ x hr h

theorem allInMap_get {Val : Type} (P : Val → Prop) (m : NatMap Val) (k : Nat) (x : Val)
    (hm : AllInMap P m) (h : natMapGet Val m k = some x) : P x :=
  allInMap_getFuel P 24 m k x hm h

theorem allInMap_setFuel {Val : Type} (P : Val → Prop) :
    ∀ (fuel : Nat) (m : NatMap Val) (k : Nat) (v : Val),
      AllInMap P m → P v → AllInMap P (natMapSetFuel Val fuel m k v)
  | 0, m, _, _, hm, _ => hm
  | f + 1, NatMap.empty, k, v, _, hv => by
    unfold natMapSetFuel
    dsimp only
    split
    · exact ⟨fun x hx => by injection hx with h; subst h; exact hv, trivial, trivial⟩
    · split
      · exact ⟨(fun _ hx => nomatch hx), allInMap_setFuel P f NatMap.empty _ v trivial hv, trivial⟩
      · exact ⟨(fun _ hx => nomatch hx), trivial, allInMap_setFuel P f NatMap.empty _ v trivial hv⟩
  | f + 1, NatMap.node cur l r, k, v, ⟨hcur, hl, hr⟩, hv => by
    unfold natMapSetFuel
    dsimp only
    split
    · exact ⟨fun x hx => by injection hx with h; subst h; exact hv, hl, hr⟩
    · split
      · exact ⟨hcur, allInMap_setFuel P f l _ v hl hv, hr⟩
      · exact ⟨hcur, hl, allInMap_setFuel P f r _ v hr hv⟩

theorem allInMap_set {Val : Type} (P : Val → Prop) (m : NatMap Val) (k : Nat) (v : Val)
    (hm : AllInMap P m) (hv : P v) : AllInMap P (natMapSet Val m k v) :=
  allInMap_setFuel P 24 m k v hm hv

theorem allInMap_indexHypsAux (P : List Nat → Prop) :
    ∀ (hyps : List Hyp) (idx : Nat) (m : NatMap (List Nat)),
      (∀ h ∈ hyps, P (hypExpr h)) →
      AllInMap P m →
      AllInMap P (indexHypsAux hyps idx m)
  | [], _, m, _, hm => hm
  | h :: rest, idx, m, hhyps, hm => by
    unfold indexHypsAux
    apply allInMap_indexHypsAux P rest (idx + 1) _
    · intro h' hh'
      exact hhyps h' (List.mem_cons_of_mem h hh')
    · exact allInMap_set P m idx (hypExpr h) hm (hhyps h (List.mem_cons_self ..))

/-!
# Section 4: Soundness of `checkTheorem` Against Declarative `SpecDerivable`
-/

theorem applyAssertion_sound
    (Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop)
    (isDv : Nat → Nat → Prop)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat))
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w)
    (a : Assertion) (stack stack2 : List (List Nat))
    (hrule : Rules (toSpecAssertion a))
    (huniq : UniqueFloatVars (assertionMandHyps a))
    (hstack : ∀ e ∈ stack, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e)
    (happ : applyAssertion a stack activeVars activeDvs = StackRes.ok stack2) :
    ∀ e ∈ stack2, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e := by
  cases a with
  | mk isAx albl astmt mhyps mdvs =>
    unfold applyAssertion at happ
    dsimp only at happ
    cases hpop : popNAux (listLen Hyp mhyps) stack [] with
    | none => simp [hpop] at happ
    | some pr =>
      cases pr with
      | mk popped rest =>
        simp [hpop] at happ
        cases hsub : buildSubst mhyps popped [] with
        | none => simp [hsub] at happ
        | some sigma =>
          simp [hsub] at happ
          split at happ
          · split at happ
            · injection happ with heq
              subst heq
              have ⟨hp, hr⟩ := popNAux_mem _ _ _ _ _ hpop
              have hpop_der : ∀ e ∈ popped,
                  SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e := by
                intro e he
                rcases hp e he with hs | ha
                · exact hstack e hs
                · cases ha
              intro e he
              rcases List.mem_cons.mp he with rfl | hrest
              · rw [substExpr_eq_specSubst]
                exact SpecDerivable.apply (toSpecAssertion (Assertion.mk isAx albl astmt mhyps mdvs))
                  popped (substToFn sigma) hrule hpop_der
                  (buildSubst_checkEssHyps_spec mhyps popped [] sigma huniq hsub ‹_›)
                  (checkMandDvs_spec sigma activeVars activeDvs isDv hdv_sound mdvs ‹_›)
              · exact hstack e (hr e hrest)
            · cases happ
          · cases happ

theorem stepLabel_sound
    (Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop)
    (isDv : Nat → Nat → Prop)
    (activeHyps : NatMap Hyp) (assertions : NatMap Assertion)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat))
    (hhyps_sound : AllInMap (fun h => ActiveHyp (hypExpr h)) activeHyps)
    (hass_sound : AllInMap (fun a => UniqueFloatVars (assertionMandHyps a) ∧ Rules (toSpecAssertion a)) assertions)
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w)
    (lbl : Nat) (stack stack2 : List (List Nat))
    (hstack : ∀ e ∈ stack, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e)
    (hstep : stepLabel lbl stack activeHyps assertions activeVars activeDvs = StackRes.ok stack2) :
    ∀ e ∈ stack2, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e := by
  unfold stepLabel at hstep
  split at hstep
  · cases hstep
  · cases hhyp : natMapGet Hyp activeHyps lbl with
    | some h =>
      simp [hhyp] at hstep
      subst hstep
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact SpecDerivable.hyp (hypExpr h) (allInMap_get _ activeHyps lbl h hhyps_sound hhyp)
      · exact hstack e hrest
    | none =>
      simp [hhyp] at hstep
      cases hass : natMapGet Assertion assertions lbl with
      | none => simp [hass] at hstep
      | some a =>
        simp [hass] at hstep
        have ⟨huniq, hrule⟩ := allInMap_get _ assertions lbl a hass_sound hass
        exact applyAssertion_sound Rules ActiveHyp isDv activeVars activeDvs hdv_sound
          a stack stack2 hrule huniq hstack hstep

theorem checkNormalSteps_sound
    (Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop)
    (isDv : Nat → Nat → Prop)
    (activeHyps : NatMap Hyp) (assertions : NatMap Assertion)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat))
    (hhyps_sound : AllInMap (fun h => ActiveHyp (hypExpr h)) activeHyps)
    (hass_sound : AllInMap (fun a => UniqueFloatVars (assertionMandHyps a) ∧ Rules (toSpecAssertion a)) assertions)
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w) :
    ∀ (steps : List Nat) (stack stack2 : List (List Nat)),
      (∀ e ∈ stack, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e) →
      checkNormalSteps steps stack activeHyps assertions activeVars activeDvs = StackRes.ok stack2 →
      ∀ e ∈ stack2, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e
  | [], stack, stack2, hstack, h => by
    simp [checkNormalSteps] at h; subst h; exact hstack
  | lbl :: rest, stack, stack2, hstack, h => by
    unfold checkNormalSteps at h
    cases hs : stepLabel lbl stack activeHyps assertions activeVars activeDvs with
    | err c => simp [hs] at h
    | ok s1 =>
      simp [hs] at h
      have hs1 := stepLabel_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
        hhyps_sound hass_sound hdv_sound lbl stack s1 hstack hs
      exact checkNormalSteps_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
        hhyps_sound hass_sound hdv_sound rest s1 stack2 hs1 h

theorem execCompressedIndex_sound
    (Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop)
    (isDv : Nat → Nat → Prop)
    (activeHyps : NatMap Hyp) (assertions : NatMap Assertion)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat))
    (hhyps_sound : AllInMap (fun h => ActiveHyp (hypExpr h)) activeHyps)
    (hass_sound : AllInMap (fun a => UniqueFloatVars (assertionMandHyps a) ∧ Rules (toSpecAssertion a)) assertions)
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w)
    (idx mCount nCount savedCount : Nat)
    (mandMap : NatMap (List Nat)) (labelMap : NatMap Nat) (savedMap : NatMap (List Nat))
    (stack stack2 : List (List Nat))
    (hmand : AllInMap (SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv) mandMap)
    (hsaved : AllInMap (SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv) savedMap)
    (hstack : ∀ e ∈ stack, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e)
    (hexec : execCompressedIndex idx mCount nCount savedCount mandMap labelMap savedMap stack activeHyps assertions activeVars activeDvs = StackRes.ok stack2) :
    ∀ e ∈ stack2, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e := by
  unfold execCompressedIndex at hexec
  split at hexec
  · cases hexec
  · split at hexec
    · cases hg : natMapGet (List Nat) mandMap (LexLeanRuntime.subtract idx 1) with
      | none => simp [hg] at hexec
      | some e =>
        simp [hg] at hexec
        subst hexec
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact allInMap_get _ mandMap _ x hmand hg
        · exact hstack x hrest
    · split at hexec
      · cases hg : natMapGet Nat labelMap (LexLeanRuntime.subtract idx (mCount + 1)) with
        | none => simp [hg] at hexec
        | some lbl =>
          simp [hg] at hexec
          exact stepLabel_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
            hhyps_sound hass_sound hdv_sound lbl stack stack2 hstack hexec
      · split at hexec
        · cases hg : natMapGet (List Nat) savedMap (LexLeanRuntime.subtract idx (mCount + nCount + 1)) with
          | none => simp [hg] at hexec
          | some e =>
            simp [hg] at hexec
            subst hexec
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact allInMap_get _ savedMap _ x hsaved hg
            · exact hstack x hrest
        · cases hexec

def CompStateDerivable
    (Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop)
    (isVar : Nat → Prop)
    (isDv : Nat → Nat → Prop) : CompState → Prop
  | CompState.mk _ stack savedMap _ =>
      (∀ e ∈ stack, SpecDerivable Rules ActiveHyp isVar isDv e) ∧
      AllInMap (SpecDerivable Rules ActiveHyp isVar isDv) savedMap

theorem finishComp_sound
    (Rules : SpecAssertion → Prop) (ActiveHyp : List Nat → Prop)
    (isVar : Nat → Prop) (isDv : Nat → Nat → Prop)
    (st : CompState) (stack2 : List (List Nat))
    (hst : CompStateDerivable Rules ActiveHyp isVar isDv st)
    (hfin : finishComp st = StackRes.ok stack2) :
    ∀ e ∈ stack2, SpecDerivable Rules ActiveHyp isVar isDv e := by
  cases st with
  | mk acc stack savedMap savedCount =>
    unfold finishComp at hfin
    dsimp only at hfin
    split at hfin
    · injection hfin with heq; subst heq; exact hst.1
    · cases hfin

theorem stepCompressedByte_sound
    (Rules : SpecAssertion → Prop) (ActiveHyp : List Nat → Prop) (isDv : Nat → Nat → Prop)
    (activeHyps : NatMap Hyp) (assertions : NatMap Assertion)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat))
    (hhyps_sound : AllInMap (fun h => ActiveHyp (hypExpr h)) activeHyps)
    (hass_sound : AllInMap (fun a => UniqueFloatVars (assertionMandHyps a) ∧ Rules (toSpecAssertion a)) assertions)
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w)
    (mCount nCount : Nat) (mandMap : NatMap (List Nat)) (labelMap : NatMap Nat)
    (hmand : AllInMap (SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv) mandMap)
    (b : Nat) (st st2 : CompState)
    (hst : CompStateDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv st)
    (hstep : stepCompressedByte b st (CompCtx.mk mCount nCount mandMap labelMap activeHyps assertions activeVars activeDvs) = CompStepRes.ok st2) :
    CompStateDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv st2 := by
  cases st with
  | mk acc stack savedMap savedCount =>
    rcases hst with ⟨hstack, hsaved⟩
    unfold stepCompressedByte at hstep
    dsimp only at hstep
    by_cases hsp : isSpaceByte b = true
    · simp [hsp] at hstep; subst hstep; exact ⟨hstack, hsaved⟩
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hq : Nat.beq b 63 = true
      · simp [hq] at hstep
      · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hat : (Nat.ble 65 b && Nat.ble b 84) = true
        · simp only [hat, ↓reduceIte] at hstep
          cases hex : execCompressedIndex
              ((LexLeanRuntime.multiply acc 20 : Nat) + (LexLeanRuntime.subtract b 64 : Nat))
              mCount nCount savedCount mandMap labelMap savedMap stack
              activeHyps assertions activeVars activeDvs with
          | err c => simp [hex] at hstep
          | ok s2 =>
            simp [hex] at hstep
            subst hstep
            exact ⟨execCompressedIndex_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
              hhyps_sound hass_sound hdv_sound _ mCount nCount savedCount mandMap labelMap savedMap
              stack s2 hmand hsaved hstack hex, hsaved⟩
        · simp only [hat, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases huy : (Nat.ble 85 b && Nat.ble b 89) = true
          · simp only [huy, ↓reduceIte] at hstep
            injection hstep with hst2; subst hst2
            exact ⟨hstack, hsaved⟩
          · simp only [huy, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hz : Nat.beq b 90 = true
            · simp only [hz, ↓reduceIte] at hstep
              by_cases hacc : Nat.beq acc 0 = true
              · simp only [hacc, ↓reduceIte] at hstep
                cases stack with
                | nil => cases hstep
                | cons top rest =>
                  simp only [CompStepRes.ok.injEq] at hstep
                  subst hstep
                  refine ⟨hstack, allInMap_set _ savedMap savedCount top hsaved (hstack top (List.mem_cons_self ..))⟩
              · simp [hacc] at hstep
            · simp [hz] at hstep

theorem checkCompressedBytes_sound
    (Rules : SpecAssertion → Prop) (ActiveHyp : List Nat → Prop) (isDv : Nat → Nat → Prop)
    (activeHyps : NatMap Hyp) (assertions : NatMap Assertion)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat))
    (hhyps_sound : AllInMap (fun h => ActiveHyp (hypExpr h)) activeHyps)
    (hass_sound : AllInMap (fun a => UniqueFloatVars (assertionMandHyps a) ∧ Rules (toSpecAssertion a)) assertions)
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w)
    (mCount nCount : Nat) (mandMap : NatMap (List Nat)) (labelMap : NatMap Nat)
    (hmand : AllInMap (SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv) mandMap) :
    ∀ (bytes : List Nat) (st : CompState) (stack2 : List (List Nat)),
      CompStateDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv st →
      checkCompressedBytes bytes st (CompCtx.mk mCount nCount mandMap labelMap activeHyps assertions activeVars activeDvs) = StackRes.ok stack2 →
      ∀ e ∈ stack2, SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv e
  | [], st, stack2, hst, h =>
      finishComp_sound Rules ActiveHyp _ isDv st stack2 hst h
  | b :: rest, st, stack2, hst, h => by
    unfold checkCompressedBytes at h
    cases hs : stepCompressedByte b st (CompCtx.mk mCount nCount mandMap labelMap activeHyps assertions activeVars activeDvs) with
    | err c => simp [hs] at h
    | ok st1 =>
      simp [hs] at h
      have hst1 := stepCompressedByte_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
        hhyps_sound hass_sound hdv_sound mCount nCount mandMap labelMap hmand b st st1 hst hs
      exact checkCompressedBytes_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
        hhyps_sound hass_sound hdv_sound mCount nCount mandMap labelMap hmand rest st1 stack2 hst1 h

theorem checkFinalStack_sound
    (P : List Nat → Prop) (stack : List (List Nat)) (stmt : List Nat)
    (hstack : ∀ e ∈ stack, P e)
    (hfin : checkFinalStack stack stmt = VerifyResult.ok) :
    P stmt := by
  cases stack with
  | nil => simp [checkFinalStack] at hfin
  | cons top rest =>
    cases rest with
    | cons _ _ => simp [checkFinalStack] at hfin
    | nil =>
      unfold checkFinalStack at hfin
      dsimp only at hfin
      split at hfin
      · rename_i heq
        have h := (natListEq_eq top stmt).mp heq
        rw [← h]
        exact hstack top (List.mem_cons_self ..)
      · cases hfin

/-- MAIN SINGLE-THEOREM SOUNDNESS THEOREM (Declarative Spec):
    Whenever `checkTheorem` returns `VerifyResult.ok`, `stmt` is `SpecDerivable`
    under the independent Metamath book (§§4.2–4.3) specification. -/
theorem checkTheorem_sound
    (Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop)
    (isDv : Nat → Nat → Prop)
    (stmt : List Nat) (mandHyps : List Hyp) (activeHyps : NatMap Hyp)
    (assertions : NatMap Assertion) (activeVars : NatMap Bool)
    (activeDvs : NatMap (List Nat)) (proof : ProofData)
    (hmand_active : ∀ h ∈ mandHyps, ActiveHyp (hypExpr h))
    (hhyps_sound : AllInMap (fun h => ActiveHyp (hypExpr h)) activeHyps)
    (hass_sound : AllInMap (fun a => UniqueFloatVars (assertionMandHyps a) ∧ Rules (toSpecAssertion a)) assertions)
    (hdv_sound : ∀ u w, hasDv activeDvs u w = true → u ≠ w ∧ isDv u w)
    (hok : checkTheorem stmt mandHyps activeHyps assertions activeVars activeDvs proof = VerifyResult.ok) :
    SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv stmt := by
  cases proof with
  | normal steps =>
    unfold checkTheorem at hok
    dsimp only at hok
    cases hrun : checkNormalSteps steps [] activeHyps assertions activeVars activeDvs with
    | err c => simp [hrun] at hok
    | ok stack =>
      simp [hrun] at hok
      have hst := checkNormalSteps_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
        hhyps_sound hass_sound hdv_sound steps [] stack (fun _ h => by cases h) hrun
      exact checkFinalStack_sound _ stack stmt hst hok
  | compressed labels codeBytes =>
    unfold checkTheorem at hok
    dsimp only at hok
    cases hrun : checkCompressedBytes codeBytes
        (CompState.mk 0 [] (natMapEmpty (List Nat)) 0)
        (CompCtx.mk (listLen Hyp mandHyps) (listLen Nat labels)
          (indexHypsAux mandHyps 0 (natMapEmpty (List Nat)))
          (indexNatsAux labels 0 (natMapEmpty Nat))
          activeHyps assertions activeVars activeDvs) with
    | err c => simp [hrun] at hok
    | ok stack =>
      simp [hrun] at hok
      have hmand : AllInMap (SpecDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv)
          (indexHypsAux mandHyps 0 (natMapEmpty (List Nat))) := by
        apply allInMap_indexHypsAux
        · intro h hh
          exact SpecDerivable.hyp (hypExpr h) (hmand_active h hh)
        · exact allInMap_empty _
      have hst0 : CompStateDerivable Rules ActiveHyp (fun s => natMapHasBool activeVars s = true) isDv
          (CompState.mk 0 [] (natMapEmpty (List Nat)) 0) :=
        ⟨(fun _ h => nomatch h), allInMap_empty _⟩
      have hst := checkCompressedBytes_sound Rules ActiveHyp isDv activeHyps assertions activeVars activeDvs
        hhyps_sound hass_sound hdv_sound (listLen Hyp mandHyps) (listLen Nat labels)
        (indexHypsAux mandHyps 0 (natMapEmpty (List Nat)))
        (indexNatsAux labels 0 (natMapEmpty Nat))
        hmand codeBytes _ stack hst0 hrun
      exact checkFinalStack_sound _ stack stmt hst hok

/-!
# Section 5: Proof of `stepStmt` and End-to-End `checkDatabase` Soundness
-/

def ActiveHypOf (ahyps : List Hyp) (e : List Nat) : Prop :=
  ∃ h ∈ ahyps, hypExpr h = e

def ActiveVarOf (frames : List Frame) (s : Nat) : Prop :=
  natMapHasBool (collectActiveVars frames (natMapEmpty Bool)) s = true

def ActiveDvOf (dvs : List DvPair) (u w : Nat) : Prop :=
  DvPair.mk u w ∈ dvs ∨ DvPair.mk w u ∈ dvs

/-- Key-aware trie invariant for `NatMap`: every entry at path `(base, shift)` satisfies `P base x`. -/
def KeyedInMap {Val : Type} (P : Nat → Val → Prop) (shift base : Nat) : NatMap Val → Prop
  | NatMap.empty => True
  | NatMap.node v l r =>
      (∀ x, v = some x → P base x) ∧
      KeyedInMap P (2 * shift) base l ∧
      KeyedInMap P (2 * shift) (base + shift) r

theorem keyedInMap_empty {Val : Type} (P : Nat → Val → Prop) (shift base : Nat) :
    KeyedInMap P shift base (natMapEmpty Val) := trivial

private theorem mul_even_step (base shift k : Nat) (h : k % 2 = 0) :
    base + 2 * shift * (k / 2) = base + shift * k := by
  have hk : 2 * (k / 2) = k := by omega
  calc base + 2 * shift * (k / 2)
      = base + shift * (2 * (k / 2)) := by rw [Nat.mul_comm 2 shift, Nat.mul_assoc]
    _ = base + shift * k := by rw [hk]

private theorem mul_odd_step (base shift k : Nat) (h : k % 2 = 1) :
    base + shift + 2 * shift * (k / 2) = base + shift * k := by
  have hk : 1 + 2 * (k / 2) = k := by omega
  calc base + shift + 2 * shift * (k / 2)
      = base + (shift * 1 + shift * (2 * (k / 2))) := by
          rw [Nat.mul_one, Nat.mul_comm 2 shift, Nat.mul_assoc, Nat.add_assoc]
    _ = base + shift * (1 + 2 * (k / 2)) := by rw [← Nat.mul_add]
    _ = base + shift * k := by rw [hk]

theorem keyedInMap_getFuel {Val : Type} (P : Nat → Val → Prop) :
    ∀ (fuel : Nat) (m : NatMap Val) (shift base k : Nat) (x : Val),
      KeyedInMap P shift base m →
      natMapGetFuel Val fuel m k = some x →
      P (base + shift * k) x
  | 0, _, _, _, _, _, _, h => by simp [natMapGetFuel] at h
  | _ + 1, NatMap.empty, _, _, _, _, _, h => by simp [natMapGetFuel] at h
  | f + 1, NatMap.node v l r, shift, base, k, x, ⟨hv, hl, hr⟩, h => by
    unfold natMapGetFuel at h
    dsimp only at h
    split at h
    · rename_i hk0
      have hk : k = 0 := Nat.eq_of_beq_eq_true hk0
      subst hk
      simpa using hv x h
    · split at h
      · rename_i hrem
        have hrem0 : k % 2 = 0 := by
          have h1 := Nat.eq_of_beq_eq_true hrem
          simpa [LexLeanRuntime.remainder] using h1
        have hih := keyedInMap_getFuel P f l (2 * shift) base (k / 2) x hl
          (by simpa [LexLeanRuntime.quotient] using h)
        rwa [mul_even_step base shift k hrem0] at hih
      · rename_i hrem
        have hrem1 : k % 2 = 1 := by
          have hne : k % 2 ≠ 0 := fun h0 => hrem (by simp [LexLeanRuntime.remainder, h0])
          omega
        have hih := keyedInMap_getFuel P f r (2 * shift) (base + shift) (k / 2) x hr
          (by simpa [LexLeanRuntime.quotient] using h)
        rwa [mul_odd_step base shift k hrem1] at hih

theorem keyedInMap_setFuel {Val : Type} (P : Nat → Val → Prop) :
    ∀ (fuel : Nat) (m : NatMap Val) (shift base k : Nat) (v : Val),
      KeyedInMap P shift base m →
      P (base + shift * k) v →
      KeyedInMap P shift base (natMapSetFuel Val fuel m k v)
  | 0, m, _, _, _, _, hm, _ => hm
  | f + 1, NatMap.empty, shift, base, k, v, _, hv => by
    unfold natMapSetFuel; dsimp only
    split
    · rename_i hk0
      have hk : k = 0 := Nat.eq_of_beq_eq_true hk0
      subst hk
      exact ⟨fun x hx => by injection hx with h; subst h; simpa using hv, trivial, trivial⟩
    · split
      · rename_i hrem
        have hrem0 : k % 2 = 0 := by
          have h1 := Nat.eq_of_beq_eq_true hrem
          simpa [LexLeanRuntime.remainder] using h1
        have hv' : P (base + 2 * shift * (k / 2)) v := by rwa [mul_even_step base shift k hrem0]
        refine ⟨(fun _ hx => nomatch hx), ?_, trivial⟩
        simpa [LexLeanRuntime.quotient] using keyedInMap_setFuel P f NatMap.empty (2 * shift) base (k / 2) v trivial hv'
      · rename_i hrem
        have hrem1 : k % 2 = 1 := by
          have hne : k % 2 ≠ 0 := fun h0 => hrem (by simp [LexLeanRuntime.remainder, h0])
          omega
        have hv' : P (base + shift + 2 * shift * (k / 2)) v := by rwa [mul_odd_step base shift k hrem1]
        refine ⟨(fun _ hx => nomatch hx), trivial, ?_⟩
        simpa [LexLeanRuntime.quotient] using keyedInMap_setFuel P f NatMap.empty (2 * shift) (base + shift) (k / 2) v trivial hv'
  | f + 1, NatMap.node cur l r, shift, base, k, v, ⟨hcur, hl, hr⟩, hv => by
    unfold natMapSetFuel; dsimp only
    split
    · rename_i hk0
      have hk : k = 0 := Nat.eq_of_beq_eq_true hk0
      subst hk
      exact ⟨fun x hx => by injection hx with h; subst h; simpa using hv, hl, hr⟩
    · split
      · rename_i hrem
        have hrem0 : k % 2 = 0 := by
          have h1 := Nat.eq_of_beq_eq_true hrem
          simpa [LexLeanRuntime.remainder] using h1
        have hv' : P (base + 2 * shift * (k / 2)) v := by rwa [mul_even_step base shift k hrem0]
        refine ⟨hcur, ?_, hr⟩
        simpa [LexLeanRuntime.quotient] using keyedInMap_setFuel P f l (2 * shift) base (k / 2) v hl hv'
      · rename_i hrem
        have hrem1 : k % 2 = 1 := by
          have hne : k % 2 ≠ 0 := fun h0 => hrem (by simp [LexLeanRuntime.remainder, h0])
          omega
        have hv' : P (base + shift + 2 * shift * (k / 2)) v := by rwa [mul_odd_step base shift k hrem1]
        refine ⟨hcur, hl, ?_⟩
        simpa [LexLeanRuntime.quotient] using keyedInMap_setFuel P f r (2 * shift) (base + shift) (k / 2) v hr hv'

theorem keyedInMap_get {Val : Type} (P : Nat → Val → Prop) (m : NatMap Val) (k : Nat) (x : Val)
    (hm : KeyedInMap P 1 0 m) (h : natMapGet Val m k = some x) : P k x := by
  have h1 := keyedInMap_getFuel P 24 m 1 0 k x hm h
  simpa using h1

theorem keyedInMap_set {Val : Type} (P : Nat → Val → Prop) (m : NatMap Val) (k : Nat) (v : Val)
    (hm : KeyedInMap P 1 0 m) (hv : P k v) : KeyedInMap P 1 0 (natMapSet Val m k v) :=
  keyedInMap_setFuel P 24 m 1 0 k v hm (by simpa using hv)

theorem addDvPair_keyed (isDv : Nat → Nat → Prop) (hsym : ∀ x y, isDv x y → isDv y x)
    (m : NatMap (List Nat)) (u v : Nat)
    (hm : KeyedInMap (fun a bs => ∀ b ∈ bs, isDv a b) 1 0 m)
    (huv : isDv u v) :
    KeyedInMap (fun a bs => ∀ b ∈ bs, isDv a b) 1 0 (addDvPair m u v) := by
  unfold addDvPair
  dsimp only
  by_cases hle : Nat.ble u v = true
  · simp only [hle, ↓reduceIte]
    cases hget : natMapGet (List Nat) m u with
    | none =>
      apply keyedInMap_set (fun a bs => ∀ b ∈ bs, isDv a b) m u [v] hm
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hnil
      · exact huv
      · cases hnil
    | some bs =>
      by_cases hmem : natListMem v bs = true
      · simp [hmem, hm]
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
        apply keyedInMap_set (fun a bs => ∀ b ∈ bs, isDv a b) m u (v :: bs) hm
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hrest
        · exact huv
        · exact keyedInMap_get (fun a bs => ∀ b ∈ bs, isDv a b) m u bs hm hget b hrest
  · simp only [hle, Bool.false_eq_true, ↓reduceIte]
    cases hget : natMapGet (List Nat) m v with
    | none =>
      apply keyedInMap_set (fun a bs => ∀ b ∈ bs, isDv a b) m v [u] hm
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hnil
      · exact hsym _ _ huv
      · cases hnil
    | some bs =>
      by_cases hmem : natListMem u bs = true
      · simp [hmem, hm]
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
        apply keyedInMap_set (fun a bs => ∀ b ∈ bs, isDv a b) m v (u :: bs) hm
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hrest
        · exact hsym _ _ huv
        · exact keyedInMap_get (fun a bs => ∀ b ∈ bs, isDv a b) m v bs hm hget b hrest

theorem addDvPairsList_keyed (isDv : Nat → Nat → Prop) (hsym : ∀ x y, isDv x y → isDv y x) :
    ∀ (pairs : List DvPair) (m : NatMap (List Nat)),
      KeyedInMap (fun a bs => ∀ b ∈ bs, isDv a b) 1 0 m →
      (∀ p ∈ pairs, match p with | DvPair.mk u v => isDv u v) →
      KeyedInMap (fun a bs => ∀ b ∈ bs, isDv a b) 1 0 (addDvPairsList pairs m)
  | [], m, hm, _ => hm
  | DvPair.mk u v :: rest, m, hm, hp => by
    unfold addDvPairsList
    apply addDvPairsList_keyed isDv hsym rest _
    · exact addDvPair_keyed isDv hsym m u v hm (hp (DvPair.mk u v) (List.mem_cons_self ..))
    · intro p hpm; exact hp p (List.mem_cons_of_mem _ hpm)

theorem collectActiveDvsMap_keyed (isDv : Nat → Nat → Prop) (hsym : ∀ x y, isDv x y → isDv y x) :
    ∀ (frames : List Frame) (acc : NatMap (List Nat)),
      KeyedInMap (fun a bs => ∀ b ∈ bs, isDv a b) 1 0 acc →
      (∀ p ∈ collectActiveDvsList frames, match p with | DvPair.mk u v => isDv u v) →
      KeyedInMap (fun a bs => ∀ b ∈ bs, isDv a b) 1 0 (collectActiveDvsMap frames acc)
  | [], acc, hacc, _ => hacc
  | Frame.mk _ dvs _ :: rest, acc, hacc, hp => by
    unfold collectActiveDvsMap
    apply collectActiveDvsMap_keyed isDv hsym rest _
    · apply addDvPairsList_keyed isDv hsym dvs acc hacc
      intro p hpm
      apply hp p
      simp [collectActiveDvsList, listAppend_eq_append, hpm]
    · intro p hpm
      apply hp p
      simp [collectActiveDvsList, listAppend_eq_append, hpm]

theorem hasDv_collectActiveDvsMap_sound (frames : List Frame) (u w : Nat)
    (h : hasDv (collectActiveDvsMap frames (natMapEmpty (List Nat))) u w = true) :
    u ≠ w ∧ ActiveDvOf (collectActiveDvsList frames) u w := by
  have hsym : ∀ x y, ActiveDvOf (collectActiveDvsList frames) x y →
      ActiveDvOf (collectActiveDvsList frames) y x := by
    intro x y hxy; rcases hxy with h1 | h2; exact Or.inr h1; exact Or.inl h2
  have hkey := collectActiveDvsMap_keyed (ActiveDvOf (collectActiveDvsList frames)) hsym frames
    (natMapEmpty (List Nat)) (keyedInMap_empty _ 1 0) (fun p hp => by cases p; exact Or.inl hp)
  unfold hasDv at h
  dsimp only at h
  by_cases heq : Nat.beq u w = true
  · simp [heq] at h
  · have hne : u ≠ w := fun h' => heq (by subst h'; exact Nat.beq_refl u)
    simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hle : Nat.ble u w = true
    · simp only [hle, ↓reduceIte] at h
      cases hget : natMapGet (List Nat) (collectActiveDvsMap frames (natMapEmpty (List Nat))) u with
      | none => simp [hget] at h
      | some bs =>
        simp only [hget] at h
        have hmem := (natListMem_eq w bs).mp h
        exact ⟨hne, keyedInMap_get (fun a bs => ∀ b ∈ bs, ActiveDvOf (collectActiveDvsList frames) a b) _ u bs hkey hget w hmem⟩
    · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
      cases hget : natMapGet (List Nat) (collectActiveDvsMap frames (natMapEmpty (List Nat))) w with
      | none => simp [hget] at h
      | some bs =>
        simp only [hget] at h
        have hmem := (natListMem_eq u bs).mp h
        exact ⟨hne, hsym w u (keyedInMap_get (fun a bs => ∀ b ∈ bs, ActiveDvOf (collectActiveDvsList frames) a b) _ w bs hkey hget u hmem)⟩

theorem hypsToMap_allInMap (P : Hyp → Prop) :
    ∀ (hyps : List Hyp) (m : NatMap Hyp),
      (∀ h ∈ hyps, P h) →
      AllInMap P m →
      AllInMap P (hypsToMap hyps m)
  | [], m, _, hm => hm
  | h :: rest, m, hh, hm => by
    unfold hypsToMap
    apply hypsToMap_allInMap P rest _
    · intro h' hm'; exact hh h' (List.mem_cons_of_mem h hm')
    · exact allInMap_set P m (hypLabel h) h hm (hh h (List.mem_cons_self ..))

theorem filterMandHyps_subset (needed : NatMap Bool) :
    ∀ (hyps : List Hyp) (h : Hyp), h ∈ filterMandHyps hyps needed → h ∈ hyps
  | [], _, hm => by cases hm
  | Hyp.ess l e :: rest, h, hm => by
    unfold filterMandHyps at hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (filterMandHyps_subset needed rest h hrest)
  | Hyp.float l tc v :: rest, h, hm => by
    unfold filterMandHyps at hm
    dsimp only at hm
    by_cases hv : natMapHasBool needed v = true
    · simp only [hv, ↓reduceIte] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (filterMandHyps_subset needed rest h hrest)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hm
      exact List.mem_cons_of_mem _ (filterMandHyps_subset needed rest h hm)

theorem filterMandHyps_ess_mem (needed : NatMap Bool) (l : Nat) (e : List Nat) :
    ∀ (hyps : List Hyp), Hyp.ess l e ∈ hyps → Hyp.ess l e ∈ filterMandHyps hyps needed
  | [], hm => by cases hm
  | Hyp.ess l' e' :: rest, hm => by
    unfold filterMandHyps
    rcases List.mem_cons.mp hm with h1 | hrest
    · cases h1; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (filterMandHyps_ess_mem needed l e rest hrest)
  | Hyp.float l' tc v :: rest, hm => by
    unfold filterMandHyps
    dsimp only
    rcases List.mem_cons.mp hm with h1 | hrest
    · cases h1
    · by_cases hv : natMapHasBool needed v = true
      · simp only [hv, ↓reduceIte]
        exact List.mem_cons_of_mem _ (filterMandHyps_ess_mem needed l e rest hrest)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact filterMandHyps_ess_mem needed l e rest hrest

theorem uniqueFloatVars_filterMandHyps (needed : NatMap Bool) :
    ∀ (hyps : List Hyp), UniqueFloatVars hyps → UniqueFloatVars (filterMandHyps hyps needed)
  | [], _ => trivial
  | Hyp.ess _ _ :: rest, huniq =>
      uniqueFloatVars_filterMandHyps needed rest huniq
  | Hyp.float _ _ v :: rest, ⟨hnot, huniq⟩ => by
    unfold filterMandHyps
    dsimp only
    by_cases hv : natMapHasBool needed v = true
    · simp only [hv, ↓reduceIte]
      exact ⟨fun lbl tc hm => hnot lbl tc (filterMandHyps_subset needed rest _ hm),
             uniqueFloatVars_filterMandHyps needed rest huniq⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact uniqueFloatVars_filterMandHyps needed rest huniq

theorem uniqueFloatVars_append :
    ∀ (xs ys : List Hyp),
      UniqueFloatVars xs →
      UniqueFloatVars ys →
      (∀ v lbl1 tc1 lbl2 tc2, Hyp.float lbl1 tc1 v ∈ xs → Hyp.float lbl2 tc2 v ∉ ys) →
      UniqueFloatVars (xs ++ ys)
  | [], ys, _, hys, _ => hys
  | Hyp.ess _ _ :: rest, ys, hxs, hys, hdisj =>
      uniqueFloatVars_append rest ys hxs hys (fun v l1 t1 l2 t2 hm =>
        hdisj v l1 t1 l2 t2 (List.mem_cons_of_mem _ hm))
  | Hyp.float l tc v :: rest, ys, ⟨hnot, hrest⟩, hys, hdisj => by
    refine ⟨?_, uniqueFloatVars_append rest ys hrest hys (fun v' l1 t1 l2 t2 hm =>
      hdisj v' l1 t1 l2 t2 (List.mem_cons_of_mem _ hm))⟩
    intro lbl tc' hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hnot lbl tc' h1
    · exact hdisj v l tc lbl tc' (List.mem_cons_self ..) h2

theorem uniqueFloatVars_append_left :
    ∀ (xs ys : List Hyp), UniqueFloatVars (xs ++ ys) → UniqueFloatVars xs
  | [], _, _ => trivial
  | Hyp.ess _ _ :: rest, ys, h => uniqueFloatVars_append_left rest ys h
  | Hyp.float _ _ _ :: rest, ys, ⟨hnot, hrest⟩ =>
      ⟨fun lbl tc hm => hnot lbl tc (List.mem_append_left ys hm),
       uniqueFloatVars_append_left rest ys hrest⟩

theorem filterMandDvs_mem (needed : NatMap Bool) (u v : Nat) :
    ∀ (dvs : List DvPair),
      DvPair.mk u v ∈ filterMandDvs dvs needed ↔
      DvPair.mk u v ∈ dvs ∧ natMapHasBool needed u = true ∧ natMapHasBool needed v = true
  | [] => by simp [filterMandDvs]
  | DvPair.mk x y :: rest => by
    unfold filterMandDvs
    by_cases hxy : (natMapHasBool needed x && natMapHasBool needed y) = true
    · simp only [hxy, ↓reduceIte, List.mem_cons, filterMandDvs_mem needed u v rest]
      have ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hxy
      constructor
      · rintro (h1 | ⟨hm, hu, hv⟩)
        · injection h1 with hxu hyv; subst hxu; subst hyv; exact ⟨Or.inl rfl, hx, hy⟩
        · exact ⟨Or.inr hm, hu, hv⟩
      · rintro ⟨h1 | hm, hu, hv⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hm, hu, hv⟩
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.mem_cons, filterMandDvs_mem needed u v rest]
      constructor
      · rintro ⟨hm, hu, hv⟩; exact ⟨Or.inr hm, hu, hv⟩
      · rintro ⟨h1 | hm, hu, hv⟩
        · injection h1 with hxu hyv; subst hxu; subst hyv
          exact absurd (Bool.and_eq_true_iff.mpr ⟨hu, hv⟩) hxy
        · exact ⟨hm, hu, hv⟩

theorem filterMandDvs_subset (needed : NatMap Bool) (dvs : List DvPair) (p : DvPair)
    (hp : p ∈ filterMandDvs dvs needed) : p ∈ dvs := by
  cases p with
  | mk u v => exact ((filterMandDvs_mem needed u v dvs).mp hp).1

/-- Explicit `stepStmt` specification theorems (scopes, duplicate labels, theorem gate). -/
theorem stepStmt_beginScope (consts : NatMap Bool) (frames : List Frame)
    (assertions : NatMap Assertion) (allLabels : NatMap Bool) (checkedCnt : Nat) :
    stepStmt (DbState.mk consts frames assertions allLabels checkedCnt) Stmt.beginScope =
      DbRes.ok (DbState.mk consts (Frame.mk [] [] [] :: frames) assertions allLabels checkedCnt) :=
  rfl

theorem stepStmt_endScope_root_err (consts : NatMap Bool) (fr : Frame)
    (assertions : NatMap Assertion) (allLabels : NatMap Bool) (checkedCnt : Nat) :
    stepStmt (DbState.mk consts [fr] assertions allLabels checkedCnt) Stmt.endScope =
      DbRes.err 11 checkedCnt :=
  rfl

theorem stepStmt_endScope_pop (consts : NatMap Bool) (fr1 fr2 : Frame) (rest : List Frame)
    (assertions : NatMap Assertion) (allLabels : NatMap Bool) (checkedCnt : Nat) :
    stepStmt (DbState.mk consts (fr1 :: fr2 :: rest) assertions allLabels checkedCnt) Stmt.endScope =
      DbRes.ok (DbState.mk consts (fr2 :: rest) assertions allLabels checkedCnt) :=
  rfl

theorem stepStmt_duplicate_label_rejected_axiom
    (consts : NatMap Bool) (frames : List Frame)
    (assertions : NatMap Assertion) (allLabels : NatMap Bool) (checkedCnt : Nat)
    (lbl : Nat) (expr : List Nat)
    (hdup : natMapHasBool allLabels lbl = true) :
    stepStmt (DbState.mk consts frames assertions allLabels checkedCnt) (Stmt.axiomDecl lbl expr) =
      DbRes.err 11 checkedCnt := by
  simp [stepStmt, hdup]

theorem stepStmt_duplicate_label_rejected_provable
    (consts : NatMap Bool) (frames : List Frame)
    (assertions : NatMap Assertion) (allLabels : NatMap Bool) (checkedCnt : Nat)
    (lbl : Nat) (expr : List Nat) (proof : ProofData)
    (hdup : natMapHasBool allLabels lbl = true) :
    stepStmt (DbState.mk consts frames assertions allLabels checkedCnt) (Stmt.provableDecl lbl expr proof) =
      DbRes.err 11 checkedCnt := by
  simp [stepStmt, hdup]

theorem stepStmt_provable_requires_checkTheorem_ok
    (consts : NatMap Bool) (frames : List Frame)
    (assertions : NatMap Assertion) (allLabels : NatMap Bool) (checkedCnt : Nat)
    (lbl : Nat) (expr : List Nat) (proof : ProofData) (st2 : DbState)
    (hok : stepStmt (DbState.mk consts frames assertions allLabels checkedCnt)
      (Stmt.provableDecl lbl expr proof) = DbRes.ok st2) :
    let av := collectActiveVars frames (natMapEmpty Bool)
    let ahyps := collectActiveHypsInOrder frames
    let needed := markEssVars ahyps av (markExprVars expr av (natMapEmpty Bool))
    let mhyps := filterMandHyps ahyps needed
    let mdvs := filterMandDvs (collectActiveDvsList frames) needed
    let activeHypsMap := hypsToMap ahyps (natMapEmpty Hyp)
    let activeDvsMap := collectActiveDvsMap frames (natMapEmpty (List Nat))
    checkTheorem expr mhyps activeHypsMap assertions av activeDvsMap proof = VerifyResult.ok ∧
    st2 = DbState.mk consts frames
      (natMapSet Assertion assertions lbl (Assertion.mk false lbl expr mhyps mdvs))
      (natMapSet Bool allLabels lbl true)
      (checkedCnt + 1) := by
  unfold stepStmt at hok
  dsimp only at hok
  split at hok
  · cases hchk : checkTheorem expr
        (filterMandHyps (collectActiveHypsInOrder frames)
          (markEssVars (collectActiveHypsInOrder frames) (collectActiveVars frames (natMapEmpty Bool))
            (markExprVars expr (collectActiveVars frames (natMapEmpty Bool)) (natMapEmpty Bool))))
        (hypsToMap (collectActiveHypsInOrder frames) (natMapEmpty Hyp))
        assertions
        (collectActiveVars frames (natMapEmpty Bool))
        (collectActiveDvsMap frames (natMapEmpty (List Nat)))
        proof with
    | err code => simp [hchk] at hok
    | ok =>
      simp [hchk] at hok
      exact ⟨hchk, hok.symm⟩
  · cases hok

def AssertionProvable (Axioms : SpecAssertion → Prop) (sa : SpecAssertion) : Prop :=
  Axioms sa ∨
  ∃ thmHyp thmVar thmDv,
    SpecProvable Axioms thmHyp thmVar thmDv sa.stmt ∧
    (∀ h ∈ sa.mandHyps, thmHyp h.expr) ∧
    (∀ p ∈ sa.mandDvs, thmDv p.1 p.2)

theorem specDerivable_to_provable
    (Axioms Rules : SpecAssertion → Prop)
    (ActiveHyp : List Nat → Prop) (isVar : Nat → Prop) (isDv : Nat → Nat → Prop)
    (hsound : ∀ sa, Rules sa → AssertionProvable Axioms sa)
    {stmt : List Nat}
    (hd : SpecDerivable Rules ActiveHyp isVar isDv stmt) :
    SpecProvable Axioms ActiveHyp isVar isDv stmt := by
  induction hd with
  | hyp e he => exact SpecProvable.hyp e he
  | apply a args σ hrule _ hmatch hdv ih =>
    rcases hsound a hrule with hax | ⟨th, tv, td, hthm, hmh, hmd⟩
    · exact SpecProvable.ax a args σ hax ih hmatch hdv
    · exact SpecProvable.thm a th tv td args σ hthm hmh hmd ih hmatch hdv

def DbInv (Axioms : SpecAssertion → Prop) : DbState → Prop
  | DbState.mk _ frames assertions _ _ =>
      frames ≠ [] ∧
      UniqueFloatVars (collectActiveHypsInOrder frames) ∧
      AllInMap (fun a => UniqueFloatVars (assertionMandHyps a) ∧ AssertionProvable Axioms (toSpecAssertion a)) assertions

theorem dbInv_init (Axioms : SpecAssertion → Prop) : DbInv Axioms initDbState := by
  refine ⟨by decide, ?_, allInMap_empty _⟩
  simp [collectActiveHypsInOrder, listAppend, listRev, listRevAux, UniqueFloatVars]

def countProvables : List Stmt → Nat
  | [] => 0
  | Stmt.provableDecl _ _ _ :: rest => countProvables rest + 1
  | _ :: rest => countProvables rest

def collectAxiomsAux : List Stmt → DbState → List SpecAssertion
  | [], _ => []
  | s :: rest, st =>
    match stepStmt st s with
    | DbRes.err _ _ => []
    | DbRes.ok st2 =>
      match s with
      | Stmt.axiomDecl lbl expr =>
        match st with
        | DbState.mk _ frames _ _ _ =>
          let av := collectActiveVars frames (natMapEmpty Bool)
          let ahyps := collectActiveHypsInOrder frames
          let needed := markEssVars ahyps av (markExprVars expr av (natMapEmpty Bool))
          let mhyps := filterMandHyps ahyps needed
          let mdvs := filterMandDvs (collectActiveDvsList frames) needed
          toSpecAssertion (Assertion.mk true lbl expr mhyps mdvs) :: collectAxiomsAux rest st2
      | _ => collectAxiomsAux rest st2

def databaseAxioms (stmts : List Stmt) : List SpecAssertion :=
  collectAxiomsAux stmts initDbState

structure CheckedTheorem where
  lbl : Nat
  expr : List Nat
  activeHyps : List Hyp
  activeFrames : List Frame

def collectProvablesAux : List Stmt → DbState → List CheckedTheorem
  | [], _ => []
  | s :: rest, st =>
    match stepStmt st s with
    | DbRes.err _ _ => []
    | DbRes.ok st2 =>
      match s with
      | Stmt.provableDecl lbl expr _ =>
        match st with
        | DbState.mk _ frames _ _ _ =>
          { lbl := lbl, expr := expr, activeHyps := collectActiveHypsInOrder frames, activeFrames := frames } ::
            collectProvablesAux rest st2
      | _ => collectProvablesAux rest st2

def databaseProvables (stmts : List Stmt) : List CheckedTheorem :=
  collectProvablesAux stmts initDbState

theorem stepStmt_preserves_inv
    (Axioms : SpecAssertion → Prop)
    (st st2 : DbState) (s : Stmt)
    (hinv : DbInv Axioms st)
    (hax_in : ∀ lbl expr, s = Stmt.axiomDecl lbl expr →
      match st with
      | DbState.mk _ frames _ _ _ =>
        let av := collectActiveVars frames (natMapEmpty Bool)
        let ahyps := collectActiveHypsInOrder frames
        let needed := markEssVars ahyps av (markExprVars expr av (natMapEmpty Bool))
        let mhyps := filterMandHyps ahyps needed
        let mdvs := filterMandDvs (collectActiveDvsList frames) needed
        Axioms (toSpecAssertion (Assertion.mk true lbl expr mhyps mdvs)))
    (hok : stepStmt st s = DbRes.ok st2) :
    DbInv Axioms st2 ∧
    (match st, st2 with
     | DbState.mk _ _ _ _ c1, DbState.mk _ _ _ _ c2 =>
       c2 = c1 + (match s with | Stmt.provableDecl _ _ _ => 1 | _ => 0)) ∧
    (∀ lbl expr proof, s = Stmt.provableDecl lbl expr proof →
      match st with
      | DbState.mk _ frames _ _ _ =>
        SpecProvable Axioms
          (ActiveHypOf (collectActiveHypsInOrder frames))
          (ActiveVarOf frames)
          (ActiveDvOf (collectActiveDvsList frames))
          expr) := by
  cases st with
  | mk consts frames assertions allLabels checkedCnt =>
    rcases hinv with ⟨hframes_ne, huniq_hyps, hass_inv⟩
    cases s with
    | beginScope =>
      simp [stepStmt] at hok
      subst hok
      refine ⟨⟨by simp, ?_, hass_inv⟩, rfl, fun _ _ _ h => by cases h⟩
      simp [collectActiveHypsInOrder, listAppend_eq_append, listRev_eq, huniq_hyps]
    | endScope =>
      cases frames with
      | nil => cases hframes_ne rfl
      | cons fr rest =>
        cases rest with
        | nil => simp [stepStmt] at hok
        | cons fr2 rest2 =>
          simp [stepStmt] at hok
          subst hok
          refine ⟨⟨by simp, ?_, hass_inv⟩, rfl, fun _ _ _ h => by cases h⟩
          cases fr with
          | mk _ _ fhyps =>
            unfold collectActiveHypsInOrder at huniq_hyps
            dsimp only at huniq_hyps
            rw [listAppend_eq_append] at huniq_hyps
            exact uniqueFloatVars_append_left _ _ huniq_hyps
    | constDecl syms =>
      cases frames with
      | nil => cases hframes_ne rfl
      | cons fr rest =>
        cases rest with
        | cons _ _ => simp [stepStmt] at hok
        | nil =>
          unfold stepStmt at hok; dsimp only at hok
          cases hadd : addConsts syms consts (collectActiveVars [fr] (natMapEmpty Bool)) with
          | none => simp [hadd] at hok
          | some c2 =>
            simp [hadd] at hok; subst hok
            exact ⟨⟨hframes_ne, huniq_hyps, hass_inv⟩, rfl, fun _ _ _ h => by cases h⟩
    | varDecl syms =>
      cases frames with
      | nil => cases hframes_ne rfl
      | cons fr rest =>
        cases fr with
        | mk fvs fdvs fhyps =>
          unfold stepStmt at hok; dsimp only at hok
          cases hadd : addVars syms consts (collectActiveVars (Frame.mk fvs fdvs fhyps :: rest) (natMapEmpty Bool)) fvs with
          | none => simp [hadd] at hok
          | some fvs2 =>
            simp [hadd] at hok; subst hok
            refine ⟨⟨by simp, ?_, hass_inv⟩, rfl, fun _ _ _ h => by cases h⟩
            simpa [collectActiveHypsInOrder] using huniq_hyps
    | dvDecl vs =>
      cases frames with
      | nil => cases hframes_ne rfl
      | cons fr rest =>
        cases fr with
        | mk fvs fdvs fhyps =>
          unfold stepStmt at hok; dsimp only at hok
          split at hok
          · injection hok with hst2; subst hst2
            refine ⟨⟨by simp, ?_, hass_inv⟩, rfl, fun _ _ _ h => by cases h⟩
            simpa [collectActiveHypsInOrder] using huniq_hyps
          · cases hok
    | floatDecl lbl tc v =>
      cases frames with
      | nil => cases hframes_ne rfl
      | cons fr rest =>
        cases fr with
        | mk fvs fdvs fhyps =>
          unfold stepStmt at hok; dsimp only at hok
          split at hok
          · rename_i hcond
            injection hok with hst2; subst hst2
            have hnofloat : hasActiveFloatForVar (collectActiveHypsInOrder (Frame.mk fvs fdvs fhyps :: rest)) v = false := by
              have h1 := Bool.and_eq_true_iff.mp hcond
              have h2 := Bool.and_eq_true_iff.mp h1.2
              have h3 := Bool.and_eq_true_iff.mp h2.2
              have h4 := Bool.and_eq_true_iff.mp h3.2
              cases hfv : hasActiveFloatForVar (collectActiveHypsInOrder (Frame.mk fvs fdvs fhyps :: rest)) v with
              | false => rfl
              | true => simp [hfv] at h4
            have hnot_in := (hasActiveFloatForVar_false_iff v _).mp hnofloat
            refine ⟨⟨by simp, ?_, hass_inv⟩, rfl, fun _ _ _ h => by cases h⟩
            have hrev : collectActiveHypsInOrder (Frame.mk fvs fdvs (Hyp.float lbl tc v :: fhyps) :: rest) =
                collectActiveHypsInOrder (Frame.mk fvs fdvs fhyps :: rest) ++ [Hyp.float lbl tc v] := by
              simp [collectActiveHypsInOrder, listAppend_eq_append, listRev_eq, List.append_assoc]
            rw [hrev]
            apply uniqueFloatVars_append _ [Hyp.float lbl tc v] huniq_hyps
            · exact ⟨(fun _ _ hm => nomatch hm), trivial⟩
            · intro v' l1 t1 l2 t2 hm1 hm2
              rcases List.mem_cons.mp hm2 with h2 | hnil
              · injection h2 with _ _ hv'; subst hv'
                exact hnot_in l1 t1 hm1
              · cases hnil
          · cases hok
    | essDecl lbl expr =>
      cases frames with
      | nil => cases hframes_ne rfl
      | cons fr rest =>
        cases fr with
        | mk fvs fdvs fhyps =>
          unfold stepStmt at hok; dsimp only at hok
          split at hok
          · injection hok with hst2; subst hst2
            refine ⟨⟨by simp, ?_, hass_inv⟩, rfl, fun _ _ _ h => by cases h⟩
            have hrev : collectActiveHypsInOrder (Frame.mk fvs fdvs (Hyp.ess lbl expr :: fhyps) :: rest) =
                collectActiveHypsInOrder (Frame.mk fvs fdvs fhyps :: rest) ++ [Hyp.ess lbl expr] := by
              simp [collectActiveHypsInOrder, listAppend_eq_append, listRev_eq, List.append_assoc]
            rw [hrev]
            apply uniqueFloatVars_append _ [Hyp.ess lbl expr] huniq_hyps trivial
            intro v' l1 t1 l2 t2 _ hm2
            rcases List.mem_cons.mp hm2 with h2 | hnil
            · cases h2
            · cases hnil
          · cases hok
    | axiomDecl lbl expr =>
      unfold stepStmt at hok; dsimp only at hok
      split at hok
      · injection hok with hst2; subst hst2
        have hax := hax_in lbl expr rfl
        dsimp only at hax
        refine ⟨⟨hframes_ne, huniq_hyps, ?_⟩, rfl, fun _ _ _ h => by cases h⟩
        apply allInMap_set _ assertions lbl _ hass_inv
        exact ⟨uniqueFloatVars_filterMandHyps _ _ huniq_hyps, Or.inl hax⟩
      · cases hok
    | provableDecl lbl expr proof =>
      have ⟨hchk, hst2⟩ := stepStmt_provable_requires_checkTheorem_ok
        consts frames assertions allLabels checkedCnt lbl expr proof st2 hok
      subst hst2
      let av := collectActiveVars frames (natMapEmpty Bool)
      let ahyps := collectActiveHypsInOrder frames
      let needed := markEssVars ahyps av (markExprVars expr av (natMapEmpty Bool))
      let mhyps := filterMandHyps ahyps needed
      let mdvs := filterMandDvs (collectActiveDvsList frames) needed
      have hder : SpecDerivable (AssertionProvable Axioms)
          (ActiveHypOf ahyps) (ActiveVarOf frames) (ActiveDvOf (collectActiveDvsList frames)) expr := by
        apply checkTheorem_sound (AssertionProvable Axioms) (ActiveHypOf ahyps)
          (ActiveDvOf (collectActiveDvsList frames))
          expr mhyps (hypsToMap ahyps (natMapEmpty Hyp)) assertions av
          (collectActiveDvsMap frames (natMapEmpty (List Nat))) proof
        · intro h hh
          exact ⟨h, filterMandHyps_subset needed ahyps h hh, rfl⟩
        · apply hypsToMap_allInMap (fun h => ActiveHypOf ahyps (hypExpr h)) ahyps (natMapEmpty Hyp)
          · intro h hh; exact ⟨h, hh, rfl⟩
          · exact allInMap_empty _
        · exact hass_inv
        · exact hasDv_collectActiveDvsMap_sound frames
        · exact hchk
      have hprov : SpecProvable Axioms
          (ActiveHypOf ahyps) (ActiveVarOf frames) (ActiveDvOf (collectActiveDvsList frames)) expr :=
        specDerivable_to_provable Axioms (AssertionProvable Axioms)
          (ActiveHypOf ahyps) (ActiveVarOf frames) (ActiveDvOf (collectActiveDvsList frames))
          (fun _ h => h) hder
      refine ⟨⟨hframes_ne, huniq_hyps, ?_⟩, rfl, ?_⟩
      · apply allInMap_set _ assertions lbl _ hass_inv
        refine ⟨uniqueFloatVars_filterMandHyps needed ahyps huniq_hyps, Or.inr ?_⟩
        refine ⟨ActiveHypOf ahyps, ActiveVarOf frames, ActiveDvOf (collectActiveDvsList frames), hprov, ?_, ?_⟩
        · intro sh hsh
          rcases List.mem_map.mp hsh with ⟨h, hh, rfl⟩
          rw [toSpecHyp_expr]
          exact ⟨h, filterMandHyps_subset needed ahyps h hh, rfl⟩
        · intro p hp
          rcases List.mem_map.mp hp with ⟨dv, hdv, rfl⟩
          cases dv with
          | mk u v =>
            exact Or.inl (filterMandDvs_subset needed (collectActiveDvsList frames) (DvPair.mk u v) hdv)
      · intro lbl' expr' proof' heq
        injection heq with _ hexpr' _
        subst hexpr'
        exact hprov

theorem checkDatabaseAux_sound
    (Axioms : SpecAssertion → Prop) :
    ∀ (stmts : List Stmt) (st stFinal : DbState),
      DbInv Axioms st →
      (∀ a ∈ collectAxiomsAux stmts st, Axioms a) →
      checkDatabaseAux stmts st = DbRes.ok stFinal →
      (∀ thm ∈ collectProvablesAux stmts st,
        SpecProvable Axioms
          (ActiveHypOf thm.activeHyps)
          (ActiveVarOf thm.activeFrames)
          (ActiveDvOf (collectActiveDvsList thm.activeFrames))
          thm.expr) ∧
      (match stFinal with | DbState.mk _ frames _ _ _ => frames.length = 1) ∧
      (match st, stFinal with
       | DbState.mk _ _ _ _ c1, DbState.mk _ _ _ _ c2 => c2 = c1 + countProvables stmts)
  | [], st, stFinal, _, _, hok => by
    cases st with
    | mk consts frames assertions allLabels checkedCnt =>
      unfold checkDatabaseAux at hok
      dsimp only at hok
      cases frames with
      | nil => cases hok
      | cons fr rest =>
        cases rest with
        | cons _ _ => cases hok
        | nil =>
          injection hok with hst; subst hst
          exact ⟨(fun _ hm => nomatch hm), rfl, by simp [countProvables]⟩
  | s :: rest, st, stFinal, hinv, hax, hok => by
    unfold checkDatabaseAux at hok
    cases hstep : stepStmt st s with
    | err c k => simp [hstep] at hok
    | ok st1 =>
      simp only [hstep] at hok
      have hax_here : ∀ lbl expr, s = Stmt.axiomDecl lbl expr →
          match st with
          | DbState.mk _ frames _ _ _ =>
            let av := collectActiveVars frames (natMapEmpty Bool)
            let ahyps := collectActiveHypsInOrder frames
            let needed := markEssVars ahyps av (markExprVars expr av (natMapEmpty Bool))
            let mhyps := filterMandHyps ahyps needed
            let mdvs := filterMandDvs (collectActiveDvsList frames) needed
            Axioms (toSpecAssertion (Assertion.mk true lbl expr mhyps mdvs)) := by
        intro lbl expr hs
        subst hs
        cases st with
        | mk consts frames assertions allLabels checkedCnt =>
          apply hax
          simp [collectAxiomsAux, hstep]
      have hax_rest : ∀ a ∈ collectAxiomsAux rest st1, Axioms a := by
        intro a ha
        apply hax a
        unfold collectAxiomsAux
        rw [hstep]
        cases s <;> simp [ha]
      have ⟨hinv1, hcnt1, hprov1⟩ := stepStmt_preserves_inv Axioms st st1 s hinv hax_here hstep
      have ⟨hprovs_rest, hbal, hcnt_rest⟩ :=
        checkDatabaseAux_sound Axioms rest st1 stFinal hinv1 hax_rest hok
      refine ⟨?_, hbal, ?_⟩
      · intro thm hthm
        unfold collectProvablesAux at hthm
        rw [hstep] at hthm
        cases s with
        | provableDecl lbl expr proof =>
          cases st with
          | mk consts frames assertions allLabels checkedCnt =>
            rcases List.mem_cons.mp hthm with rfl | hrest
            · exact hprov1 lbl expr proof rfl
            · exact hprovs_rest thm hrest
        | beginScope | endScope | constDecl _ | varDecl _ | dvDecl _ | floatDecl _ _ _ | essDecl _ _ | axiomDecl _ _ =>
          exact hprovs_rest thm hthm
      · cases st; cases st1; cases stFinal
        dsimp only at hcnt1 hcnt_rest ⊢
        cases s <;> simp [countProvables] at hcnt1 ⊢ <;> omega

/-- END-TO-END DATABASE SOUNDNESS THEOREM (Zero Caller Assumptions):
    If `checkDatabase stmts = DbRes.ok stFinal`, then:
    1. Every `$p` theorem in `stmts` is declaratively `SpecProvable` from the `$a`
       axioms listed in `stmts` (under Metamath book §§4.2–4.3 semantics).
    2. Scopes are balanced (`frames.length = 1` at EOF).
    3. `stFinal`'s `checkedCnt` equals the exact number of `$p` statements in `stmts`. -/
theorem checkDatabase_sound
    (stmts : List Stmt) (stFinal : DbState)
    (hok : checkDatabase stmts = DbRes.ok stFinal) :
    (∀ thm ∈ databaseProvables stmts,
      SpecProvable (fun a => a ∈ databaseAxioms stmts)
        (ActiveHypOf thm.activeHyps)
        (ActiveVarOf thm.activeFrames)
        (ActiveDvOf (collectActiveDvsList thm.activeFrames))
        thm.expr) ∧
    (match stFinal with | DbState.mk _ frames _ _ _ => frames.length = 1) ∧
    (match stFinal with | DbState.mk _ _ _ _ checkedCnt => checkedCnt = countProvables stmts) := by
  have ⟨hprovs, hbal, hcnt⟩ :=
    checkDatabaseAux_sound (fun a => a ∈ databaseAxioms stmts) stmts initDbState stFinal
      (dbInv_init _) (fun _ ha => ha) hok
  refine ⟨hprovs, hbal, ?_⟩
  cases stFinal
  simpa [initDbState] using hcnt

/-!
# Section 6: Universal Strict `?` Rejection (Normal and Compressed Proofs)
-/

theorem stepLabel_rejects_qmark
    (stack : List (List Nat)) (activeHyps : NatMap Hyp) (assertions : NatMap Assertion)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat)) :
    stepLabel 0 stack activeHyps assertions activeVars activeDvs = StackRes.err 1 := by
  rfl

theorem checkNormalSteps_rejects_qmark
    (activeHyps : NatMap Hyp) (assertions : NatMap Assertion)
    (activeVars : NatMap Bool) (activeDvs : NatMap (List Nat)) :
    ∀ (steps : List Nat) (stack stack2 : List (List Nat)),
      0 ∈ steps →
      checkNormalSteps steps stack activeHyps assertions activeVars activeDvs ≠ StackRes.ok stack2
  | [], _, _, hmem, _ => by cases hmem
  | lbl :: rest, stack, stack2, hmem, hok => by
    unfold checkNormalSteps at hok
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [stepLabel_rejects_qmark] at hok; cases hok
    · cases hs : stepLabel lbl stack activeHyps assertions activeVars activeDvs with
      | err c => simp [hs] at hok
      | ok s1 =>
        simp [hs] at hok
        exact checkNormalSteps_rejects_qmark activeHyps assertions activeVars activeDvs rest s1 stack2 hrest hok

theorem question_mark_normal_never_ok
    (stmt : List Nat) (mandHyps : List Hyp) (activeHyps : NatMap Hyp)
    (assertions : NatMap Assertion) (activeVars : NatMap Bool)
    (activeDvs : NatMap (List Nat)) (steps : List Nat)
    (hmem : 0 ∈ steps) :
    checkTheorem stmt mandHyps activeHyps assertions activeVars activeDvs (ProofData.normal steps) ≠ VerifyResult.ok := by
  intro hok
  unfold checkTheorem at hok
  dsimp only at hok
  cases hrun : checkNormalSteps steps [] activeHyps assertions activeVars activeDvs with
  | err c => simp [hrun] at hok
  | ok stack =>
    exact checkNormalSteps_rejects_qmark activeHyps assertions activeVars activeDvs steps [] stack hmem hrun

theorem stepCompressedByte_rejects_qmark (st : CompState) (ctx : CompCtx) :
    stepCompressedByte 63 st ctx = CompStepRes.err 1 := by
  cases st; cases ctx
  simp [stepCompressedByte, isSpaceByte]

theorem checkCompressedBytes_rejects_qmark (ctx : CompCtx) :
    ∀ (bytes : List Nat) (st : CompState) (stack2 : List (List Nat)),
      63 ∈ bytes →
      checkCompressedBytes bytes st ctx ≠ StackRes.ok stack2
  | [], _, _, hmem, _ => by cases hmem
  | b :: rest, st, stack2, hmem, hok => by
    unfold checkCompressedBytes at hok
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [stepCompressedByte_rejects_qmark] at hok; cases hok
    · cases hs : stepCompressedByte b st ctx with
      | err c => simp [hs] at hok
      | ok st2 =>
        simp [hs] at hok
        exact checkCompressedBytes_rejects_qmark ctx rest st2 stack2 hrest hok

theorem question_mark_compressed_never_ok
    (stmt : List Nat) (mandHyps : List Hyp) (activeHyps : NatMap Hyp)
    (assertions : NatMap Assertion) (activeVars : NatMap Bool)
    (activeDvs : NatMap (List Nat)) (labels codeBytes : List Nat)
    (hmem : 63 ∈ codeBytes) :
    checkTheorem stmt mandHyps activeHyps assertions activeVars activeDvs (ProofData.compressed labels codeBytes) ≠ VerifyResult.ok := by
  intro hok
  unfold checkTheorem at hok
  dsimp only at hok
  cases hrun : checkCompressedBytes codeBytes
      (CompState.mk 0 [] (natMapEmpty (List Nat)) 0)
      (CompCtx.mk (listLen Hyp mandHyps) (listLen Nat labels)
        (indexHypsAux mandHyps 0 (natMapEmpty (List Nat)))
        (indexNatsAux labels 0 (natMapEmpty Nat))
        activeHyps assertions activeVars activeDvs) with
  | err c => simp [hrun] at hok
  | ok stack =>
    exact checkCompressedBytes_rejects_qmark _ codeBytes _ stack hmem hrun

#print axioms checkTheorem_sound
#print axioms checkDatabase_sound
#print axioms stepStmt_preserves_inv
#print axioms question_mark_normal_never_ok
#print axioms question_mark_compressed_never_ok


/-!
# Section 7: Well formed input rules added 30 Dec 2026 (Metamath book 4.1.1, 4.1.3)
-/

/-- Book 4.1.3: every variable in a `$e`, `$a` or `$p` statement must occur in an active `$f`. -/
theorem varsHaveActiveFloat_sound (activeVars : NatMap Bool) (ahyps : List Hyp) :
    ∀ (e : List Nat), varsHaveActiveFloat e activeVars ahyps = true →
      ∀ s ∈ e, natMapHasBool activeVars s = true → hasActiveFloatForVar ahyps s = true := by
  intro e
  induction e with
  | nil => intro _ s hs; cases hs
  | cons x rest ih =>
    intro h s hs hvar
    unfold varsHaveActiveFloat at h
    split at h
    · cases h
    · rename_i hcond
      cases hs with
      | head =>
        cases hf : hasActiveFloatForVar ahyps x with
        | true => rfl
        | false =>
          exfalso
          apply hcond
          simp [hvar, hf]
      | tail _ hmem => exact ih h s hmem hvar

theorem stepStmt_essDecl_requires_active_float
    (consts : NatMap Bool) (frames : List Frame) (assertions : NatMap Assertion)
    (allLabels : NatMap Bool) (checkedCnt : Nat) (lbl : Nat) (expr : List Nat) (st2 : DbState)
    (hok : stepStmt (DbState.mk consts frames assertions allLabels checkedCnt) (Stmt.essDecl lbl expr) = DbRes.ok st2) :
    varsHaveActiveFloat expr (collectActiveVars frames (natMapEmpty Bool)) (collectActiveHypsInOrder frames) = true := by
  cases frames with
  | nil => simp [stepStmt] at hok
  | cons fr rest =>
    cases fr with
    | mk fvs fdvs fhyps =>
      simp only [stepStmt] at hok
      split at hok
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hcond.2.2.2
      · cases hok

theorem stepStmt_axiomDecl_requires_active_float
    (consts : NatMap Bool) (frames : List Frame) (assertions : NatMap Assertion)
    (allLabels : NatMap Bool) (checkedCnt : Nat) (lbl : Nat) (expr : List Nat) (st2 : DbState)
    (hok : stepStmt (DbState.mk consts frames assertions allLabels checkedCnt) (Stmt.axiomDecl lbl expr) = DbRes.ok st2) :
    varsHaveActiveFloat expr (collectActiveVars frames (natMapEmpty Bool)) (collectActiveHypsInOrder frames) = true := by
  simp only [stepStmt] at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    exact hcond.2.2.2
  · cases hok

theorem stepStmt_provableDecl_requires_active_float
    (consts : NatMap Bool) (frames : List Frame) (assertions : NatMap Assertion)
    (allLabels : NatMap Bool) (checkedCnt : Nat) (lbl : Nat) (expr : List Nat) (proof : ProofData) (st2 : DbState)
    (hok : stepStmt (DbState.mk consts frames assertions allLabels checkedCnt) (Stmt.provableDecl lbl expr proof) = DbRes.ok st2) :
    varsHaveActiveFloat expr (collectActiveVars frames (natMapEmpty Bool)) (collectActiveHypsInOrder frames) = true := by
  simp only [stepStmt] at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    exact hcond.2.2.2
  · cases hok

/-- Book 4.1.1 / 4.2.1: a label is a non-empty sequence of letters, digits, `-`, `_`, `.`. -/
theorem isValidLabelBytes_nonempty (bs : List Nat) (h : isValidLabelBytes bs = true) : bs ≠ [] := by
  intro hb; subst hb; simp [isValidLabelBytes] at h

theorem isValidLabelBytes_all (b : Nat) (rest : List Nat) (h : isValidLabelBytes (b :: rest) = true) :
    isLabelByte b = true ∧ allLabelBytes rest = true := by
  simp only [isValidLabelBytes, Bool.and_eq_true] at h
  exact h

/-- `$` (ASCII 36) is never a label character. -/
theorem label_byte_dollar_rejected : isLabelByte 36 = false := by decide
/-- `"` (34), `/` (47), `>` (62) are not label characters. -/
theorem label_byte_quote_rejected : isLabelByte 34 = false := by decide
theorem label_byte_slash_rejected : isLabelByte 47 = false := by decide
theorem label_byte_gt_rejected : isLabelByte 62 = false := by decide
/-- Letters, digits, `-`, `.`, `_` are label characters. -/
theorem label_bytes_allowed :
    isLabelByte 45 = true ∧ isLabelByte 46 = true ∧ isLabelByte 95 = true ∧
    isLabelByte 48 = true ∧ isLabelByte 57 = true ∧ isLabelByte 65 = true ∧ isLabelByte 90 = true ∧
    isLabelByte 97 = true ∧ isLabelByte 122 = true := by decide
/-- Book 4.2.1: `$` may not be used in a math symbol; other printable ASCII may. -/
theorem math_symbol_dollar_rejected : isMathSymbolByte 36 = false := by decide
theorem math_symbol_slash_allowed : isMathSymbolByte 47 = true := by decide

#print axioms varsHaveActiveFloat_sound
#print axioms stepStmt_essDecl_requires_active_float
#print axioms stepStmt_axiomDecl_requires_active_float
#print axioms stepStmt_provableDecl_requires_active_float
#print axioms isValidLabelBytes_nonempty
#print axioms isValidLabelBytes_all
#print axioms label_byte_dollar_rejected
#print axioms label_byte_quote_rejected
#print axioms label_byte_slash_rejected
#print axioms label_byte_gt_rejected
#print axioms label_bytes_allowed
#print axioms math_symbol_dollar_rejected
#print axioms math_symbol_slash_allowed

end UniversalKernel.MmSoundness
