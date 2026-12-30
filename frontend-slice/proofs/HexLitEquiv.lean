import LexLeanSlice.SurfaceLower

open LexLeanSlice.SurfaceLower

namespace HexLitEquiv

def countNatInSpec : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | h :: t, target, acc => countNatInSpec t target (if h == target then acc + 1 else acc)

def getByteTreeSpec : ByteTree → Nat → Nat → Nat
  | ByteTree.BTLeaf c, _, _ => c
  | ByteTree.BTNode l r, v, bit =>
    let half := bit / 2
    if bit ≤ v then getByteTreeSpec r (v - bit) half
    else getByteTreeSpec l v half

def treeHeight : ByteTree → Nat → Prop
  | ByteTree.BTLeaf _, 0 => True
  | ByteTree.BTNode l r, d + 1 => treeHeight l d ∧ treeHeight r d
  | _, _ => False

def bitOf : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ d

theorem bitOf_succ (d : Nat) : bitOf (d + 1) = 2 ^ d := rfl

theorem bitOf_div2 (d : Nat) : (2 ^ d) / 2 = bitOf d := by
  cases d with
  | zero => rfl
  | succ d' =>
    simp only [bitOf]
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]

theorem rt_quot2 (n : Nat) : LexLeanRuntime.quotient n 2 0 = n / 2 := rfl

theorem rt_sub (a b : Nat) : LexLeanRuntime.subtract a b = a - b := rfl

theorem mkZeroByteTree_height (d : Nat) : treeHeight (mkZeroByteTree d) d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

theorem get_mkZeroByteTree (d v : Nat) :
    getByteTreeSpec (mkZeroByteTree d) v (bitOf d) = 0 := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    simp only [mkZeroByteTree, getByteTreeSpec, bitOf_succ, bitOf_div2]
    split
    · exact ih (v - 2 ^ d)
    · exact ih v

theorem get_incByteTree (d : Nat) (t : ByteTree) (ht : treeHeight t d)
    (v w : Nat) (hv : v < 2 ^ d) (hw : w < 2 ^ d) :
    getByteTreeSpec (incByteTree t v (bitOf d)) w (bitOf d) =
      getByteTreeSpec t w (bitOf d) + (if v = w then 1 else 0) := by
  induction d generalizing t v w with
  | zero =>
    cases t with
    | BTLeaf c =>
      have hv0 : v = 0 := by omega
      have hw0 : w = 0 := by omega
      subst hv0; subst hw0
      simp [incByteTree, getByteTreeSpec, bitOf]
    | BTNode _ _ => cases ht
  | succ d ih =>
    cases t with
    | BTLeaf _ => cases ht
    | BTNode l r =>
      obtain ⟨hl, hr⟩ := ht
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      simp only [bitOf_succ, incByteTree, rt_quot2, rt_sub, bitOf_div2]
      by_cases hvb : 2 ^ d ≤ v
      · have hv_ble : Nat.ble (2 ^ d) v = true := Nat.ble_eq.mpr hvb
        simp only [hv_ble, ↓reduceIte, getByteTreeSpec, bitOf_div2]
        by_cases hwb : 2 ^ d ≤ w
        · simp only [hwb, ↓reduceIte]
          have h1 := ih r hr (v - 2 ^ d) (w - 2 ^ d) (by omega) (by omega)
          have heq : (v - 2 ^ d = w - 2 ^ d) ↔ (v = w) := by omega
          simpa [heq] using h1
        · simp only [hwb, ↓reduceIte]
          have hne : v ≠ w := by omega
          simp [hne]
      · have hv_ble : Nat.ble (2 ^ d) v = false := by
          cases h : Nat.ble (2 ^ d) v
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hvb
        simp only [hv_ble, Bool.false_eq_true, ↓reduceIte, getByteTreeSpec, bitOf_div2]
        by_cases hwb : 2 ^ d ≤ w
        · simp only [hwb, ↓reduceIte]
          have hne : v ≠ w := by omega
          simp [hne]
        · simp only [hwb, ↓reduceIte]
          exact ih l hl v w (by omega) (by omega)

theorem incByteTree_height (d : Nat) (t : ByteTree) (ht : treeHeight t d) (v bit : Nat) :
    treeHeight (incByteTree t v bit) d := by
  induction d generalizing t v bit with
  | zero =>
    cases t with
    | BTLeaf _ => trivial
    | BTNode _ _ => cases ht
  | succ d ih =>
    cases t with
    | BTLeaf _ => cases ht
    | BTNode l r =>
      obtain ⟨hl, hr⟩ := ht
      simp only [incByteTree]
      split
      · exact ⟨hl, ih r hr _ _⟩
      · exact ⟨ih l hl _ _, hr⟩

theorem countNatInSpec_acc (xs : List Nat) (target acc : Nat) :
    countNatInSpec xs target acc = acc + countNatInSpec xs target 0 := by
  induction xs generalizing acc with
  | nil => simp [countNatInSpec]
  | cons h t ih =>
    simp only [countNatInSpec]
    rw [ih, ih (if h == target then 1 else 0)]
    split <;> omega

theorem countBytesTree_eq_spec (xs : List Nat) (hxs : ∀ v ∈ xs, v < 256)
    (t : ByteTree) (ht : treeHeight t 8) (w : Nat) (hw : w < 256) :
    getByteTreeSpec (countBytesTree xs t) w 128 =
      getByteTreeSpec t w 128 + countNatInSpec xs w 0 := by
  induction xs generalizing t with
  | nil => simp [countBytesTree, countNatInSpec]
  | cons v rest ih =>
    have hv : v < 256 := hxs v (by simp)
    have hrest : ∀ u ∈ rest, u < 256 := fun u hu => hxs u (by simp [hu])
    simp only [countBytesTree, countNatInSpec]
    have ht' : treeHeight (incByteTree t v 128) 8 := incByteTree_height 8 t ht v 128
    rw [ih hrest (incByteTree t v 128) ht']
    have hinc := get_incByteTree 8 t ht v w hv hw
    simp only [show bitOf 8 = 128 by rfl] at hinc
    rw [hinc]
    by_cases hvw : v = w
    · subst hvw
      have hbeq : (v == v) = true := beq_self_eq_true v
      simp only [hbeq, ↓reduceIte]
      rw [countNatInSpec_acc rest v 1]
      omega
    · have hbeq : (v == w) = false := beq_false_of_ne hvw
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hvw]
      omega

theorem countBytesTree_from_zero_eq_spec (xs : List Nat) (hxs : ∀ v ∈ xs, v < 256)
    (w : Nat) (hw : w < 256) :
    getByteTreeSpec (countBytesTree xs (mkZeroByteTree 8)) w 128 = countNatInSpec xs w 0 := by
  rw [countBytesTree_eq_spec xs hxs (mkZeroByteTree 8) (mkZeroByteTree_height 8) w hw]
  have hz := get_mkZeroByteTree 8 w
  simp only [show bitOf 8 = 128 by rfl] at hz
  omega

theorem getBytesTree_buildElemTree (d : Nat) (counts : ByteTree) (hc : treeHeight counts d)
    (base v : Nat) (hv : v < 2 ^ d) :
    getBytesTree (buildElemTree counts base (2 ^ d)) v (bitOf d) =
      let c := getByteTreeSpec counts v (bitOf d)
      let dec := byteToDec (base + v)
      if Nat.ble 4 c then cat (lit "__byte") dec
      else cat (cat (lit "(_root_.UInt8.ofNat (nat_lit ") dec) (lit "))") := by
  induction d generalizing counts base v with
  | zero =>
    cases counts with
    | BTLeaf c =>
      have hv0 : v = 0 := by omega
      subst hv0
      simp [buildElemTree, getBytesTree, getByteTreeSpec, bitOf]
    | BTNode _ _ => cases hc
  | succ d ih =>
    cases counts with
    | BTLeaf _ => cases hc
    | BTNode l r =>
      obtain ⟨hl, hr⟩ := hc
      have hspan : (2 ^ (d + 1)) / 2 = 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      simp only [bitOf_succ, buildElemTree, rt_quot2, hspan, getBytesTree, bitOf_div2, rt_sub, getByteTreeSpec]
      by_cases hvb : 2 ^ d ≤ v
      · have hv_ble : Nat.ble (2 ^ d) v = true := Nat.ble_eq.mpr hvb
        simp only [hv_ble, hvb, ↓reduceIte]
        have hrec := ih r hr (base + 2 ^ d) (v - 2 ^ d) (by omega)
        have hadd : base + 2 ^ d + (v - 2 ^ d) = base + v := by omega
        simpa [hadd] using hrec
      · have hv_ble : Nat.ble (2 ^ d) v = false := by
          cases h : Nat.ble (2 ^ d) v
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hvb
        simp only [hv_ble, hvb, Bool.false_eq_true, ↓reduceIte]
        exact ih l hl base v (by omega)

-- Full octet-list specification vs fast emitHexOctetsList
def emitHexOctetsListSpec (allVals : List Nat) : List Nat → Bool → List ByteArray → List ByteArray
  | [], _, acc => acc
  | v :: rest, firstItem, acc =>
    let c := countNatInSpec allVals v 0
    let dec := byteToDec v
    let elem := if Nat.ble 4 c then cat (lit "__byte") dec
                else cat (cat (lit "(_root_.UInt8.ofNat (nat_lit ") dec) (lit "))")
    let acc1 := if firstItem then elem :: acc else elem :: lit ", " :: acc
    emitHexOctetsListSpec allVals rest false acc1

theorem emitHexOctetsList_eq_spec (allVals : List Nat) (hall : ∀ u ∈ allVals, u < 256)
    (vs : List Nat) (hvs : ∀ u ∈ vs, u < 256) (firstItem : Bool) (acc : List ByteArray) :
    emitHexOctetsList (buildElemTree (countBytesTree allVals (mkZeroByteTree 8)) 0 256) vs firstItem acc =
      emitHexOctetsListSpec allVals vs firstItem acc := by
  induction vs generalizing firstItem acc with
  | nil => rfl
  | cons v rest ih =>
    have hv : v < 256 := hvs v (by simp)
    have hrest : ∀ u ∈ rest, u < 256 := fun u hu => hvs u (by simp [hu])
    simp only [emitHexOctetsList, emitHexOctetsListSpec]
    have hcnt : treeHeight (countBytesTree allVals (mkZeroByteTree 8)) 8 := by
      have h0 : ∀ xs, ∀ t, treeHeight t 8 → treeHeight (countBytesTree xs t) 8 := by
        intro xs
        induction xs with
        | nil => intro t ht; exact ht
        | cons x xs' ihxs => intro t ht; exact ihxs _ (incByteTree_height 8 t ht x 128)
      exact h0 allVals (mkZeroByteTree 8) (mkZeroByteTree_height 8)
    have hget := getBytesTree_buildElemTree 8 (countBytesTree allVals (mkZeroByteTree 8)) hcnt 0 v hv
    simp only [show bitOf 8 = 128 by rfl, show (2 : Nat) ^ 8 = 256 by rfl, Nat.zero_add] at hget
    rw [hget, countBytesTree_from_zero_eq_spec allVals hall v hv]
    exact ih hrest false _

-- Fast-path identity lemmas for sentinelToDots and rewriteRefs when no sentinel (0x01) / no "::" occurs
theorem sentinelToDots_fast_path (bs : ByteArray)
    (h : LexLeanStd.Text.find bs { data := #[1] } = Option.none) :
    sentinelToDots bs = bs := by
  simp [sentinelToDots, h]

theorem rewriteRefs_fast_path (bs : ByteArray) (own ext : List ByteArray) (hasMods : Bool)
    (h : LexLeanStd.Text.find bs (lit "::") = Option.none) :
    rewriteRefs bs own ext hasMods = Option.some bs := by
  simp [rewriteRefs, h]

#print axioms countBytesTree_from_zero_eq_spec
#print axioms getBytesTree_buildElemTree
#print axioms emitHexOctetsList_eq_spec
#print axioms sentinelToDots_fast_path
#print axioms rewriteRefs_fast_path

end HexLitEquiv
