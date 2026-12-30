import V23ProgDefs

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.ProgV23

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



/-! ## Multi-function Binary Encoder and Round-Trip Proof -/

def encodeTypeEntry (np : Nat) : List Nat :=
  [96] ++ encodeULEB128 (1 + np) ++ List.replicate (1 + np) 127 ++ [1, 127]

def encodeTypeEntries : List WasmFunc → List Nat
  | [] => []
  | wf :: rest => encodeTypeEntry wf.numParams ++ encodeTypeEntries rest

def encodeIndexVec : Nat → Nat → List Nat
  | _, 0 => []
  | start, k + 1 => encodeULEB128 start ++ encodeIndexVec (start + 1) k

def encodeFuncBodyInner (wf : WasmFunc) : List Nat :=
  let localsEnc :=
    if wf.numExtraLocals == 0 then [0]
    else [1] ++ encodeULEB128 wf.numExtraLocals ++ [127]
  localsEnc ++ encodeInstrs wf.body ++ [11]

def encodeFuncBody (wf : WasmFunc) : List Nat :=
  let fb := encodeFuncBodyInner wf
  encodeULEB128 fb.length ++ fb

def encodeFuncBodies : List WasmFunc → List Nat
  | [] => []
  | wf :: rest => encodeFuncBody wf ++ encodeFuncBodies rest

def entryWasmFunc (m : WasmModule) : WasmFunc :=
  { numParams := m.numParams, numExtraLocals := m.numExtraLocals, body := m.body }

def allWasmFuncs (m : WasmModule) : List WasmFunc :=
  m.helpers ++ [entryWasmFunc m]

def encodeModuleMulti (m : WasmModule) : List Nat :=
  let fs := allWasmFuncs m
  let n := fs.length
  let typePay := n :: encodeTypeEntries fs
  let funcPay := n :: encodeIndexVec 0 n
  let memPay  := [1, 0] ++ encodeULEB128 m.memPages
  let expPay  := [2, 1, 102, 0, n - 1, 3, 109, 101, 109, 2, 0]
  let codePay := n :: encodeFuncBodies fs
  wasmHeader ++ encodeSection 1 typePay ++ encodeSection 3 funcPay ++
    encodeSection 5 memPay ++ encodeSection 7 expPay ++ encodeSection 10 codePay

/-- Unified binary encoder for single-function and multi-function WasmModules. -/
def encodeModuleFull (m : WasmModule) : List Nat :=
  if m.helpers.isEmpty then encodeModule m else encodeModuleMulti m

/-- Well-formedness conditions for a single WasmFunc to round-trip through decodeModule. -/
def wfFunc (wf : WasmFunc) : Prop :=
  validInstrs wf.body ∧
  1 + wf.numParams < u32Limit ∧
  wf.numExtraLocals < u32Limit ∧
  (encodeInstrs wf.body).length < u32Limit

/-- Well-formedness conditions for a WasmModule (0 to 126 helpers) to round-trip through decodeModule. -/
def wfModule (m : WasmModule) : Prop :=
  m.helpers.length < 127 ∧
  0 < m.memPages ∧ m.memPages < u32Limit ∧
  (∀ h ∈ m.helpers, wfFunc h) ∧
  wfFunc (entryWasmFunc m)

private theorem u32_lt_uleb10 (n : Nat) (h : n < u32Limit) : n < 128 ^ 10 := by
  unfold u32Limit at h; omega

private theorem encodeTypeEntry_length_le (np : Nat) (hnp : 1 + np < u32Limit) :
    (encodeTypeEntry np).length ≤ u32Limit + 13 := by
  have hu := encodeULEB128_length_le (1 + np) (u32_lt_uleb10 _ hnp)
  unfold encodeTypeEntry
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

private theorem encodeTypeEntries_length_le (fs : List WasmFunc)
    (hfs : ∀ wf ∈ fs, 1 + wf.numParams < u32Limit) :
    (encodeTypeEntries fs).length ≤ fs.length * (u32Limit + 13) := by
  induction fs with
  | nil => simp [encodeTypeEntries]
  | cons wf rest ih =>
      simp only [encodeTypeEntries, List.length_append, List.length_cons]
      have h1 := encodeTypeEntry_length_le wf.numParams (hfs wf (by simp))
      have h2 := ih (fun w hw => hfs w (by simp [hw]))
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem encodeIndexVec_length_le (start k : Nat) (hk : start + k < 128 ^ 10) :
    (encodeIndexVec start k).length ≤ k * 10 := by
  induction k generalizing start with
  | zero => simp [encodeIndexVec]
  | succ k ih =>
      simp only [encodeIndexVec, List.length_append]
      have h1 := encodeULEB128_length_le start (by omega)
      have h2 := ih (start + 1) (by omega)
      omega

private theorem encodeFuncBodyInner_length_lt (wf : WasmFunc) (hwf : wfFunc wf) :
    (encodeFuncBodyInner wf).length < u32Limit + 13 := by
  rcases hwf with ⟨_, _, hnl, hbody⟩
  unfold encodeFuncBodyInner
  cases hnl0 : wf.numExtraLocals with
  | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      omega
  | succ k =>
      have hne : ((k + 1) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero k)
      have hu := encodeULEB128_length_le (k + 1) (u32_lt_uleb10 _ (hnl0 ▸ hnl))
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem encodeFuncBody_length_le (wf : WasmFunc) (hwf : wfFunc wf) :
    (encodeFuncBody wf).length ≤ u32Limit + 23 := by
  have h1 := encodeFuncBodyInner_length_lt wf hwf
  have h10 : (encodeFuncBodyInner wf).length < 128 ^ 10 := by
    unfold u32Limit at h1; omega
  have hu := encodeULEB128_length_le _ h10
  unfold encodeFuncBody
  simp only [List.length_append]
  omega

private theorem encodeFuncBodies_length_le (fs : List WasmFunc)
    (hfs : ∀ wf ∈ fs, wfFunc wf) :
    (encodeFuncBodies fs).length ≤ fs.length * (u32Limit + 23) := by
  induction fs with
  | nil => simp [encodeFuncBodies]
  | cons wf rest ih =>
      simp only [encodeFuncBodies, List.length_append, List.length_cons]
      have h1 := encodeFuncBody_length_le wf (hfs wf (by simp))
      have h2 := ih (fun w hw => hfs w (by simp [hw]))
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem decodeTypeEntry_encode (np : Nat) (rest : List Nat) (hnp : 1 + np < u32Limit) :
    decodeTypeEntry (encodeTypeEntry np ++ rest) = some (.mk np rest) := by
  unfold decodeTypeEntry decodeTypeEntryRest decodeTypeEntryTail encodeTypeEntry
  simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.beq_refl, ↓reduceIte]
  rw [decodeULEB128_encode (1 + np) (u32_lt_uleb10 _ hnp)]
  dsimp only
  have hpos : Nat.blt 0 (1 + np) = true := (nat_blt_true_iff 0 (1 + np)).mpr (by omega)
  rw [hpos, if_pos rfl, listTake_eq, listDrop_eq, listReplicateNat_eq]
  rw [List.take_left' (List.length_replicate ..), List.drop_left' (List.length_replicate ..)]
  rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]
  simp only [Nat.beq_refl, ↓reduceIte, portable_sub]
  have hsub : 1 + np - 1 = np := by omega
  rw [hsub]

private theorem decodeTypesAux_encode (fs : List WasmFunc) (rest : List Nat)
    (hfs : ∀ wf ∈ fs, 1 + wf.numParams < u32Limit) :
    decodeTypesAux fs.length (encodeTypeEntries fs ++ rest) = some (.mk (fs.map (·.numParams)) rest) := by
  induction fs generalizing rest with
  | nil => simp [decodeTypesAux, encodeTypeEntries]
  | cons wf tail ih =>
      simp only [List.length_cons, encodeTypeEntries, List.append_assoc, decodeTypesAux]
      rw [decodeTypeEntry_encode wf.numParams _ (hfs wf (by simp))]
      dsimp only
      rw [ih rest (fun w hw => hfs w (by simp [hw]))]
      rfl

private theorem decodeIndexVecAux_encode (start k : Nat) (rest : List Nat) (hk : start + k < 128 ^ 10) :
    decodeIndexVecAux k start (encodeIndexVec start k ++ rest) = some (.mk [] rest) := by
  induction k generalizing start with
  | zero => simp [decodeIndexVecAux, encodeIndexVec]
  | succ k ih =>
      simp only [encodeIndexVec, List.append_assoc, decodeIndexVecAux]
      rw [decodeULEB128_encode start (by omega)]
      dsimp only
      rw [Nat.beq_refl, if_pos rfl]
      exact ih (start + 1) (by omega)

private theorem decodeFuncBody_encode (wf : WasmFunc) (rest : List Nat) (hwf : wfFunc wf) :
    decodeFuncBody wf.numParams (encodeFuncBody wf ++ rest) = some (.mk wf rest) := by
  have hfbLt := encodeFuncBodyInner_length_lt wf hwf
  have hfb10 : (encodeFuncBodyInner wf).length < 128 ^ 10 := by unfold u32Limit at hfbLt; omega
  rcases hwf with ⟨hv, _, hnl, _⟩
  unfold decodeFuncBody encodeFuncBody
  rw [List.append_assoc, decodeULEB128_encode _ hfb10]; dsimp only
  unfold takeExact
  simp only [listLen_eq, listTake_eq, listDrop_eq]
  have hle : Nat.ble (encodeFuncBodyInner wf).length (encodeFuncBodyInner wf ++ rest).length = true :=
    (nat_ble_true_iff _ _).mpr (by simp)
  rw [hle, if_pos rfl, List.take_left, List.drop_left]; dsimp only
  cases wf with | mk np nl body =>
  dsimp only at hv hnl ⊢
  unfold encodeFuncBodyInner
  cases nl with
  | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
        Nat.beq_refl, listLen_eq]
      rw [decodeInstrsAux_encode _ body hv 11 (Or.inl rfl) [] (by simp)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]
  | succ k =>
      have hne : ((k + 1) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero k)
      have h10f : Nat.beq 1 0 = false := rfl
      have hpos : Nat.blt 0 (k + 1) = true := (nat_blt_true_iff _ _).mpr (Nat.zero_lt_succ k)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      rw [h10f, if_neg Bool.false_ne_true, Nat.beq_refl, if_pos rfl]
      rw [decodeULEB128_encode (k + 1) (u32_lt_uleb10 _ hnl)]; dsimp only
      simp only [List.cons_append, List.nil_append, Nat.beq_refl, hpos, ↓reduceIte, listLen_eq]
      rw [decodeInstrsAux_encode _ body hv 11 (Or.inl rfl) [] (by simp)]; dsimp only
      rw [(natListEq_iff _ _).mpr rfl, if_pos rfl]

private theorem decodeFuncBodiesAux_encode (fs : List WasmFunc) (rest : List Nat)
    (hfs : ∀ wf ∈ fs, wfFunc wf) :
    decodeFuncBodiesAux (fs.length + 1) (fs.map (·.numParams)) (encodeFuncBodies fs ++ rest) =
      some (.mk fs rest) := by
  induction fs generalizing rest with
  | nil => simp [decodeFuncBodiesAux, encodeFuncBodies]
  | cons wf tail ih =>
      simp only [List.length_cons, List.map_cons, encodeFuncBodies, List.append_assoc]
      rw [decodeFuncBodiesAux]; dsimp only
      rw [decodeFuncBody_encode wf _ (hfs wf (by simp))]; dsimp only
      rw [ih rest (fun w hw => hfs w (by simp [hw]))]

private theorem lastFunc_append_singleton (hs : List WasmFunc) (e : WasmFunc) :
    lastFunc (hs ++ [e]) = some e := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
      cases rest with
      | nil => rfl
      | cons h2 t2 => simp only [List.cons_append, lastFunc]; exact ih

private theorem splitLastFunc_append_singleton (hs : List WasmFunc) (e : WasmFunc) :
    splitLastFunc (hs ++ [e]) = some (.mk hs []) := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
      cases rest with
      | nil => rfl
      | cons h2 t2 =>
          change (match splitLastFunc (h2 :: (t2 ++ [e])) with | some sb => some (FuncsBytes.mk (h :: sb.1) sb.2) | none => none) = some (FuncsBytes.mk (h :: h2 :: t2) [])
          rw [show h2 :: (t2 ++ [e]) = (h2 :: t2) ++ [e] from rfl, ih]

/-- Multi-function decoder round-trip: for any well-formed WasmModule with at least one helper
    (1 <= helpers.length < 127), decodeModule (encodeModuleMulti m) = some m. -/
theorem decodeModule_encodeModuleMulti (m : WasmModule) (hm : wfModule m) (hnonempty : m.helpers ≠ []) :
    decodeModule (encodeModuleMulti m) = some m := by
  rcases hm with ⟨hhsLt, hmpPos, hmpB, hhsWf, hentryWf⟩
  let fs := allWasmFuncs m
  let n := fs.length
  have hfsWf : ∀ wf ∈ fs, wfFunc wf := by
    intro wf hwf
    simp only [fs, allWasmFuncs, List.mem_append, List.mem_singleton] at hwf
    rcases hwf with hh | rfl
    · exact hhsWf wf hh
    · exact hentryWf
  have hnGt1 : 1 < n := by
    have hpos : 0 < m.helpers.length := by cases h : m.helpers with | nil => exact absurd h hnonempty | cons _ _ => simp
    simp only [n, fs, allWasmFuncs, List.length_append, List.length_singleton]; omega
  have hnLt128 : n < 128 := by
    simp only [n, fs, allWasmFuncs, List.length_append, List.length_singleton]; omega
  have hTypeLen : (n :: encodeTypeEntries fs).length < 128 ^ 10 := by
    have h1 := encodeTypeEntries_length_le fs (fun wf hwf => (hfsWf wf hwf).2.1)
    simp only [List.length_cons]; unfold u32Limit at h1; omega
  have hFuncLen : (n :: encodeIndexVec 0 n).length < 128 ^ 10 := by
    have h1 := encodeIndexVec_length_le 0 n (by omega)
    simp only [List.length_cons]; omega
  have hMemLen : ([1, 0] ++ encodeULEB128 m.memPages).length < 128 ^ 10 := by
    have h1 := encodeULEB128_length_le m.memPages (u32_lt_uleb10 _ hmpB)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hCodeLen : (n :: encodeFuncBodies fs).length < 128 ^ 10 := by
    have h1 := encodeFuncBodies_length_le fs hfsWf
    simp only [List.length_cons]; unfold u32Limit at h1; omega
  -- First show decodeModuleSingle rejects because t0 = n > 1
  have hSingleNone : decodeModuleSingle (encodeModuleMulti m) = none := by
    unfold decodeModuleSingle encodeModuleMulti
    dsimp only [fs, n]
    rw [listTake_eq, listDrop_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [List.take_left' (by rfl), List.drop_left' (by rfl), (natListEq_iff _ _).mpr rfl, if_pos rfl]
    rw [decodeSection_encode 1 _ _ hTypeLen]; dsimp only
    have hne1 : Nat.beq n 1 = false := by
      cases h : Nat.beq n 1 with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true h; omega
    rw [hne1, if_neg Bool.false_ne_true]
  unfold decodeModule
  rw [hSingleNone]
  dsimp only
  unfold decodeModuleMultiAll encodeModuleMulti
  dsimp only [fs, n]
  rw [listTake_eq, listDrop_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [List.take_left' (by rfl), List.drop_left' (by rfl), (natListEq_iff _ _).mpr rfl, if_pos rfl]
  rw [decodeSection_encode 1 _ _ hTypeLen]; dsimp only
  have hgt1B : Nat.blt 1 n = true := (nat_blt_true_iff 1 n).mpr hnGt1
  have hlt128B : Nat.blt n 128 = true := (nat_blt_true_iff n 128).mpr hnLt128
  rw [hgt1B, if_pos rfl, hlt128B, if_pos rfl]
  have hty := decodeTypesAux_encode fs [] (fun wf hwf => (hfsWf wf hwf).2.1)
  rw [List.append_nil] at hty
  rw [hty]; dsimp only
  unfold decodeModuleMulti
  rw [decodeSection_encode 3 _ _ hFuncLen]; dsimp only
  rw [Nat.beq_refl, if_pos rfl]
  have hiv := decodeIndexVecAux_encode 0 n [] (by omega)
  rw [List.append_nil] at hiv
  rw [hiv]; dsimp only
  unfold decodeMemSection
  rw [decodeSection_encode 5 _ _ hMemLen]; dsimp only [List.cons_append, List.nil_append]
  rw [Nat.beq_refl, if_pos rfl, Nat.beq_refl, if_pos rfl]
  have hmpDec := decodeULEB128_encode m.memPages (u32_lt_uleb10 _ hmpB) []
  rw [List.append_nil] at hmpDec
  rw [hmpDec]; dsimp only
  have hmpPosB : Nat.blt 0 m.memPages = true := (nat_blt_true_iff 0 m.memPages).mpr hmpPos
  rw [hmpPosB, if_pos rfl]
  unfold decodeExportSection
  rw [decodeSection_encode 7 _ _ (by change 11 < 128 ^ 10; omega)]; dsimp only
  simp only [portable_sub, natListEq_iff, ↓reduceIte]
  unfold decodeCodeSection
  have h10s := decodeSection_encode 10 (n :: encodeFuncBodies fs) [] hCodeLen
  rw [List.append_nil] at h10s
  rw [h10s]; dsimp only
  rw [Nat.beq_refl, if_pos rfl]
  have hfb := decodeFuncBodiesAux_encode fs [] hfsWf
  rw [List.append_nil] at hfb
  rw [hfb]; dsimp only
  unfold finishFuncs
  dsimp only [fs, allWasmFuncs]
  rw [lastFunc_append_singleton, splitLastFunc_append_singleton]
  rfl

/-- Unified round-trip theorem for ALL well-formed WasmModules (both single-function and multi-function). -/
theorem decodeModule_encodeModuleFull (m : WasmModule) (hm : wfModule m) :
    decodeModule (encodeModuleFull m) = some m := by
  unfold encodeModuleFull
  cases hhs : m.helpers with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      rcases hm with ⟨_, hmpPos, hmpB, _, hv, hnp, hnl, hbody⟩
      exact decodeModule_encodeModule m hv hnp hnl hmpPos hmpB hbody hhs
  | cons h rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact decodeModule_encodeModuleMulti m hm (by simp [hhs])

end OneCheckerWasm.ProgV23

#print axioms OneCheckerWasm.ProgV23.decodeModule_encodeModuleMulti
#print axioms OneCheckerWasm.ProgV23.decodeModule_encodeModuleFull

