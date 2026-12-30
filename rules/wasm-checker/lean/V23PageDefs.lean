import V23ProgDefs

open OneCheckerWasm.WasmCheckerV23

namespace OneCheckerWasm.ProgV23

/-! ## Page-faithful WebAssembly Memory Semantics (1 page = 65536 bytes) -/

def wasmPageSize : Nat := 65536

def validMemPage (mem : List Nat) : Prop :=
  mem.length ≤ wasmPageSize ∧ ∀ (i : Nat) (b : Nat), mem[i]? = some b → b < 256

theorem validMemPage_implies_validMem {mem : List Nat} (h : validMemPage mem) : validMem mem :=
  ⟨Nat.lt_of_le_of_lt h.1 (by decide), h.2⟩

mutual
/-- Page-faithful WebAssembly instruction semantics:
    for a 1-page (65536-byte) linear memory initialized with `mem` followed by zeros,
    `i32Load8U` loads `mem[addr]?.getD 0` whenever `addr < 65536`, and traps only when `addr ≥ 65536`. -/
def evalInstrP (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) : Instr → List Nat → List Nat → WasmStep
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
      if c != 0 then evalInstrsP wenv mem gas thn stk locs else evalInstrsP wenv mem gas els stk locs
  | .ifVoid thn, c :: stk, locs =>
      if c != 0 then evalInstrsP wenv mem gas thn stk locs else .ok stk locs
  | .i32Load8U, addr :: stk, locs =>
      if addr < wasmPageSize then .ok ((mem[addr]?.getD 0) :: stk) locs else .trap
  | .blockVoid b, stk, locs =>
      match evalInstrsP wenv mem gas b stk locs with
      | .ok s l => .ok s l
      | .br 0 s l => .ok s l
      | .br (d + 1) s l => .br d s l
      | .trap => .trap
      | .stuck => .stuck
  | .loopVoid b, stk, locs =>
      match gas with
      | 0 => .stuck
      | g + 1 =>
          match evalInstrsP wenv mem g b stk locs with
          | .ok s l => .ok s l
          | .br 0 s l => evalInstrP wenv mem g (.loopVoid b) s l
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

def evalInstrsP (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) : List Instr → List Nat → List Nat → WasmStep
  | [], stk, locs => .ok stk locs
  | i :: rest, stk, locs =>
      match evalInstrP wenv mem gas i stk locs with
      | .ok stk' locs' => evalInstrsP wenv mem gas rest stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck
termination_by is _ _ => (gas, sizeOf is)
end

theorem evalInstrsP_nil (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (stk locs : List Nat) :
    evalInstrsP wenv mem gas [] stk locs = .ok stk locs := by simp [evalInstrsP]

theorem evalInstrsP_cons (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (i : Instr) (rest : List Instr) (stk locs : List Nat) :
    evalInstrsP wenv mem gas (i :: rest) stk locs =
      match evalInstrP wenv mem gas i stk locs with
      | .ok stk' locs' => evalInstrsP wenv mem gas rest stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck := by
  simp [evalInstrsP]

theorem evalInstrsP_append (wenv : WasmCalleeEnv) (mem : List Nat) (gas : Nat) (is1 is2 : List Instr) (stk locs : List Nat) :
    evalInstrsP wenv mem gas (is1 ++ is2) stk locs =
      match evalInstrsP wenv mem gas is1 stk locs with
      | .ok stk' locs' => evalInstrsP wenv mem gas is2 stk' locs'
      | .br d stk' locs' => .br d stk' locs'
      | .trap => .trap
      | .stuck => .stuck := by
  induction is1 generalizing stk locs with
  | nil => simp [evalInstrsP_nil]
  | cons i rest ih =>
      simp only [List.cons_append, evalInstrsP_cons]
      cases evalInstrP wenv mem gas i stk locs with
      | ok stk' locs' => exact ih stk' locs'
      | br d stk' locs' => rfl
      | trap => rfl
      | stuck => rfl

/-- Concrete fuel-based page-faithful WebAssembly semantics for multi-function modules. -/
def evalInstrsPC (helpers : List WasmFunc) (mem : List Nat) :
    Nat → Nat → List Instr → List Nat → List Nat → WasmStep
  | 0, gas, is, stk, locs => evalInstrsP [] mem gas is stk locs
  | c + 1, gas, is, stk, locs =>
      let wenv : WasmCalleeEnv := helpers.map fun wf mlen arg =>
        if wf.numParams == 1 then
          match evalInstrsPC helpers mem c gas wf.body [] (mlen :: arg :: List.replicate wf.numExtraLocals 0) with
          | .ok [r] _ => .val r
          | .trap => .trap
          | _ => .stuck
        else .stuck
      evalInstrsP wenv mem gas is stk locs

def wasmCalleeAtP (helpers : List WasmFunc) (mem : List Nat) (callFuel gas : Nat) (wf : WasmFunc) :
    Nat → Nat → WasmOutcome :=
  fun mlen arg =>
    if wf.numParams == 1 then
      match evalInstrsPC helpers mem callFuel gas wf.body [] (mlen :: arg :: List.replicate wf.numExtraLocals 0) with
      | .ok [r] _ => .val r
      | .trap => .trap
      | _ => .stuck
    else .stuck

theorem evalInstrsPC_zero (helpers : List WasmFunc) (mem : List Nat) (gas : Nat)
    (is : List Instr) (stk locs : List Nat) :
    evalInstrsPC helpers mem 0 gas is stk locs = evalInstrsP [] mem gas is stk locs := rfl

theorem evalInstrsPC_succ (helpers : List WasmFunc) (mem : List Nat) (c gas : Nat)
    (is : List Instr) (stk locs : List Nat) :
    evalInstrsPC helpers mem (c + 1) gas is stk locs =
      evalInstrsP (helpers.map (wasmCalleeAtP helpers mem c gas)) mem gas is stk locs := rfl

def evalProgramWasmPage (callFuel gas : Nat) (m : WasmModule) (mem : List Nat) (args : List Nat) : WasmOutcome :=
  if args.length == m.numParams then
    let locs := mem.length :: args ++ List.replicate m.numExtraLocals 0
    match evalInstrsPC m.helpers mem callFuel gas m.body [] locs with
    | .ok [res] _ => .val res
    | .trap => .trap
    | _ => .stuck
  else .stuck

end OneCheckerWasm.ProgV23
