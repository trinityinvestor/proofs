/-
LRAT runner for the one small checker.
Accept path: Std.Tactic.BVDecide.LRAT.check (Lean 4.32.2), unchanged.
The DIMACS text reader below is tested, not proved.

Usage:
  lrat-runner unsat <problem.cnf> <proof.lrat>   prints PROVEN or UNDECIDED <reason>
  lrat-runner sat   <problem.cnf> <model.txt>   prints REFUTED or UNDECIDED <reason>
Exit code is 0 whenever an answer was printed.
-/
import Std.Tactic.BVDecide.LRAT

open Std.Sat
open Std.Tactic.BVDecide

def maxFileBytes : Nat := 16 * 1024 * 1024
def maxDigits : Nat := 20
def maxModelVariable : Nat := 1000000

/-- Input limits, checked over the whole file before any numeric conversion. -/
def checkLimits (bs : ByteArray) (proof : Bool) : Except String Unit := do
  if bs.size > maxFileBytes then throw "input limit: file is larger than 16 MiB"
  let binary := proof && bs.size > 0 && (bs.get! 0 == 97 || bs.get! 0 == 100)
  let mut count := 0
  for i in [0:bs.size] do
    let b := bs.get! i
    if binary then
      if b &&& 128 != 0 then
        count := count + 1
        if count >= 5 then throw "input limit: binary LRAT number is longer than five bytes"
      else count := 0
    else
      if 48 ≤ b && b ≤ 57 then
        count := count + 1
        if count > maxDigits then throw "input limit: a number has more than 20 digits"
      else count := 0

def readLimited (path : String) : IO ByteArray := do
  let h ← IO.FS.Handle.mk path .read
  let mut out := ByteArray.empty
  let mut done := false
  while !done do
    let want := min 65536 (maxFileBytes + 1 - out.size)
    if want == 0 then done := true
    else
      let chunk ← h.read want.toUSize
      if chunk.size == 0 then done := true
      else out := out ++ chunk
  return out

/-- Largest variable or id accepted. Bigger numbers are refused (UNDECIDED), never accepted. -/
def maxNumber : Nat := 2147483647

structure Dimacs where
  headerVars : Nat
  headerClauses : Nat
  clauses : Array (Array Int)

inductive Tok where
  | num (n : Nat)
  | p | cnf | comment | other

/-- Split bytes on ASCII whitespace (space, tab, LF, CR, FF, VT). Non-ASCII bytes are an error. -/
def tokenize (bs : ByteArray) : Except String (Array (ByteArray × Nat)) := do
  let mut toks := #[]
  let mut start : Option Nat := none
  for i in [0:bs.size] do
    let b := bs.get! i
    if b > 127 then throw s!"non ASCII byte at offset {i}"
    let ws := b == 32 || b == 9 || b == 10 || b == 13 || b == 12 || b == 11
    match start, ws with
    | none, false => start := some i
    | some s, true => toks := toks.push (bs.extract s i, s); start := none
    | _, _ => pure ()
  if let some s := start then toks := toks.push (bs.extract s bs.size, s)
  return toks

def isDigits (t : ByteArray) (from_ : Nat) : Bool :=
  t.size > from_ && (List.range (t.size - from_)).all (fun k => let c := t.get! (from_ + k); 48 ≤ c && c ≤ 57)

def digitsToNat (t : ByteArray) (from_ : Nat) : Nat :=
  (List.range (t.size - from_)).foldl (fun acc k => acc * 10 + ((t.get! (from_ + k)).toNat - 48)) 0

/-- Parse DIMACS CNF text. Strict: one header, clauses ended by 0, counts must match the header. -/
def parseDimacs (bs : ByteArray) : Except String Dimacs := do
  let toks ← tokenize bs
  let mut i := 0
  let mut header : Option (Nat × Nat) := none
  let mut clauses : Array (Array Int) := #[]
  let mut cur : Array Int := #[]
  let mut inClause := false
  let mut maxVar := 0
  while i < toks.size do
    let (t, _) := toks[i]!
    let s := String.fromUTF8! t
    if header.isNone then
      if s == "c" then
        -- skip comment: comments are whole lines; skip tokens until a token that starts a line.
        -- Simpler: comments were removed before tokenizing (see stripComments).
        throw "internal: comment token left"
      if s != "p" then throw "expected 'p cnf' header"
      if i + 3 ≥ toks.size then throw "truncated header"
      let k := String.fromUTF8! (toks[i+1]!).1
      if k != "cnf" then throw "header is not 'p cnf'"
      let vt := (toks[i+2]!).1
      let ct := (toks[i+3]!).1
      if !(isDigits vt 0 && isDigits ct 0) then throw "header counts are not numbers"
      let v := digitsToNat vt 0
      let c := digitsToNat ct 0
      if v > maxNumber || c > maxNumber then throw "header count too large"
      header := some (v, c)
      i := i + 4
    else
      if s == "c" then throw "internal: comment token left"
      if s == "%" then
        -- SATLIB end marker: rest ignored only if nothing but optional '0' follows
        for j in [i+1:toks.size] do
          if String.fromUTF8! (toks[j]!).1 != "0" then throw "text after % marker"
        i := toks.size
      else
        let (neg, body) := if t.get! 0 == 45 then (true, 1) else (false, 0)
        if !isDigits t body then throw s!"bad token '{s}'"
        if t.size - body > 1 && t.get! body == 48 then throw s!"leading zero in '{s}'"
        let n := digitsToNat t body
        if n > maxNumber then throw s!"number too large '{s}'"
        if n == 0 then
          if neg then throw "'-0' is not a literal"
          clauses := clauses.push cur
          cur := #[]
          inClause := false
        else
          if neg && body == 0 then pure ()
          cur := cur.push (if neg then -(Int.ofNat n) else Int.ofNat n)
          maxVar := Nat.max maxVar n
          inClause := true
        i := i + 1
  let some (hv, hc) := header | throw "missing 'p cnf' header"
  if inClause then throw "last clause is not ended by 0 (truncated file?)"
  if clauses.size != hc then throw s!"header says {hc} clauses, file has {clauses.size}"
  if maxVar > hv then throw s!"literal {maxVar} is above the header variable count {hv}"
  return { headerVars := hv, headerClauses := hc, clauses := clauses }

/-- Remove comment lines (a line whose first non blank character is 'c'). -/
def stripComments (bs : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity bs.size
  let mut i := 0
  let mut lineStart := true
  let mut inComment := false
  while i < bs.size do
    let b := bs.get! i
    if inComment then
      if b == 10 then inComment := false; out := out.push 10; lineStart := true
    else if lineStart && (b == 32 || b == 9 || b == 13) then
      out := out.push b
    else if lineStart && b == 99 then
      inComment := true
    else
      out := out.push b
      lineStart := b == 10
    i := i + 1
  return out

/-- DIMACS literal to Lean's CNF Nat literal: variable n becomes n - 1 (Lean adds 1 back for DIMACS ids). -/
def toCnf (d : Dimacs) : CNF Nat :=
  CNF.mk <| d.clauses.map fun c => c.toList.map fun l =>
    if l > 0 then (l.toNat - 1, true) else (l.natAbs - 1, false)

def readDimacs (path : String) : IO (Except String Dimacs) := do
  let bs ← readLimited path
  if bs.size == 0 then return .error "empty problem file"
  match checkLimits bs false with
  | .error e => return .error e
  | .ok _ => return parseDimacs (stripComments bs)

/-- Check a model: lines 'v <lit> ...'. Every variable of the formula must get exactly one value. -/
def parseModel (bs : ByteArray) : Except String (Array (Option Bool)) := do
  let some text := String.fromUTF8? bs | throw "model is not valid UTF8 text"
  let mut vals : Array (Option Bool) := #[none]
  let mut seen := false
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "c " || line == "c" || line.startsWith "s " then continue
    let line := if line.startsWith "v " || line == "v" then (line.drop 1).toString else line
    for tok in line.splitOn " " do
      let tok := tok.trimAscii.toString
      if tok.isEmpty then continue
      seen := true
      let (neg, body) := if tok.startsWith "-" then (true, (tok.drop 1).toString) else (false, tok)
      if body.isEmpty || !body.all Char.isDigit then throw s!"bad model token '{tok}'"
      let n := body.toNat!
      if n > maxModelVariable then throw "input limit: model variable is larger than 1000000"
      if n == 0 then continue
      if n ≥ vals.size then vals := vals ++ Array.replicate (n + 1 - vals.size) none
      match vals[n]! with
      | some old => if old != !neg then throw s!"variable {n} is given two values"
      | none => vals := vals.set! n (some (!neg))
  if !seen then throw "empty model"
  return vals

def modelSatisfies (d : Dimacs) (vals : Array (Option Bool)) : Except String Unit := do
  let mut idx := 0
  for c in d.clauses do
    idx := idx + 1
    let mut ok := false
    for l in c do
      let v := l.natAbs
      let value ← match (if v < vals.size then vals[v]! else none) with
        | some b => pure b
        | none => throw s!"variable {v} has no value in the model"
      if (l > 0 && value) || (l < 0 && !value) then ok := true
    if !ok then throw s!"clause {idx} is not satisfied by the model"
  return ()

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["unsat", cnfPath, lratPath] =>
      match ← readDimacs cnfPath with
      | .error e => IO.println s!"UNDECIDED problem: {e}"
      | .ok d =>
        let pb ← readLimited lratPath
        if let .error e := checkLimits pb true then
          IO.println s!"UNDECIDED proof: {e}"
          return 0
        if pb.size == 0 then IO.println "UNDECIDED proof: empty proof file"
        else
          match LRAT.parseLRATProof pb with
          | .error e => IO.println s!"UNDECIDED proof: LRAT parse failed: {e}"
          | .ok actions =>
            if LRAT.check actions (toCnf d) then IO.println "PROVEN"
            else IO.println "UNDECIDED proof: Lean's LRAT checker did not accept it"
    | ["sat", cnfPath, modelPath] =>
      match ← readDimacs cnfPath with
      | .error e => IO.println s!"UNDECIDED problem: {e}"
      | .ok d =>
        let mb ← readLimited modelPath
        if let .error e := checkLimits mb false then
          IO.println s!"UNDECIDED model: {e}"
          return 0
        match parseModel mb with
        | .error e => IO.println s!"UNDECIDED model: {e}"
        | .ok vals =>
          match modelSatisfies d vals with
          | .error e => IO.println s!"UNDECIDED model: {e}"
          | .ok _ => IO.println "REFUTED"
    | _ => IO.println "usage: lrat-runner unsat <problem.cnf> <proof.lrat> | sat <problem.cnf> <model>"; return 2
  catch e =>
    IO.println s!"UNDECIDED runner error: {e}"
  return 0
