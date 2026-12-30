-- WasmV22vsV21EquivRunner.lean
-- Equivalence check: Step 2.2 checker (V22) vs Step 2.1 checker (V21) on the shared subset
-- (the V21 datasets, which contain no loops). Prints both verdicts per case.

import OneCheckerWasm.WasmCheckerV21
import OneCheckerWasm.WasmCheckerV22

/-- Folder with the test files written by the Node.js generators. Set WASM_ORACLE_DIR to choose it. -/
def oracleDir : IO String := do
  return (← IO.getEnv "WASM_ORACLE_DIR").getD "wasm-oracle"


private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexBytes (s : String) : Option (List Nat) :=
  let rec go : List Char → List Nat → Option (List Nat)
    | [], acc => some acc.reverse
    | c1 :: c2 :: rest, acc =>
        match hexVal c1, hexVal c2 with
        | some h1, some h2 => go rest ((h1 * 16 + h2) :: acc)
        | _, _ => none
    | _, _ => none
  go s.toList []

private def parseType21 (s : String) : Option OneCheckerWasm.WasmCheckerV21.SrcType :=
  match s with | "u" => some .u32 | "b" => some .bool | _ => none

private def parseBinOp21 (s : String) : Option OneCheckerWasm.WasmCheckerV21.BinOp :=
  match s with
  | "checkedAdd" => some .checkedAdd | "checkedSub" => some .checkedSub | "checkedMul" => some .checkedMul
  | "checkedDiv" => some .checkedDiv | "checkedRem" => some .checkedRem
  | "eqU32" => some .eqU32 | "neU32" => some .neU32 | "ltU32" => some .ltU32 | "gtU32" => some .gtU32
  | "leU32" => some .leU32 | "geU32" => some .geU32 | "andBool" => some .andBool | "orBool" => some .orBool
  | _ => none

private def parseExpr21 : Nat → List String → Option (OneCheckerWasm.WasmCheckerV21.SrcExpr × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tok :: rest =>
    match tok with
    | "U" => match rest with | n :: r => n.toNat?.map (fun n => (.constU32 n, r)) | _ => none
    | "B" => match rest with | "1" :: r => some (.constBool true, r) | "0" :: r => some (.constBool false, r) | _ => none
    | "V" => match rest with | i :: r => i.toNat?.map (fun i => (.var i, r)) | _ => none
    | "ML" => some (.memLen, rest)
    | "LB" => (parseExpr21 fuel rest).map (fun (e, r) => (.loadByte e, r))
    | "L" => match parseExpr21 fuel rest with
        | some (a, r1) => (parseExpr21 fuel r1).map (fun (b, r2) => (.letE a b, r2))
        | none => none
    | "I" => match parseExpr21 fuel rest with
        | some (a, r1) => match parseExpr21 fuel r1 with
          | some (b, r2) => (parseExpr21 fuel r2).map (fun (c, r3) => (.ifE a b c, r3))
          | none => none
        | none => none
    | "N" => (parseExpr21 fuel rest).map (fun (e, r) => (.notE e, r))
    | "O" => match rest with
        | op :: r0 => match parseBinOp21 op with
          | some o => match parseExpr21 fuel r0 with
            | some (a, r1) => (parseExpr21 fuel r1).map (fun (b, r2) => (.binE o a b, r2))
            | none => none
          | none => none
        | _ => none
    | _ => none

private def parseFunc21 (s : String) : Option OneCheckerWasm.WasmCheckerV21.SrcFunc :=
  let toks := s.splitOn " " |>.filter (fun x => !x.isEmpty)
  match toks with
  | npStr :: rest =>
    match npStr.toNat? with
    | some np =>
      if rest.length < np + 2 then none else
      match (rest.take np).mapM parseType21, rest.drop np with
      | some pts, rt :: exprToks =>
        match parseType21 rt, parseExpr21 (exprToks.length + 1) exprToks with
        | some rt, some (body, []) => some { paramTypes := pts, retType := rt, body := body }
        | _, _ => none
      | _, _ => none
    | none => none
  | [] => none

private def parseCert21 : Nat → List String → Option (OneCheckerWasm.WasmCheckerV21.Cert × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tok :: rest =>
    let one (k : OneCheckerWasm.WasmCheckerV21.Cert → OneCheckerWasm.WasmCheckerV21.Cert) :=
      (parseCert21 fuel rest).map (fun (c, r) => (k c, r))
    let two (k : OneCheckerWasm.WasmCheckerV21.Cert → OneCheckerWasm.WasmCheckerV21.Cert → OneCheckerWasm.WasmCheckerV21.Cert) :=
      match parseCert21 fuel rest with
      | some (a, r1) => (parseCert21 fuel r1).map (fun (b, r2) => (k a b, r2))
      | none => none
    match tok with
    | "CU" => some (.cConstU32, rest)
    | "CB" => some (.cConstBool, rest)
    | "CV" => some (.cVar, rest)
    | "CML" => some (.cMemLen, rest)
    | "CLB" => match rest with
        | t :: r0 => match t.toNat? with
          | some t => (parseCert21 fuel r0).map (fun (c, r) => (.cLoadByte t c, r))
          | none => none
        | _ => none
    | "CL" => two .cLet
    | "CI" => match parseCert21 fuel rest with
        | some (a, r1) => match parseCert21 fuel r1 with
          | some (b, r2) => (parseCert21 fuel r2).map (fun (c, r3) => (.cIf a b c, r3))
          | none => none
        | none => none
    | "CN" => one .cNot
    | "CS" => two .cSimpleBin
    | "CA" => match rest with
        | a :: b :: c :: r0 => match a.toNat?, b.toNat?, c.toNat? with
          | some a, some b, some c => match parseCert21 fuel r0 with
            | some (x, r1) => (parseCert21 fuel r1).map (fun (y, r2) => (.cCheckedAdd a b c x y, r2))
            | none => none
          | _, _, _ => none
        | _ => none
    | "CD" => match rest with
        | a :: b :: r0 => match a.toNat?, b.toNat? with
          | some a, some b => match parseCert21 fuel r0 with
            | some (x, r1) => (parseCert21 fuel r1).map (fun (y, r2) => (.cCheckedSub a b x y, r2))
            | none => none
          | _, _ => none
        | _ => none
    | "CM" => match rest with
        | a :: b :: r0 => match a.toNat?, b.toNat? with
          | some a, some b => match parseCert21 fuel r0 with
            | some (x, r1) => (parseCert21 fuel r1).map (fun (y, r2) => (.cCheckedMul a b x y, r2))
            | none => none
          | _, _ => none
        | _ => none
    | "CF" => match rest with | v :: r => v.toNat?.map (fun v => (.cConstFold v, r)) | _ => none
    | "CT" => some (.cConstTrap, rest)
    | "AZR" => one .cAddZeroRight
    | "AZL" => one .cAddZeroLeft
    | "SZ" => one .cSubZero
    | "MOR" => one .cMulOneRight
    | "MOL" => one .cMulOneLeft
    | "ICT" => one .cIfConstTrue
    | "ICF" => one .cIfConstFalse
    | "DN" => one .cDoubleNot
    | "ITV" => one .cIfTrueVar
    | _ => none

private def parseCertStr21 (s : String) : Option OneCheckerWasm.WasmCheckerV21.Cert :=
  let toks := s.splitOn " " |>.filter (fun x => !x.isEmpty)
  match parseCert21 (toks.length + 1) toks with | some (c, []) => some c | _ => none

-- Structural translation V21 -> V22 (same constructors; V22 adds forLoop / block / loop / br)
private def ty22 : OneCheckerWasm.WasmCheckerV21.SrcType → OneCheckerWasm.WasmCheckerV22.SrcType
  | .u32 => .u32 | .bool => .bool

private def op22 : OneCheckerWasm.WasmCheckerV21.BinOp → OneCheckerWasm.WasmCheckerV22.BinOp
  | .checkedAdd => .checkedAdd | .checkedSub => .checkedSub | .checkedMul => .checkedMul
  | .checkedDiv => .checkedDiv | .checkedRem => .checkedRem
  | .eqU32 => .eqU32 | .neU32 => .neU32 | .ltU32 => .ltU32 | .gtU32 => .gtU32
  | .leU32 => .leU32 | .geU32 => .geU32 | .andBool => .andBool | .orBool => .orBool

private def expr22 : OneCheckerWasm.WasmCheckerV21.SrcExpr → OneCheckerWasm.WasmCheckerV22.SrcExpr
  | .constU32 n => .constU32 n
  | .constBool b => .constBool b
  | .var i => .var i
  | .letE a b => .letE (expr22 a) (expr22 b)
  | .ifE a b c => .ifE (expr22 a) (expr22 b) (expr22 c)
  | .notE a => .notE (expr22 a)
  | .binE o a b => .binE (op22 o) (expr22 a) (expr22 b)
  | .memLen => .memLen
  | .loadByte a => .loadByte (expr22 a)

private def func22 (f : OneCheckerWasm.WasmCheckerV21.SrcFunc) : OneCheckerWasm.WasmCheckerV22.SrcFunc :=
  { paramTypes := f.paramTypes.map ty22, retType := ty22 f.retType, body := expr22 f.body }

private def cert22 : OneCheckerWasm.WasmCheckerV21.Cert → OneCheckerWasm.WasmCheckerV22.Cert
  | .cConstU32 => .cConstU32
  | .cConstBool => .cConstBool
  | .cVar => .cVar
  | .cLet a b => .cLet (cert22 a) (cert22 b)
  | .cIf a b c => .cIf (cert22 a) (cert22 b) (cert22 c)
  | .cNot a => .cNot (cert22 a)
  | .cSimpleBin a b => .cSimpleBin (cert22 a) (cert22 b)
  | .cCheckedAdd t1 t2 t3 a b => .cCheckedAdd t1 t2 t3 (cert22 a) (cert22 b)
  | .cCheckedSub t1 t2 a b => .cCheckedSub t1 t2 (cert22 a) (cert22 b)
  | .cCheckedMul t1 t2 a b => .cCheckedMul t1 t2 (cert22 a) (cert22 b)
  | .cConstFold v => .cConstFold v
  | .cConstTrap => .cConstTrap
  | .cAddZeroRight a => .cAddZeroRight (cert22 a)
  | .cAddZeroLeft a => .cAddZeroLeft (cert22 a)
  | .cSubZero a => .cSubZero (cert22 a)
  | .cMulOneRight a => .cMulOneRight (cert22 a)
  | .cMulOneLeft a => .cMulOneLeft (cert22 a)
  | .cIfConstTrue a => .cIfConstTrue (cert22 a)
  | .cIfConstFalse a => .cIfConstFalse (cert22 a)
  | .cDoubleNot a => .cDoubleNot (cert22 a)
  | .cIfTrueVar a => .cIfTrueVar (cert22 a)
  | .cMemLen => .cMemLen
  | .cLoadByte t a => .cLoadByte t (cert22 a)

private def verdict21 (fn : OneCheckerWasm.WasmCheckerV21.SrcFunc) (bs : List Nat) (c : OneCheckerWasm.WasmCheckerV21.Cert) : Bool :=
  match OneCheckerWasm.WasmCheckerV21.decodeModule bs with
  | some m => OneCheckerWasm.WasmCheckerV21.checkModule fn m c
  | none => false

private def verdict22 (fn : OneCheckerWasm.WasmCheckerV21.SrcFunc) (bs : List Nat) (c : OneCheckerWasm.WasmCheckerV21.Cert) : Bool :=
  match OneCheckerWasm.WasmCheckerV22.decodeModule bs with
  | some m => OneCheckerWasm.WasmCheckerV22.checkModule (func22 fn) m (cert22 c)
  | none => false

private def runFile (label path : String) (expectCol : Bool) : IO Unit := do
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.filter (fun s => !s.isEmpty)
  let mut total := 0
  let mut bothAccept := 0
  let mut bothReject := 0
  let mut v22AcceptV21Reject := 0
  let mut v22RejectV21Accept := 0
  let mut parseErrors := 0
  let mut v21Accept := 0
  let mut v21Reject := 0
  let mut expectMismatch21 := 0
  for line in lines do
    total := total + 1
    let cols := line.splitOn "\t"
    if cols.length < 3 then parseErrors := parseErrors + 1
    else
      match parseFunc21 cols[0]!, parseCertStr21 cols[1]!, parseHexBytes cols[2]! with
      | some fn, some c, some bs =>
        let a := verdict21 fn bs c
        let b := verdict22 fn bs c
        if a then v21Accept := v21Accept + 1 else v21Reject := v21Reject + 1
        if a && b then bothAccept := bothAccept + 1
        else if !a && !b then bothReject := bothReject + 1
        else if b then
          v22AcceptV21Reject := v22AcceptV21Reject + 1
          if v22AcceptV21Reject ≤ 5 then IO.println s!"{label} V22_ACCEPT_V21_REJECT: {cols[0]!}"
        else
          v22RejectV21Accept := v22RejectV21Accept + 1
          if v22RejectV21Accept ≤ 5 then IO.println s!"{label} V22_REJECT_V21_ACCEPT: {cols[0]!}"
        if expectCol && cols.length ≥ 4 then
          if (cols[3]! == "1") != a then expectMismatch21 := expectMismatch21 + 1
      | _, _, _ => parseErrors := parseErrors + 1
  IO.println s!"{label}: total={total} v21Accept={v21Accept} v21Reject={v21Reject} bothAccept={bothAccept} bothReject={bothReject} v22AcceptV21Reject={v22AcceptV21Reject} v22RejectV21Accept={v22RejectV21Accept} parseErrors={parseErrors} v21VsExpectedLabelMismatch={expectMismatch21}"

def main : IO Unit := do
  runFile "EQUIV_V21_RANDOM_10K" ((← oracleDir) ++ "/v21_random_10k.txt") false
  runFile "EQUIV_V21_OOB_1K" ((← oracleDir) ++ "/v21_oob_traps_1k.txt") false
  runFile "EQUIV_V21_SECURITY_10K" ((← oracleDir) ++ "/v21_security_10k.txt") true
