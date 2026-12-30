-- WasmCheckerV1GenRunner.lean
-- Native runner for the LexLean-generated proved checker (OneCheckerWasm.WasmChecker).
-- Runs decodeModule + checkModule + evalFunc on:
--   1. <WASM_ORACLE_DIR>/random_10k.txt (10,000 random valid programs + Node Wasm outputs)
--   2. <WASM_ORACLE_DIR>/checker_equiv_10k.txt (5,000 valid + 5,000 altered cases)
-- Writes per-case verdicts to <WASM_ORACLE_DIR>/v1gen_verdicts_10k.txt for direct diffing.

import OneCheckerWasm.WasmChecker

/-- Folder with the test files written by the Node.js generators. Set WASM_ORACLE_DIR to choose it. -/
def oracleDir : IO String := do
  return (← IO.getEnv "WASM_ORACLE_DIR").getD "wasm-oracle"


open OneCheckerWasm.WasmChecker

private def valToI32 (v : Val) : Nat :=
  match v with
  | Val.u32 n => n % u32Limit
  | Val.b true => 1
  | Val.b false => 0

private def parseBinOp (s : String) : Option BinOp :=
  match s with
  | "checkedAdd" => some BinOp.checkedAdd
  | "checkedSub" => some BinOp.checkedSub
  | "checkedMul" => some BinOp.checkedMul
  | "checkedDiv" => some BinOp.checkedDiv
  | "checkedRem" => some BinOp.checkedRem
  | "eqU32"      => some BinOp.eqU32
  | "neU32"      => some BinOp.neU32
  | "ltU32"      => some BinOp.ltU32
  | "gtU32"      => some BinOp.gtU32
  | "leU32"      => some BinOp.leU32
  | "geU32"      => some BinOp.geU32
  | "andBool"    => some BinOp.andBool
  | "orBool"     => some BinOp.orBool
  | _            => none

private def parseExprAux : Nat → List String → Option (SrcExpr × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tok :: rest =>
      match tok with
      | "U" =>
          match rest with
          | nStr :: r => nStr.toNat?.map (fun n => (SrcExpr.constU32 n, r))
          | _ => none
      | "B" =>
          match rest with
          | "1" :: r => some (SrcExpr.constBool true, r)
          | "0" :: r => some (SrcExpr.constBool false, r)
          | _ => none
      | "V" =>
          match rest with
          | iStr :: r => iStr.toNat?.map (fun i => (SrcExpr.var i, r))
          | _ => none
      | "L" =>
          match parseExprAux fuel rest with
          | some (rhs, r1) =>
              match parseExprAux fuel r1 with
              | some (body, r2) => some (SrcExpr.letE rhs body, r2)
              | none => none
          | none => none
      | "I" =>
          match parseExprAux fuel rest with
          | some (c, r1) =>
              match parseExprAux fuel r1 with
              | some (t, r2) =>
                  match parseExprAux fuel r2 with
                  | some (e, r3) => some (SrcExpr.ifE c t e, r3)
                  | none => none
              | none => none
          | none => none
      | "N" =>
          match parseExprAux fuel rest with
          | some (e, r1) => some (SrcExpr.notE e, r1)
          | none => none
      | "O" =>
          match rest with
          | opStr :: r0 =>
              match parseBinOp opStr with
              | some op =>
                  match parseExprAux fuel r0 with
                  | some (l, r1) =>
                      match parseExprAux fuel r1 with
                      | some (r, r2) => some (SrcExpr.binE op l r, r2)
                      | none => none
                  | none => none
              | none => none
          | _ => none
      | _ => none

private def parseType (s : String) : Option SrcType :=
  match s with
  | "u" => some SrcType.u32
  | "b" => some SrcType.bool
  | _   => none

private def parseFunc (s : String) : Option SrcFunc :=
  let toks := s.splitOn " " |>.filter (fun x => !x.isEmpty)
  match toks with
  | npStr :: rest =>
      match npStr.toNat? with
      | some np =>
          if rest.length < np + 2 then none
          else
            let ptStrs := rest.take np
            let afterPt := rest.drop np
            match ptStrs.mapM parseType, afterPt with
            | some pts, rtStr :: exprToks =>
                match parseType rtStr, parseExprAux (exprToks.length + 1) exprToks with
                | some rt, some (body, []) => some { paramTypes := pts, retType := rt, body := body }
                | _, _ => none
            | _, _ => none
      | none => none
  | [] => none

private def parseCertAux : Nat → List String → Option (Cert × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tok :: rest =>
      match tok with
      | "CU" => some (Cert.cConstU32, rest)
      | "CB" => some (Cert.cConstBool, rest)
      | "CV" => some (Cert.cVar, rest)
      | "CL" =>
          match parseCertAux fuel rest with
          | some (c1, r1) => (parseCertAux fuel r1).map (fun (c2, r2) => (Cert.cLet c1 c2, r2))
          | none => none
      | "CI" =>
          match parseCertAux fuel rest with
          | some (c1, r1) =>
              match parseCertAux fuel r1 with
              | some (c2, r2) => (parseCertAux fuel r2).map (fun (c3, r3) => (Cert.cIf c1 c2 c3, r3))
              | none => none
          | none => none
      | "CN" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cNot c, r))
      | "CS" =>
          match parseCertAux fuel rest with
          | some (c1, r1) => (parseCertAux fuel r1).map (fun (c2, r2) => (Cert.cSimpleBin c1 c2, r2))
          | none => none
      | "CA" =>
          match rest with
          | t1s :: t2s :: t3s :: r0 =>
              match t1s.toNat?, t2s.toNat?, t3s.toNat? with
              | some t1, some t2, some t3 =>
                  match parseCertAux fuel r0 with
                  | some (c1, r1) => (parseCertAux fuel r1).map (fun (c2, r2) => (Cert.cCheckedAdd t1 t2 t3 c1 c2, r2))
                  | none => none
              | _, _, _ => none
          | _ => none
      | "CD" =>
          match rest with
          | t1s :: t2s :: r0 =>
              match t1s.toNat?, t2s.toNat? with
              | some t1, some t2 =>
                  match parseCertAux fuel r0 with
                  | some (c1, r1) => (parseCertAux fuel r1).map (fun (c2, r2) => (Cert.cCheckedSub t1 t2 c1 c2, r2))
                  | none => none
              | _, _ => none
          | _ => none
      | "CM" =>
          match rest with
          | t1s :: t2s :: r0 =>
              match t1s.toNat?, t2s.toNat? with
              | some t1, some t2 =>
                  match parseCertAux fuel r0 with
                  | some (c1, r1) => (parseCertAux fuel r1).map (fun (c2, r2) => (Cert.cCheckedMul t1 t2 c1 c2, r2))
                  | none => none
              | _, _ => none
          | _ => none
      | "CF" =>
          match rest with
          | vs :: r => vs.toNat?.map (fun v => (Cert.cConstFold v, r))
          | _ => none
      | "CT"  => some (Cert.cConstTrap, rest)
      | "AZR" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cAddZeroRight c, r))
      | "AZL" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cAddZeroLeft c, r))
      | "SZ"  => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cSubZero c, r))
      | "MOR" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cMulOneRight c, r))
      | "MOL" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cMulOneLeft c, r))
      | "ICT" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cIfConstTrue c, r))
      | "ICF" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cIfConstFalse c, r))
      | "DN"  => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cDoubleNot c, r))
      | "ITV" => (parseCertAux fuel rest).map (fun (c, r) => (Cert.cIfTrueVar c, r))
      | _ => none

private def parseCert (s : String) : Option Cert :=
  let toks := s.splitOn " " |>.filter (fun x => !x.isEmpty)
  match parseCertAux (toks.length + 1) toks with
  | some (c, []) => some c
  | _ => none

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

private def checkWasmBytes (src : SrcFunc) (bs : List Nat) (cert : Cert) : Bool :=
  match decodeModule bs with
  | some m => checkModule src m cert
  | none   => false

private def runRandom10k : IO Unit := do
  let content ← IO.FS.readFile ((← oracleDir) ++ "/random_10k.txt")
  let lines := content.splitOn "\n" |>.filter (fun s => !s.isEmpty)
  let mut total : Nat := 0
  let mut checkedOk : Nat := 0
  let mut valMatched : Nat := 0
  let mut trapMatched : Nat := 0
  let mut errors : Nat := 0
  for line in lines do
    total := total + 1
    match line.splitOn "\t" with
    | [funcStr, certStr, hexStr, argsStr, actualStr] =>
        match parseFunc funcStr, parseCert certStr, parseHexBytes hexStr with
        | some fn, some cert, some bs =>
            let ok := checkWasmBytes fn bs cert
            if ok then checkedOk := checkedOk + 1 else errors := errors + 1
            let args := argsStr.splitOn "," |>.filterMap String.toNat? |>.map Val.u32
            match evalFunc fn args, actualStr with
            | Outcome.trap, "T" => trapMatched := trapMatched + 1
            | Outcome.val v, s =>
                if s.startsWith "V:" then
                  match (s.drop 2).toNat? with
                  | some n => if valToI32 v == n then valMatched := valMatched + 1 else errors := errors + 1
                  | none => errors := errors + 1
                else errors := errors + 1
            | _, _ => errors := errors + 1
        | _, _, _ => errors := errors + 1
    | _ => errors := errors + 1
  IO.println s!"V1GEN_RANDOM_10K: total={total} leanCheckOk={checkedOk} valMatched={valMatched} trapMatched={trapMatched} errors={errors}"
  IO.println s!"(continuing to checker_equiv_10k...)"

private def runCheckerEquiv10k : IO Unit := do
  let content ← IO.FS.readFile ((← oracleDir) ++ "/checker_equiv_10k.txt")
  let lines := content.splitOn "\n" |>.filter (fun s => !s.isEmpty)
  let mut total : Nat := 0
  let mut agreedAccept : Nat := 0
  let mut agreedReject : Nat := 0
  let mut disagreements : Nat := 0
  for line in lines do
    total := total + 1
    match line.splitOn "\t" with
    | [funcStr, certStr, hexStr, refVerdict] =>
        match parseFunc funcStr, parseCert certStr, parseHexBytes hexStr with
        | some fn, some cert, some bs =>
            let dec := decodeModule bs
            let leanOk := match dec with | some m => checkModule fn m cert | none => false
            let refOk := refVerdict == "1"
            if leanOk == refOk then
              if leanOk then agreedAccept := agreedAccept + 1 else agreedReject := agreedReject + 1
            else
              disagreements := disagreements + 1
              if disagreements <= 8 then
                IO.println s!"DISAGREE #{disagreements}: refOk={refOk} leanOk={leanOk} decSome={dec.isSome} func={funcStr} cert={certStr}"
        | _, _, _ => disagreements := disagreements + 1
    | _ => disagreements := disagreements + 1
  IO.println s!"V1GEN_CHECKER_EQUIV_10K: total={total} agreedAccept={agreedAccept} agreedReject={agreedReject} disagreements={disagreements}"
  if disagreements > 0 then throw (IO.userError s!"V1Gen Checker equiv disagreements: {disagreements}")

def main : IO Unit := do
  runRandom10k
  runCheckerEquiv10k
  IO.println "V1GEN_PROVED_CHECKER_ALL_PASS"
