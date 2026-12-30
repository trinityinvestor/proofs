-- WasmCheckerV22GenRunner.lean
-- Native runner for the LexLean-generated Step 2.2 proved checker (OneCheckerWasm.WasmCheckerV22).
-- Runs decodeModule + checkModule + evalFuncFull on:
--   1. <WASM_ORACLE_DIR>/v22_random_10k.txt (10,000 random valid bounded-loop + byte-array programs)
--   2. <WASM_ORACLE_DIR>/v22_oob_fuel_1k.txt (500 OOB-in-loop traps + 500 fuel-boundary cases)
--   3. <WASM_ORACLE_DIR>/v22_security_10k.txt (5,000 valid + 5,000 unsafe/altered loop & bounds-check attacks)

import OneCheckerWasm.WasmCheckerV22

/-- Folder with the test files written by the Node.js generators. Set WASM_ORACLE_DIR to choose it. -/
def oracleDir : IO String := do
  return (← IO.getEnv "WASM_ORACLE_DIR").getD "wasm-oracle"


open OneCheckerWasm.WasmCheckerV22

private def valToI32 (v : Val) : Nat :=
  match v with
  | Val.u32 n => n % u32Limit
  | Val.b true => 1
  | Val.b false => 0

private def evalLoop (fuel acc : Nat) (condFn stepFn : Nat → Outcome) : Outcome :=
  match fuel with
  | 0 => Outcome.val (Val.u32 acc)
  | f + 1 =>
      match condFn acc with
      | Outcome.val (Val.b false) => Outcome.val (Val.u32 acc)
      | Outcome.val (Val.b true) =>
          match stepFn acc with
          | Outcome.val (Val.u32 nextAcc) => evalLoop f nextAcc condFn stepFn
          | Outcome.trap => Outcome.trap
          | _ => Outcome.stuck
      | Outcome.trap => Outcome.trap
      | _ => Outcome.stuck

private def evalExprFull (mem : List Nat) : List Val → SrcExpr → Outcome
  | _, SrcExpr.constU32 n => if n < u32Limit then Outcome.val (Val.u32 n) else Outcome.trap
  | _, SrcExpr.constBool b => Outcome.val (Val.b b)
  | env, SrcExpr.var idx => match env[idx]? with | some v => Outcome.val v | none => Outcome.stuck
  | env, SrcExpr.letE rhs body =>
      match evalExprFull mem env rhs with
      | Outcome.val v => evalExprFull mem (env ++ [v]) body
      | Outcome.trap => Outcome.trap
      | Outcome.stuck => Outcome.stuck
  | env, SrcExpr.ifE c t e =>
      match evalExprFull mem env c with
      | Outcome.val (Val.b true) => evalExprFull mem env t
      | Outcome.val (Val.b false) => evalExprFull mem env e
      | Outcome.trap => Outcome.trap
      | _ => Outcome.stuck
  | env, SrcExpr.notE s =>
      match evalExprFull mem env s with
      | Outcome.val (Val.b b) => Outcome.val (Val.b (!b))
      | Outcome.trap => Outcome.trap
      | _ => Outcome.stuck
  | env, SrcExpr.binE op l r =>
      match evalExprFull mem env l with
      | Outcome.val v1 =>
          match evalExprFull mem env r with
          | Outcome.val v2 => evalBinOp op v1 v2
          | Outcome.trap => Outcome.trap
          | Outcome.stuck => Outcome.stuck
      | Outcome.trap => Outcome.trap
      | Outcome.stuck => Outcome.stuck
  | _, SrcExpr.memLen => if mem.length < u32Limit then Outcome.val (Val.u32 mem.length) else Outcome.trap
  | env, SrcExpr.loadByte idxE =>
      match evalExprFull mem env idxE with
      | Outcome.val (Val.u32 idx) =>
          match mem[idx]? with
          | some b => if b < 256 then Outcome.val (Val.u32 b) else Outcome.stuck
          | none => Outcome.trap
      | Outcome.trap => Outcome.trap
      | _ => Outcome.stuck
  | env, SrcExpr.forLoop initE fuelE condE stepE =>
      match evalExprFull mem env initE with
      | Outcome.val (Val.u32 acc0) =>
          match evalExprFull mem env fuelE with
          | Outcome.val (Val.u32 fuel0) =>
              evalLoop fuel0 acc0
                (fun a => evalExprFull mem (env ++ [Val.u32 a]) condE)
                (fun a => evalExprFull mem (env ++ [Val.u32 a]) stepE)
          | Outcome.trap => Outcome.trap
          | _ => Outcome.stuck
      | Outcome.trap => Outcome.trap
      | _ => Outcome.stuck

private def evalFuncFull (f : SrcFunc) (mem : List Nat) (args : List Val) : Outcome :=
  evalExprFull mem args f.body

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
      | "U" => match rest with | nStr :: r => nStr.toNat?.map (fun n => (SrcExpr.constU32 n, r)) | _ => none
      | "B" => match rest with | "1" :: r => some (SrcExpr.constBool true, r) | "0" :: r => some (SrcExpr.constBool false, r) | _ => none
      | "V" => match rest with | iStr :: r => iStr.toNat?.map (fun i => (SrcExpr.var i, r)) | _ => none
      | "ML" => some (SrcExpr.memLen, rest)
      | "LB" => (parseExprAux fuel rest).map (fun (idx, r1) => (SrcExpr.loadByte idx, r1))
      | "FL" =>
          match parseExprAux fuel rest with
          | some (eInit, r1) =>
              match parseExprAux fuel r1 with
              | some (eFuel, r2) =>
                  match parseExprAux fuel r2 with
                  | some (eCond, r3) =>
                      (parseExprAux fuel r3).map (fun (eStep, r4) => (SrcExpr.forLoop eInit eFuel eCond eStep, r4))
                  | none => none
              | none => none
          | none => none
      | "L" =>
          match parseExprAux fuel rest with
          | some (rhs, r1) => (parseExprAux fuel r1).map (fun (body, r2) => (SrcExpr.letE rhs body, r2))
          | none => none
      | "I" =>
          match parseExprAux fuel rest with
          | some (c, r1) =>
              match parseExprAux fuel r1 with
              | some (t, r2) => (parseExprAux fuel r2).map (fun (e, r3) => (SrcExpr.ifE c t e, r3))
              | none => none
          | none => none
      | "N" => (parseExprAux fuel rest).map (fun (e, r1) => (SrcExpr.notE e, r1))
      | "O" =>
          match rest with
          | opStr :: r0 =>
              match parseBinOp opStr with
              | some op =>
                  match parseExprAux fuel r0 with
                  | some (l, r1) => (parseExprAux fuel r1).map (fun (r, r2) => (SrcExpr.binE op l r, r2))
                  | none => none
              | none => none
          | _ => none
      | _ => none

private def parseType (s : String) : Option SrcType :=
  match s with | "u" => some SrcType.u32 | "b" => some SrcType.bool | _ => none

private def parseFunc (s : String) : Option SrcFunc :=
  let toks := s.splitOn " " |>.filter (fun x => !x.isEmpty)
  match toks with
  | npStr :: rest =>
      match npStr.toNat? with
      | some np =>
          if rest.length < np + 2 then none
          else
            match (rest.take np).mapM parseType, rest.drop np with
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
      | "CML" => some (Cert.cMemLen, rest)
      | "CLB" =>
          match rest with
          | t1s :: r0 => match t1s.toNat? with | some t1 => (parseCertAux fuel r0).map (fun (c, r) => (Cert.cLoadByte t1 c, r)) | none => none
          | _ => none
      | "CFL" =>
          match rest with
          | tfs :: r0 =>
              match tfs.toNat? with
              | some tf =>
                  match parseCertAux fuel r0 with
                  | some (cI, r1) =>
                      match parseCertAux fuel r1 with
                      | some (cF, r2) =>
                          match parseCertAux fuel r2 with
                          | some (cC, r3) => (parseCertAux fuel r3).map (fun (cS, r4) => (Cert.cForLoop tf cI cF cC cS, r4))
                          | none => none
                      | none => none
                  | none => none
              | none => none
          | _ => none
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
      | "CF" => match rest with | vs :: r => vs.toNat?.map (fun v => (Cert.cConstFold v, r)) | _ => none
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
  match parseCertAux (toks.length + 1) toks with | some (c, []) => some c | _ => none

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

private def runEvalSuite (label : String) (path : String) : IO Unit := do
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.filter (fun s => !s.isEmpty)
  let mut total : Nat := 0
  let mut checkedOk : Nat := 0
  let mut falseRejects : Nat := 0
  let mut valMatched : Nat := 0
  let mut trapMatched : Nat := 0
  let mut evalErrors : Nat := 0
  let mut parseErrors : Nat := 0
  for line in lines do
    total := total + 1
    match line.splitOn "\t" with
    | [funcStr, certStr, hexStr, memHex, argsStr, actualStr] =>
        match parseFunc funcStr, parseCert certStr, parseHexBytes hexStr, parseHexBytes memHex with
        | some fn, some cert, some bs, some mem =>
            let ok := checkWasmBytes fn bs cert
            if ok then checkedOk := checkedOk + 1 else falseRejects := falseRejects + 1
            let args := if argsStr.isEmpty then [] else argsStr.splitOn "," |>.filterMap String.toNat? |>.map Val.u32
            match evalFuncFull fn mem args, actualStr with
            | Outcome.trap, "T" => trapMatched := trapMatched + 1
            | Outcome.val v, s =>
                if s.startsWith "V:" then
                  match (s.drop 2).toNat? with
                  | some n => if valToI32 v == n then valMatched := valMatched + 1 else evalErrors := evalErrors + 1
                  | none => evalErrors := evalErrors + 1
                else evalErrors := evalErrors + 1
            | _, _ => evalErrors := evalErrors + 1
        | _, _, _, _ => parseErrors := parseErrors + 1
    | _ => parseErrors := parseErrors + 1
  IO.println s!"{label}: total={total} accepted={checkedOk} falseRejects={falseRejects} valMatched={valMatched} trapMatched={trapMatched} evalErrors={evalErrors} parseErrors={parseErrors}"
  if falseRejects > 0 || evalErrors > 0 || parseErrors > 0 then
    throw (IO.userError s!"{label} failed: falseRejects={falseRejects} evalErrors={evalErrors} parseErrors={parseErrors}")

private def runSecuritySuite : IO Unit := do
  let content ← IO.FS.readFile ((← oracleDir) ++ "/v22_security_10k.txt")
  let lines := content.splitOn "\n" |>.filter (fun s => !s.isEmpty)
  let mut total : Nat := 0
  let mut agreedAccept : Nat := 0
  let mut agreedReject : Nat := 0
  let mut falseAccepts : Nat := 0
  let mut falseRejects : Nat := 0
  let mut parseErrors : Nat := 0
  for line in lines do
    total := total + 1
    match line.splitOn "\t" with
    | [funcStr, certStr, hexStr, expectStr, kind] =>
        match parseFunc funcStr, parseCert certStr, parseHexBytes hexStr with
        | some fn, some cert, some bs =>
            let leanOk := checkWasmBytes fn bs cert
            let expectOk := expectStr == "1"
            if leanOk && expectOk then agreedAccept := agreedAccept + 1
            else if !leanOk && !expectOk then agreedReject := agreedReject + 1
            else if leanOk && !expectOk then
              falseAccepts := falseAccepts + 1
              if falseAccepts <= 5 then IO.println s!"FALSE_ACCEPT #{falseAccepts} ({kind})"
            else
              falseRejects := falseRejects + 1
              if falseRejects <= 5 then IO.println s!"FALSE_REJECT #{falseRejects} ({kind})"
        | _, _, _ => parseErrors := parseErrors + 1
    | _ => parseErrors := parseErrors + 1
  IO.println s!"V22_SECURITY_10K: total={total} agreedAccept={agreedAccept} agreedReject={agreedReject} falseAccepts={falseAccepts} falseRejects={falseRejects} parseErrors={parseErrors}"
  if falseAccepts > 0 || falseRejects > 0 || parseErrors > 0 then
    throw (IO.userError s!"V22_SECURITY_10K failed: falseAccepts={falseAccepts} falseRejects={falseRejects} parseErrors={parseErrors}")

def main : IO Unit := do
  runEvalSuite "V22_RANDOM_10K" ((← oracleDir) ++ "/v22_random_10k.txt")
  runEvalSuite "V22_OOB_FUEL_1K" ((← oracleDir) ++ "/v22_oob_fuel_1k.txt")
  runSecuritySuite
  IO.println "V22GEN_PROVED_CHECKER_ALL_PASS"
