import OneCheckerWasm.WasmCheckerV23
open OneCheckerWasm.WasmCheckerV23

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
      | "CALL" => match rest with
        | k :: r0 => match k.toNat? with
          | some k => (parseExprAux fuel r0).map (fun (a, r1) => (SrcExpr.call k a, r1))
          | none => none
        | _ => none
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
      | "CC" => match rest with
        | k :: r0 => match k.toNat? with
          | some k => (parseCertAux fuel r0).map (fun (a, r1) => (Cert.cCall k a, r1))
          | none => none
        | _ => none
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

private def splitBar (s : String) : List String :=
  if s.trim.isEmpty then [] else s.splitOn " | "

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

private def parseHexBytes (s : String) : Option (List Nat) :=
  let rec go : List Char → List Nat → Option (List Nat)
    | [], acc => some acc.reverse
    | c1 :: c2 :: rest, acc => match hexVal c1, hexVal c2 with
      | some h1, some h2 => go rest ((h1 * 16 + h2) :: acc)
      | _, _ => none
    | _, _ => none
  go s.toList []

def main (args : List String) : IO Unit := do
  let path := args.head!
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.filter (fun s => !s.isEmpty)
  let mut total := 0
  let mut accepted := 0
  let mut falseRejects := 0
  let mut falseAccepts := 0
  let mut rejectedOk := 0
  let mut evalMismatch := 0
  let mut parseErrors := 0
  let mut decodeFail := 0
  for line in lines do
    total := total + 1
    match line.splitOn "\t" with
    | cols => match (match cols with
      | [hs, hc, es, ec, hex, argsStr, expect] => some (hs, hc, es, ec, hex, argsStr, expect, ([] : List Nat))
      | [hs, hc, es, ec, hex, argsStr, expect, memHex] => (parseHexBytes memHex).map (fun m => (hs, hc, es, ec, hex, argsStr, expect, m))
      | _ => none) with
    | none => parseErrors := parseErrors + 1
    | some (hs, hc, es, ec, hex, argsStr, expect, mem) =>
      let helpers := (splitBar hs).mapM parseFunc
      let hcerts := (splitBar hc).mapM parseCert
      match helpers, hcerts, parseFunc es, parseCert ec, parseHexBytes hex with
      | some hs, some hc, some ef, some ec, some bs =>
        let src : SrcModule := { helpers := hs, entry := ef }
        let ok := match decodeModule bs with
          | some m => checkProgram src m hc ec
          | none => false
        if (decodeModule bs).isNone then decodeFail := decodeFail + 1
        if expect == "REJECT" then
          if ok then falseAccepts := falseAccepts + 1 else rejectedOk := rejectedOk + 1
        else
          if ok then accepted := accepted + 1 else falseRejects := falseRejects + 1
          let funcs := hs ++ [ef]
          let argv := if argsStr.isEmpty then [] else argsStr.splitOn "," |>.filterMap String.toNat? |>.map Val.u32
          let out := evalCallFuel 100000 funcs mem argv ef.body
          let got := match out with
            | Outcome.val (Val.u32 n) => s!"V:{n}"
            | Outcome.val (Val.b b) => s!"B:{b}"
            | Outcome.trap => "T"
            | Outcome.stuck => "S"
          if got != expect then evalMismatch := evalMismatch + 1
      | _, _, _, _, _ => parseErrors := parseErrors + 1
  IO.println s!"{path}: total={total} accepted={accepted} falseRejects={falseRejects} rejectedOk={rejectedOk} falseAccepts={falseAccepts} evalMismatch={evalMismatch} decodeFail={decodeFail} parseErrors={parseErrors}"
