import UniversalObject

open UniversalLink

private def byteArrayToList (bs : ByteArray) : List UInt8 :=
  Id.run do
    let mut acc : List UInt8 := []
    for i in [0:bs.size] do
      acc := bs.get! (bs.size - 1 - i) :: acc
    return acc

private def parseInt (s : String) : Option Int := s.toInt?

private def parseClause (s : String) : Option Clause := do
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty then return []
  let toks := trimmed.splitOn " " |>.filter (fun t => !t.isEmpty)
  let mut out : List Int := []
  for t in toks do
    match parseInt t with
    | none => failure
    | some n => out := out ++ [n]
  return out

private def parseCnf (txt : String) : Option Cnf := do
  let lines := txt.splitOn "\n" |>.map (fun l => l.trimAscii.toString) |>.filter (fun l => !l.isEmpty)
  let mut out : Cnf := []
  for l in lines do
    match parseClause l with
    | none => failure
    | some c => out := out ++ [c]
  return out

private def parseStep (s : String) : Option ResStep := do
  let toks := s.trimAscii.toString.splitOn " " |>.filter (fun t => !t.isEmpty)
  match toks with
  | [a, b, p] =>
    match a.toNat?, b.toNat?, p.toNat? with
    | some i, some j, some piv => some { i := i, j := j, pivot := piv }
    | _, _, _ => none
  | _ => none

private def parseProof (txt : String) : Option (List ResStep) := do
  let lines := txt.splitOn "\n" |>.map (fun l => l.trimAscii.toString) |>.filter (fun l => !l.isEmpty)
  let mut out : List ResStep := []
  for l in lines do
    match parseStep l with
    | none => failure
    | some st => out := out ++ [st]
  return out

/-- Native runner compiled directly from UniversalObject.lean.
    Modes:
      uor-lean-runner decode-batch <paths.txt>
        Decodes each uor/obj/1 file using proved UniversalLink.decode and re-encodes with proved UniversalLink.encode.
      uor-lean-runner cnf-unsat <cnf.txt> <proof.txt>
        Checks CNF UNSAT resolution proof using proved UniversalLink.checkResProof (theorem checkResProof_sound).
-/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["decode-batch", listPath] =>
    let txt ← IO.FS.readFile listPath
    let mut accepted : Nat := 0
    let mut refused : Nat := 0
    for line in txt.splitOn "\n" do
      let p := line.trimAscii.toString
      if p.isEmpty then continue
      let raw ← IO.FS.readBinFile p
      let bytes := byteArrayToList raw
      match decode bytes with
      | none => refused := refused + 1
      | some obj =>
        if encode obj == bytes then accepted := accepted + 1
        else refused := refused + 1
    IO.println s!"ACCEPTED={accepted} REFUSED={refused}"
    return 0
  | ["cnf-unsat", cnfPath, proofPath] =>
    let cnfTxt ← IO.FS.readFile cnfPath
    let proofTxt ← IO.FS.readFile proofPath
    match parseCnf cnfTxt, parseProof proofTxt with
    | some cnf, some steps =>
      if checkResProof cnf steps then
        IO.println "ACCEPTED"
        return 0
      else
        IO.println "REFUSED"
        return 1
    | _, _ =>
      IO.println "REFUSED"
      return 1
  | _ =>
    IO.println "usage: uor-lean-runner decode-batch <paths.txt> | cnf-unsat <cnf.txt> <proof.txt>"
    return 2
