import Lean
open Lean
def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
def loadParts (base : String) : IO (Array (Array ConstantInfo)) := do
  let b : System.FilePath := base
  let sv : System.FilePath := base ++ ".server"
  let pv : System.FilePath := base ++ ".private"
  let mut fs : Array System.FilePath := #[b]
  if ← sv.pathExists then fs := fs.push sv
  if ← pv.pathExists then fs := fs.push pv
  let ds ← readModuleDataParts fs
  return ds.map fun (d, _) => d.constants
def cmpArr (label : String) (ca cb : Array ConstantInfo) : IO Unit := do
  let mb := Std.HashMap.ofList (cb.toList.map fun c => (c.name, c))
  let ma := Std.HashMap.ofList (ca.toList.map fun c => (c.name, c))
  let mut same := 0
  let mut diffs : Array String := #[]
  let mut userSame := 0
  let mut userTotal := 0
  for c in ca do
    let isAux := (toString c.name).contains "._" || (toString c.name).endsWith "sizeOf_spec" || (toString c.name).contains ".inj" || (toString c.name).endsWith ".eq_def"
    match mb[c.name]? with
    | none => diffs := diffs.push ("ONLY_A " ++ toString c.name)
    | some d =>
      if c.type == d.type && c.value? (allowOpaque := true) == d.value? (allowOpaque := true) && kind c == kind d then same := same + 1
      else diffs := diffs.push ("DIFF " ++ toString c.name ++ " kindA=" ++ kind c ++ " kindB=" ++ kind d ++ " typeEq=" ++ toString (c.type == d.type) ++ " valueEq=" ++ toString (c.value? (allowOpaque := true) == d.value? (allowOpaque := true)) ++ " hasValueA=" ++ toString c.value?.isSome ++ " hasValueB=" ++ toString d.value?.isSome)
  let mut onlyB := 0
  for c in cb do
    if !ma.contains c.name then onlyB := onlyB + 1
  IO.println (label ++ ": constsA=" ++ toString ca.size ++ " constsB=" ++ toString cb.size ++ " identical=" ++ toString same ++ " notIdentical=" ++ toString diffs.size ++ " onlyB=" ++ toString onlyB)
  for d in diffs do IO.println ("  " ++ d)
def main (args : List String) : IO Unit := do
  let label := args[0]!
  let pa ← loadParts args[1]!
  let pb ← loadParts args[2]!
  cmpArr (label ++ " [exported part]") pa[0]! pb[0]!
  if pa.size == 3 && pb.size == 3 then
    cmpArr (label ++ " [server part]") pa[1]! pb[1]!
    cmpArr (label ++ " [private part]") pa[2]! pb[2]!
