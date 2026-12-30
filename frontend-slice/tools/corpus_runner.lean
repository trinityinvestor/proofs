import LexLeanSlice.SurfaceLower

open LexLeanSlice.SurfaceLower

def main (args : List String) : IO UInt32 := do
  let tsvPath := match args with | p :: _ => p | [] => "lexlean_corpus.tsv"
  let content ← IO.FS.readFile tsvPath
  let lines := content.splitOn "\n" |>.filter (fun l => !l.isEmpty)
  let mut matched : Nat := 0
  let mut refused : Nat := 0
  let mut wrong : Nat := 0
  let mut matchedList : Array String := #[]
  let mut wrongList : Array String := #[]
  let mut reasons : Std.HashMap String Nat := {}
  for line in lines do
    let cols := line.splitOn "\t"
    match cols with
    | [grp, proj, pfx, relPath, srcPath, expName, expLeanPath] =>
      let srcBytes ← IO.FS.readBinFile srcPath
      let expBytes ← IO.FS.readBinFile expLeanPath
      let res := compileSurfaceToLean relPath.toUTF8 srcBytes expName.toUTF8 pfx.toUTF8 2000000 1024
      match res with
      | .ok out =>
        if out == expBytes then
          matched := matched + 1
          matchedList := matchedList.push s!"{grp}/{proj}/{relPath} ({out.size} B)"
        else
          wrong := wrong + 1
          if wrongList.size < 20 then
            wrongList := wrongList.push s!"{grp}/{proj}/{relPath} (got={out.size} exp={expBytes.size})"
      | .error msg =>
        refused := refused + 1
        let reason := (String.fromUTF8? msg).getD "<non-utf8>"
        let prev := reasons.getD reason 0
        reasons := reasons.insert reason (prev + 1)
    | _ => pure ()
  IO.println s!"TOTAL={lines.length} MATCHED={matched} REFUSED={refused} WRONG={wrong}"
  IO.println "MATCHED_FILES:"
  for m in matchedList do
    IO.println s!"  + {m}"
  if wrong > 0 then
    IO.println s!"WRONG_SAMPLE (showing {wrongList.size} of {wrong}):"
    for w in wrongList do
      IO.println s!"  ! {w}"
  IO.println "REFUSED_REASONS:"
  for (k, v) in reasons.toList do
    IO.println s!"  [{v}] {k}"
  if wrong > 0 then return 1 else return 0
