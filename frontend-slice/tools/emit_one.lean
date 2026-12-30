import LexLeanSlice.SurfaceLower
open LexLeanSlice.SurfaceLower
def main (args : List String) : IO UInt32 := do
  match args with
  | [rel, srcPath, modName, pfx, outPath] =>
    let srcBytes ← IO.FS.readBinFile srcPath
    match compileSurfaceToLean rel.toUTF8 srcBytes modName.toUTF8 pfx.toUTF8 2000000 1024 with
    | .ok out => IO.FS.writeBinFile outPath out; IO.println s!"OK {out.size}"; return 0
    | .error msg => IO.eprintln s!"ERR {(String.fromUTF8? msg).getD "<non-utf8>"}"; return 1
  | _ => IO.eprintln "usage"; return 2
