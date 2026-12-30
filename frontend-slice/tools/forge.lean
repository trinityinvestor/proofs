import LexLeanSlice.SurfaceLower
open LexLeanSlice.SurfaceLower
def show1 (label : String) (r : Except ByteArray ByteArray) : IO Unit := do
  match r with
  | .ok out => IO.println s!"{label}: ACCEPTED ({out.size} B)"
  | .error e => IO.println s!"{label}: REFUSED {(String.fromUTF8? e).getD "<non-utf8>"}"
def main (args : List String) : IO UInt32 := do
  let regDir : System.FilePath := args.headD "tools/regressions"
  let src ← IO.FS.readBinFile (regDir / "unknown_pkg.lex.tex")
  let forged := "P unknown.pkg@1.0.0\n".toUTF8
  show1 "forged blob, declared list empty" (compileSurfaceToLeanWithGlossary "src/Main.lex.tex".toUTF8 src "Main".toUTF8 "LexLeanExample".toUTF8 2000000 1024 forged ByteArray.empty ByteArray.empty)
  show1 "forged blob, declared list names unknown.pkg@1.0.0" (compileSurfaceToLeanWithGlossary "src/Main.lex.tex".toUTF8 src "Main".toUTF8 "LexLeanExample".toUTF8 2000000 1024 forged "unknown.pkg@1.0.0\n".toUTF8 ByteArray.empty)
  show1 "no blob, declared list empty" (compileSurfaceToLeanWithGlossary "src/Main.lex.tex".toUTF8 src "Main".toUTF8 "LexLeanExample".toUTF8 2000000 1024 ByteArray.empty ByteArray.empty ByteArray.empty)
  let ok ← IO.FS.readBinFile (regDir / "valid_control.lex.tex")
  show1 "valid control, empty blob and declared" (compileSurfaceToLeanWithGlossary "src/Main.lex.tex".toUTF8 ok "Main".toUTF8 "LexLeanExample".toUTF8 2000000 1024 ByteArray.empty ByteArray.empty ByteArray.empty)
  return 0
