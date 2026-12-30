import LexLeanSlice.SurfaceLower

open LexLeanSlice.SurfaceLower

def tomlStr2 (line : String) (key : String) : Option String :=
  let l := line.trim
  if l.startsWith (key ++ " ") || l.startsWith (key ++ "=") then
    match l.splitOn "\"" with
    | _ :: v :: _ => some v
    | _ => none
  else none

def tomlList (line : String) (key : String) : List String :=
  let l := line.trim
  if l.startsWith (key ++ " ") || l.startsWith (key ++ "=") then
    (l.splitOn (String.singleton (Char.ofNat 34))).zipIdx.filter (fun (_, i) => i % 2 == 1) |>.map (fun (s, _) => s)
  else []

partial def listLexModules (root : System.FilePath) (rel : String) : IO (List String) := do
  let dir := root / rel
  if !(← dir.pathExists) then return []
  let mut out : List String := []
  let mut stack : List (System.FilePath × String) := [(dir, "")]
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | (d, pre) :: rest =>
      stack := rest
      for e in (← d.readDir) do
        let p := e.path
        if ← p.isDir then
          stack := (p, pre ++ e.fileName ++ ".") :: stack
        else if e.fileName.endsWith ".lex.tex" then
          let base := (e.fileName.dropEnd 8).toString
          out := (pre ++ base) :: out
  return out

def findUp (start : System.FilePath) (name : String) (limit : Nat) : IO (Option System.FilePath) := do
  let mut dir : Option System.FilePath := some start
  for _ in [0:limit] do
    match dir with
    | none => return none
    | some d =>
      if ← (d / name).pathExists then return some d
      dir := d.parent
  return none

def projectModulesText (srcPath : String) : IO ByteArray := do
  let some parent := (System.FilePath.mk srcPath).parent | return ByteArray.empty
  let some root := (← findUp parent "lexlean.toml" 12) | return ByteArray.empty
  let cfg ← IO.FS.readFile (root / "lexlean.toml")
  let mut roots : List String := []
  let mut pkgs : List (String × String) := []
  let mut inSrc := false
  let mut pkg := ""
  let mut kind := ""
  let mut path := ""
  for l in cfg.splitOn "\n" do
    let t := l.trim
    if roots.isEmpty then
      let rl := tomlList t "source_roots"
      if !rl.isEmpty then roots := rl
    if t.startsWith "[[" then
      if inSrc && kind == "path" then pkgs := pkgs ++ [(pkg, path)]
      inSrc := t == "[[source_package]]"
      pkg := ""; kind := ""; path := ""
    else if inSrc then
      if let some v := tomlStr2 t "package" then pkg := v
      if let some v := tomlStr2 t "kind" then kind := v
      if let some v := tomlStr2 t "path" then path := v
  if inSrc && kind == "path" then pkgs := pkgs ++ [(pkg, path)]
  if roots.isEmpty then roots := ["src"]
  let mut out := ""
  for r in roots do
    for m in (← listLexModules root r) do
      out := out ++ "O " ++ m ++ "\n"
  if !pkgs.isEmpty then
    let wsRoot ← findUp (root.parent.getD root) "lexlean-workspace.toml" 12
    for (_, pth) in pkgs do
      let mut cands : List System.FilePath := [root / pth]
      if let some w := wsRoot then cands := cands ++ [w / pth]
      let mut found : Option System.FilePath := none
      for c in cands do
        if found.isNone then
          if ← (c / "lexlean.toml").pathExists then found := some c
      if let some pd := found then
        let pc ← IO.FS.readFile (pd / "lexlean.toml")
        let mut pfx := ""
        let mut proots : List String := []
        for l in pc.splitOn "\n" do
          if let some v := tomlStr2 l "module_prefix" then pfx := v
          let rl := tomlList l "source_roots"
          if !rl.isEmpty then proots := rl
        if proots.isEmpty then proots := ["src"]
        if pfx != "" then
          for r in proots do
            for m in (← listLexModules pd r) do
              out := out ++ "E " ++ pfx ++ "." ++ m ++ "\n"
  return out.toUTF8


def tomlStr (line : String) (key : String) : Option String :=
  let l := line.trim
  if l.startsWith (key ++ " ") || l.startsWith (key ++ "=") then
    match l.splitOn "\"" with
    | _ :: v :: _ => some v
    | _ => none
  else none

def phraseCategories : List String :=
  ["label-word", "type-noun", "term-constant", "function", "noun-function", "binary-noun-function", "infix-function"]

def readGlossary (dir : System.FilePath) (pkg : String) : IO String := do
  let lexPath := dir / "lexicon.toml"
  if !(← lexPath.pathExists) then return ""
  let lex ← IO.FS.readFile lexPath
  let mut name := ""
  let mut ver := ""
  for l in lex.splitOn "\n" do
    if let some v := tomlStr l "package" then name := v
    if let some v := tomlStr l "version" then ver := v
  if name != pkg then return ""
  let mut out := "P " ++ name ++ "@" ++ ver ++ "\n"
  let entries := dir / "entries"
  if ← entries.pathExists then
    let ds ← entries.readDir
    let mut files := ds.toList.map (fun d => d.path)
    files := files.mergeSort (fun a b => a.toString < b.toString)
    for f in files do
      if f.extension == some "toml" then
        let txt ← IO.FS.readFile f
        let mut cat := ""
        for l in txt.splitOn "\n" do
          if let some v := tomlStr l "category" then cat := v
          if let some v := tomlStr l "surface" then
            if phraseCategories.contains cat then
              out := out ++ "S " ++ v ++ "\n"
  return out

def projectGlossaryBlob (srcPath : String) : IO ByteArray := do
  let mut dir := (System.FilePath.mk srcPath).parent
  let mut found : Option System.FilePath := none
  for _ in [0:12] do
    match dir with
    | none => pure ()
    | some d =>
      if found.isNone then
        if ← (d / "lexlean.toml").pathExists then found := some d
        dir := d.parent
  match found with
  | none => return ByteArray.empty
  | some root => do
    let cfg ← IO.FS.readFile (root / "lexlean.toml")
    let mut out := ""
    let mut inLex := false
    let mut pkg := ""
    let mut kind := ""
    let mut path := ""
    let flush := fun (out pkg kind path : String) => (out, pkg, kind, path)
    let _ := flush
    let lines := cfg.splitOn "\n"
    let mut blocks : Array (String × String × String) := #[]
    for l in lines do
      let t := l.trim
      if t.startsWith "[[" then
        if inLex && kind == "path" then blocks := blocks.push (pkg, kind, path)
        inLex := t == "[[lexicon_source]]"
        pkg := ""; kind := ""; path := ""
      else if inLex then
        if let some v := tomlStr t "package" then pkg := v
        if let some v := tomlStr t "kind" then kind := v
        if let some v := tomlStr t "path" then path := v
    if inLex && kind == "path" then blocks := blocks.push (pkg, kind, path)
    for (p, _, pth) in blocks do
      out := out ++ (← readGlossary (root / pth) p)
    let s := out
    return s.toUTF8
  return ByteArray.empty

def declaredList (blob : ByteArray) : ByteArray :=
  let txt := (String.fromUTF8? blob).getD ""
  let ls := txt.splitOn "
" |>.filter (fun l => l.startsWith "P ") |>.map (fun l => (l.drop 2).toString)
  (String.intercalate "
" ls ++ "
").toUTF8

def main (args : List String) : IO UInt32 := do
  match args with
  | [srcPath, modName, pfx, outPath, modsArg] =>
    let srcBytes ← IO.FS.readBinFile srcPath
    let blob ← projectGlossaryBlob srcPath
    let decl := declaredList blob
    let mods ← if modsArg == "--project" then projectModulesText srcPath else if modsArg == "--none" then pure ByteArray.empty else IO.FS.readBinFile modsArg
    match compileSurfaceToLeanWithGlossary ("src/" ++ modName ++ ".lex.tex").toUTF8 srcBytes modName.toUTF8 pfx.toUTF8 2000000 1024 blob decl mods with
    | .ok out => IO.FS.writeBinFile outPath out; IO.println s!"OK {out.size}"; return 0
    | .error msg => IO.eprintln s!"ERR {(String.fromUTF8? msg).getD "<non-utf8>"}"; return 1
  | _ => IO.eprintln "usage"; return 2
