module
import UniversalKernel.MmKernel
import Std.Data.HashMap

open UniversalKernel.MmKernel

namespace MmHost

/-- Read peak RSS (VmHWM) in KiB from /proc/self/status. -/
def readPeakRssKiB : IO Nat := do
  try
    let txt ← IO.FS.readFile "/proc/self/status"
    for line in txt.splitOn "\n" do
      if line.startsWith "VmHWM:" then
        let parts := (line.splitOn " ").filter (· ≠ "")
        if h : parts.length ≥ 2 then
          match parts[1].toNat? with
          | some n => return n
          | none => pure ()
    return 0
  catch _ =>
    return 0

/-- Split ASCII text into whitespace-separated tokens. -/
def splitWhitespace (s : String) : Array String := Id.run do
  let bytes := s.toUTF8
  let n := bytes.size
  let mut out : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    while i < n && (bytes[i]! == 32 || bytes[i]! == 9 || bytes[i]! == 10 || bytes[i]! == 12 || bytes[i]! == 13) do
      i := i + 1
    let start := i
    while i < n && !(bytes[i]! == 32 || bytes[i]! == 9 || bytes[i]! == 10 || bytes[i]! == 12 || bytes[i]! == 13) do
      i := i + 1
    if start < i then
      out := out.push (String.fromUTF8! (bytes.extract start i))
  return out

/-- Resolve includes ($[ ... $]) and strip comments ($( ... $)) per Metamath §4.1.2. -/
partial def loadTokensAux (path : System.FilePath) (included : Std.HashMap String Bool) :
    IO (Except String (Array String × Std.HashMap String Bool)) := do
  let key := path.toString
  if included.contains key then
    return .ok (#[], included)
  let included := included.insert key true
  let raw ← try
    IO.FS.readFile path
  catch e =>
    return .error s!"cannot read {key}: {e}"
  let toks := splitWhitespace raw
  let mut out : Array String := #[]
  let mut incMap := included
  let mut i : Nat := 0
  let mut inComment := false
  while i < toks.size do
    let t := toks[i]!
    if inComment then
      if t == "$)" then
        inComment := false
      else if t == "$(" then
        return .error "nested comment $("
      i := i + 1
    else if t == "$(" then
      inComment := true
      i := i + 1
    else if t == "$)" then
      return .error "unmatched $)"
    else if t == "$[" then
      if i + 2 ≥ toks.size || toks[i + 2]! != "$]" then
        return .error "malformed $[ include"
      let incName := toks[i + 1]!
      let dir := path.parent.getD (System.FilePath.mk ".")
      match ← loadTokensAux (dir / incName) incMap with
      | .error e => return .error e
      | .ok (subToks, incMap2) =>
        out := out ++ subToks
        incMap := incMap2
      i := i + 3
    else
      out := out.push t
      i := i + 1
  if inComment then
    return .error "unclosed comment $("
  return .ok (out, incMap)

structure Interner where
  symToId : Std.HashMap String Nat := {}
  nextSym : Nat := 1
  lblToId : Std.HashMap String Nat := {}
  idToLbl : Std.HashMap Nat String := {}
  nextLbl : Nat := 1

def Interner.internSym (st : Interner) (s : String) : Nat × Interner :=
  match st.symToId[s]? with
  | some id => (id, st)
  | none =>
    let id := st.nextSym
    (id, { st with symToId := st.symToId.insert s id, nextSym := id + 1 })

def Interner.internLbl (st : Interner) (s : String) : Nat × Interner :=
  if s == "?" then (0, st)
  else match st.lblToId[s]? with
  | some id => (id, st)
  | none =>
    let id := st.nextLbl
    (id, { st with
      lblToId := st.lblToId.insert s id
      idToLbl := st.idToLbl.insert id s
      nextLbl := id + 1 })

def Interner.internSyms (st : Interner) (arr : Array String) : List Nat × Interner := Id.run do
  let mut cur := st
  let mut rev : List Nat := []
  for s in arr do
    let (id, cur2) := cur.internSym s
    cur := cur2
    rev := id :: rev
  return (rev.reverse, cur)

def Interner.internLbls (st : Interner) (arr : Array String) : List Nat × Interner := Id.run do
  let mut cur := st
  let mut rev : List Nat := []
  for s in arr do
    let (id, cur2) := cur.internLbl s
    cur := cur2
    rev := id :: rev
  return (rev.reverse, cur)

def stringsToCodeBytes (arr : Array String) : List Nat := Id.run do
  let mut rev : List Nat := []
  for s in arr do
    let bs := s.toUTF8
    for j in [:bs.size] do
      rev := bs[j]!.toNat :: rev
  return rev.reverse

/-- Stream-parse tokens and feed each Stmt directly into UniversalKernel.MmKernel.stepStmt. -/
def runCheckDb (path : System.FilePath) (limit : Option Nat) (milestones : Bool) : IO (Except (Nat × Nat × String) (Nat × Nat)) := do
  let tStart ← IO.monoMsNow
  match ← loadTokensAux path {} with
  | .error e => return .error (99, 0, e)
  | .ok (toks, _) =>
    let mut intern : Interner := {}
    let mut db : DbState := initDbState
    let mut i : Nat := 0
    let mut thmCount : Nat := 0
    let mut axCount : Nat := 0
    let mut hitLimit := false
    while i < toks.size && !hitLimit do
      let t := toks[i]!
      let mut stmtOpt : Option Stmt := none
      let mut isThmLbl : Option String := none
      if t == "${" then
        stmtOpt := some Stmt.beginScope
        i := i + 1
      else if t == "$}" then
        stmtOpt := some Stmt.endScope
        i := i + 1
      else if t == "$c" || t == "$v" || t == "$d" then
        let kw := t
        i := i + 1
        let mut syms : Array String := #[]
        while i < toks.size && toks[i]! != "$." do
          let tok := toks[i]!
          if tok.startsWith "$" then
            return .error (99, thmCount, s!"unexpected keyword {tok} inside {kw}")
          syms := syms.push tok
          i := i + 1
        if i ≥ toks.size then
          return .error (99, thmCount, s!"missing $. for {kw}")
        i := i + 1
        if syms.isEmpty then
          return .error (99, thmCount, s!"empty {kw} statement")
        let (ids, intern2) := intern.internSyms syms
        intern := intern2
        stmtOpt := some (if kw == "$c" then Stmt.constDecl ids else if kw == "$v" then Stmt.varDecl ids else Stmt.dvDecl ids)
      else
        if t.startsWith "$" then
          return .error (99, thmCount, s!"unexpected keyword {t}")
        if i + 1 ≥ toks.size then
          return .error (99, thmCount, s!"dangling label {t}")
        let lblStr := t
        let kw := toks[i + 1]!
        if lblStr == "?" then
          return .error (99, thmCount, "label cannot be ?")
        let (lblId, intern2) := intern.internLbl lblStr
        intern := intern2
        i := i + 2
        if kw == "$f" then
          if i + 2 ≥ toks.size || toks[i + 2]! != "$." then
            return .error (99, thmCount, s!"malformed $f {lblStr}")
          let (tcId, in2) := intern.internSym toks[i]!
          let (vId, in3) := in2.internSym toks[i + 1]!
          intern := in3
          stmtOpt := some (Stmt.floatDecl lblId tcId vId)
          i := i + 3
        else if kw == "$e" || kw == "$a" then
          let mut syms : Array String := #[]
          while i < toks.size && toks[i]! != "$." do
            let tok := toks[i]!
            if tok.startsWith "$" then
              return .error (99, thmCount, s!"unexpected keyword {tok} inside {kw} {lblStr}")
            syms := syms.push tok
            i := i + 1
          if i ≥ toks.size then
            return .error (99, thmCount, s!"missing $. for {kw} {lblStr}")
          i := i + 1
          let (ids, in2) := intern.internSyms syms
          intern := in2
          if kw == "$a" then axCount := axCount + 1
          stmtOpt := some (if kw == "$e" then Stmt.essDecl lblId ids else Stmt.axiomDecl lblId ids)
        else if kw == "$p" then
          let mut syms : Array String := #[]
          while i < toks.size && toks[i]! != "$=" do
            let tok := toks[i]!
            if tok.startsWith "$" then
              return .error (99, thmCount, s!"unexpected keyword {tok} inside $p {lblStr} statement")
            syms := syms.push tok
            i := i + 1
          if i ≥ toks.size then
            return .error (99, thmCount, s!"missing $= for $p {lblStr}")
          i := i + 1
          let (exprIds, in2) := intern.internSyms syms
          intern := in2
          if i ≥ toks.size then
            return .error (99, thmCount, s!"missing proof for $p {lblStr}")
          let proofData ←
            if toks[i]! == "(" then
              i := i + 1
              let mut plbls : Array String := #[]
              while i < toks.size && toks[i]! != ")" do
                let tok := toks[i]!
                if tok.startsWith "$" then
                  return .error (99, thmCount, s!"unexpected keyword {tok} inside compressed labels of {lblStr}")
                plbls := plbls.push tok
                i := i + 1
              if i ≥ toks.size then
                return .error (99, thmCount, s!"missing ) in compressed proof of {lblStr}")
              i := i + 1
              let mut codeToks : Array String := #[]
              while i < toks.size && toks[i]! != "$." do
                let tok := toks[i]!
                if tok.startsWith "$" then
                  return .error (99, thmCount, s!"unexpected keyword {tok} inside compressed code of {lblStr}")
                codeToks := codeToks.push tok
                i := i + 1
              if i ≥ toks.size then
                return .error (99, thmCount, s!"missing $. in compressed proof of {lblStr}")
              i := i + 1
              let (plblIds, in3) := intern.internLbls plbls
              intern := in3
              pure (ProofData.compressed plblIds (stringsToCodeBytes codeToks))
            else
              let mut psteps : Array String := #[]
              while i < toks.size && toks[i]! != "$." do
                let tok := toks[i]!
                if tok.startsWith "$" then
                  return .error (99, thmCount, s!"unexpected keyword {tok} inside normal proof of {lblStr}")
                psteps := psteps.push tok
                i := i + 1
              if i ≥ toks.size then
                return .error (99, thmCount, s!"missing $. in normal proof of {lblStr}")
              i := i + 1
              let (pstepIds, in3) := intern.internLbls psteps
              intern := in3
              pure (ProofData.normal pstepIds)
          isThmLbl := some lblStr
          stmtOpt := some (Stmt.provableDecl lblId exprIds proofData)
        else
          return .error (99, thmCount, s!"unknown statement keyword {kw} after label {lblStr}")

      match stmtOpt with
      | none => pure ()
      | some st =>
        match stepStmt db st with
        | DbRes.err code cnt =>
          let lblInfo := isThmLbl.getD "<decl>"
          return .error (code, cnt, s!"kernel rejected at {lblInfo} with code {code}")
        | DbRes.ok db2 =>
          db := db2
          match isThmLbl with
          | some lblStr =>
            thmCount := thmCount + 1
            if milestones && (lblStr == "imor" || lblStr == "sp" || lblStr == "eqid" || lblStr == "addcom" || lblStr == "2p2e4" || thmCount % 10000 == 0) then
              let now ← IO.monoMsNow
              let rss ← readPeakRssKiB
              IO.println s!"MILESTONE	{lblStr}	{thmCount}	{now - tStart}	{rss}"
            match limit with
            | some lim => if thmCount ≥ lim then hitLimit := true
            | none => pure ()
          | none => pure ()

    if !hitLimit then
      -- Verify balanced scopes at EOF using checkDatabaseAux []
      match checkDatabaseAux [] db with
      | DbRes.err code cnt => return .error (code, cnt, s!"unclosed scope at EOF (code {code})")
      | DbRes.ok _ => pure ()
    return .ok (thmCount, axCount)

def main (args : List String) : IO UInt32 := do
  match args with
  | "--check-db" :: file :: rest =>
    let mut limit : Option Nat := none
    let mut milestones := false
    let mut cur := rest
    while !cur.isEmpty do
      match cur with
      | "--limit" :: nStr :: tl =>
        limit := nStr.toNat?
        cur := tl
      | "--milestones" :: tl =>
        milestones := true
        cur := tl
      | _ :: tl => cur := tl
      | [] => break
    let t0 ← IO.monoMsNow
    match ← runCheckDb (System.FilePath.mk file) limit milestones with
    | .ok (thms, axs) =>
      let t1 ← IO.monoMsNow
      let rss ← readPeakRssKiB
      IO.println s!"OK	{thms}	{axs}	{t1 - t0}	{rss}"
      return 0
    | .error (code, cnt, msg) =>
      let t1 ← IO.monoMsNow
      let rss ← readPeakRssKiB
      IO.println s!"ERR	{code}	{cnt}	{t1 - t0}	{rss}	{msg}"
      return 1
  | "--batch-check" :: manifestPath :: _ =>
    let txt ← IO.FS.readFile (System.FilePath.mk manifestPath)
    let lines := (txt.splitOn "\n").filter (· ≠ "")
    for line in lines do
      match ← runCheckDb (System.FilePath.mk line) none false with
      | .ok (thms, _) => IO.println s!"{line}	OK	0	{thms}"
      | .error (code, cnt, _) => IO.println s!"{line}	ERR	{code}	{cnt}"
    return 0
  | _ =>
    IO.eprintln "Usage: mm-runner --check-db <file.mm> [--limit N] [--milestones] | --batch-check <manifest.txt>"
    return 2

end MmHost

public def main (args : List String) : IO UInt32 := MmHost.main args
