module
import UniversalKernel.MmKernel
import Std.Data.HashMap
import Std.Sync.Mutex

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

/-- Split ASCII text into whitespace-separated tokens per Metamath §4.1.1
    (space 32, tab 9, LF 10, FF 12, CR 13). -/
def splitWhitespace (bytes : ByteArray) : Array String := Id.run do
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
      match String.fromUTF8? (bytes.extract start i) with
      | some s => out := out.push s
      | none => out := out.push "<NON_UTF8>"
  return out

/-- Validate that all bytes are Metamath legal characters (whitespace 9,10,12,13,32 or printable ASCII 33..126). -/
def hasInvalidAsciiByte (bytes : ByteArray) : Option (Nat × UInt8) := Id.run do
  for i in [:bytes.size] do
    let b := bytes[i]!
    let ok := b == 9 || b == 10 || b == 12 || b == 13 || (b ≥ 32 && b ≤ 126)
    if !ok then
      return some (i, b)
  return none

/-- Does `t` contain the two-character sequence `a b`? -/
def hasSeq (t : String) (a b : Char) : Bool := Id.run do
  let cs := t.toList
  let mut prev : Option Char := none
  for c in cs do
    match prev with
    | some p => if p == a && c == b then return true
    | none => pure ()
    prev := some c
  return false

def isKeywordToken (t : String) : Bool :=
  t == "${" || t == "$}" || t == "$c" || t == "$v" || t == "$f" || t == "$e" ||
  t == "$d" || t == "$a" || t == "$p" || t == "$." || t == "$=" ||
  t == "$(" || t == "$)" || t == "$[" || t == "$]"

/-- Preprocessing state threaded through included files (Metamath book 4.1.2, 4.1.3):
    `depth` = number of open `${` blocks, `inStmt` = inside a statement that ends with `$.`. -/
structure PpState where
  depth : Nat := 0
  inStmt : Bool := false

/-- Resolve includes ($[ ... $]) and strip comments ($( ... $)) per Metamath 4.1.2.
    Enforces: comments may not contain the sequences `$(` or `$)`; keywords are whole
    whitespace-delimited tokens; a non-keyword token may not contain `$`; `$[` is allowed
    only in the outermost block and not inside a statement; an included file may not end
    inside a statement or comment; include file names may not contain `$`. -/
partial def loadTokensAux (path : System.FilePath) (included : Std.HashMap String Bool)
    (isIncluded : Bool) (pp : PpState) :
    IO (Except String (Array String × Std.HashMap String Bool × PpState)) := do
  let key := path.toString
  if included.contains key then
    return .ok (#[], included, pp)
  let included := included.insert key true
  let rawBytes ← try
    IO.FS.readBinFile path
  catch e =>
    return .error s!"cannot read {key}: {e}"
  match hasInvalidAsciiByte rawBytes with
  | some (pos, b) => return .error s!"invalid non-ASCII or control byte {b.toNat} at offset {pos} in {key}"
  | none => pure ()
  let toks := splitWhitespace rawBytes
  let mut out : Array String := #[]
  let mut incMap := included
  let mut i : Nat := 0
  let mut inComment := false
  let mut depth := pp.depth
  let mut inStmt := pp.inStmt
  while i < toks.size do
    let t := toks[i]!
    if inComment then
      if t == "$)" then
        inComment := false
      else if hasSeq t '$' '(' then
        return .error s!"nested comment: token {t} contains \"$(\" inside a comment in {key}"
      else if hasSeq t '$' ')' then
        return .error s!"token {t} contains \"$)\" inside a comment in {key}"
      i := i + 1
    else if t == "$(" then
      inComment := true
      i := i + 1
    else if t == "$)" then
      return .error "unmatched $)"
    else if t == "$[" then
      if depth != 0 then
        return .error s!"$[ inclusion is only allowed in the outermost block ({key})"
      if inStmt then
        return .error s!"$[ inclusion may not occur inside a statement ({key})"
      if i + 2 >= toks.size || toks[i + 2]! != "$]" then
        return .error "malformed $[ include"
      let incName := toks[i + 1]!
      if incName.toList.contains '$' then
        return .error s!"include file name {incName} may not contain $"
      let dir := path.parent.getD (System.FilePath.mk ".")
      match ← loadTokensAux (dir / incName) incMap true { depth := depth, inStmt := inStmt } with
      | .error e => return .error e
      | .ok (subToks, incMap2, pp2) =>
        out := out ++ subToks
        incMap := incMap2
        depth := pp2.depth
        inStmt := pp2.inStmt
      i := i + 3
    else
      if t == "$]" then
        return .error "A \"$[\" is required before \"$]\""
      if !isKeywordToken t && t.toList.contains '$' then
        return .error s!"token {t} contains \"$\" but is not a keyword in {key}"
      if t == "${" then
        depth := depth + 1
      else if t == "$}" then
        if depth > 0 then depth := depth - 1
      else if t == "$." then
        inStmt := false
      else if t == "$c" || t == "$v" || t == "$d" then
        inStmt := true
      else if !t.startsWith "$" then
        -- a label begins a statement; a math symbol is inside one
        inStmt := true
      out := out.push t
      i := i + 1
  if inComment then
    return .error "unclosed comment $("
  if isIncluded && inStmt then
    return .error s!"included file {key} ends inside a statement (incomplete statement)"
  return .ok (out, incMap, { depth := depth, inStmt := inStmt })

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


/-- Bytes of a token as a `List Nat`, for the model's label / math symbol character rules. -/
def tokenByteList (t : String) : List Nat :=
  t.toUTF8.data.toList.map (fun b => b.toNat)

/-- One theorem job: exactly the arguments that stepStmt passes to checkTheorem, plus its label. -/

structure Job where
  lbl : String
  stmt : List Nat
  mandHyps : List Hyp
  frames : List Frame
  assertions : NatMap Assertion
  proof : ProofData
  citedIds : List Nat

def listToArr (xs : List Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur := xs
  let mut go := true
  while go do
    match cur with
    | [] => go := false
    | x :: rest => out := out.push x; cur := rest
  return out

structure PrepOut where
  jobs : Array Job
  thmCount : Nat
  axCount : Nat
  prepNs : Nat
  parseNs : Nat
  loadNs : Nat
  eofOk : Bool

/-- Sequential pass. Every scoping decision is made by generated prepStmt (which calls generated stepStmt
    for every non-theorem statement). Theorem jobs are recorded for generated checkTheorem. -/
def runPrep (path : System.FilePath) : IO (Except (Nat × Nat × String) PrepOut) := do
  let tLoad0 ← IO.monoNanosNow
  match ← loadTokensAux path {} false {} with
  | .error e => return .error (99, 0, e)
  | .ok (toks, _, _) =>
    let tLoad1 ← IO.monoNanosNow
    let mut intern : Interner := {}
    let mut db : DbState := initDbState
    let mut i : Nat := 0
    let mut thmCount : Nat := 0
    let mut axCount : Nat := 0
    let mut jobs : Array Job := #[]
    -- Jobs are collected as a list (newest first). In the compiled loop the jobs array is still
    -- referenced by the closure that handles each theorem, so every Array.push found it shared
    -- and copied the whole array (lean_copy_expand_array). List.cons never copies.
    let mut jobsRev : List Job := []
    let mut declLabels : Std.HashMap String Bool := {}
    let mut declSyms : Std.HashMap String Bool := {}
    let mut varType : Std.HashMap String String := {}
    let mut prepNs : Nat := 0
    while i < toks.size do
      let t := toks[i]!
      let mut stmtOpt : Option Stmt := none
      let mut isThmLbl : Option String := none
      let mut cited : Array String := #[]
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
        if kw == "$c" || kw == "$v" then
          for sym in syms do
            if !isValidMathSymbolBytes (tokenByteList sym) then
              return .error (99, thmCount, s!"invalid math symbol {sym} in {kw}")
            declSyms := declSyms.insert sym true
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
        if !isValidLabelBytes (tokenByteList lblStr) then
          return .error (99, thmCount, s!"invalid label {lblStr}: only letters, digits, '_', '-', and '.' are allowed in labels")
        declLabels := declLabels.insert lblStr true
        let (lblId, intern2) := intern.internLbl lblStr
        intern := intern2
        i := i + 2
        if kw == "$f" then
          if i + 2 ≥ toks.size || toks[i + 2]! != "$." then
            return .error (99, thmCount, s!"malformed $f {lblStr}")
          let tcStr := toks[i]!
          let vStr := toks[i + 1]!
          match varType[vStr]? with
          | some prevTc =>
            if prevTc != tcStr then
              return .error (99, thmCount, s!"variable {vStr} has type {prevTc} in an earlier $f but type {tcStr} in {lblStr}")
          | none => pure ()
          varType := varType.insert vStr tcStr
          let (tcId, in2) := intern.internSym tcStr
          let (vId, in3) := in2.internSym vStr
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
              cited := plbls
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
              cited := psteps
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
        let tp0 ← IO.monoNanosNow
        match isThmLbl, st with
        | some lblStr, Stmt.provableDecl lbl expr proof =>
          -- Same scoping decisions as generated stepStmt for a $p, minus the proof check,
          -- which the workers do later with generated checkTheorem on the same arguments.
          match db with
          | DbState.mk consts frames assertions allLabels checkedCnt =>
            let av : NatMap Bool := collectActiveVars frames (natMapEmpty Bool)
            let ahyps : List Hyp := collectActiveHypsInOrder frames
            if (!(Nat.beq lbl 0)) && ((!natMapHasBool allLabels lbl) && (isValidExpr expr consts av && varsHaveActiveFloat expr av ahyps)) then
              let needed : NatMap Bool := markEssVars ahyps av (markExprVars expr av (natMapEmpty Bool))
              let mhyps : List Hyp := filterMandHyps ahyps needed
              let mdvs : List (DvPair) := filterMandDvs (collectActiveDvsList frames) needed
              let a : Assertion := Assertion.mk false lbl expr mhyps mdvs
              db := DbState.mk consts frames (natMapSet Assertion assertions lbl a) (natMapSet Bool allLabels lbl true) (checkedCnt + 1)
              prepNs := prepNs + ((← IO.monoNanosNow) - tp0)
              thmCount := thmCount + 1
              let citedIds := match proof with | ProofData.normal st => st | ProofData.compressed ls _ => ls
              jobsRev := ({ lbl := lblStr, stmt := expr, mandHyps := mhyps, frames, assertions, proof, citedIds } : Job) :: jobsRev
            else
              return .error (11, checkedCnt, s!"kernel rejected at {lblStr} with code 11")
        | _, _ =>
          match stepStmt db st with
          | DbRes.err code cnt =>
            return .error (code, cnt, s!"kernel rejected at <decl> with code {code}")
          | DbRes.ok db2 =>
            db := db2
            prepNs := prepNs + ((← IO.monoNanosNow) - tp0)
    for (l, _) in declLabels.toList do
      if declSyms.contains l then
        return .error (99, thmCount, s!"label {l} has the same name as a math symbol")
    let eof := match checkDatabaseAux [] db with
      | DbRes.ok _ => true
      | DbRes.err _ _ => false
    jobs := jobsRev.reverse.toArray
    let tEnd ← IO.monoNanosNow
    return .ok { jobs, thmCount, axCount, prepNs, parseNs := (tEnd - tLoad1) - prepNs, loadNs := tLoad1 - tLoad0, eofOk := eof }

/-- The verdict of one theorem comes only from generated code: the frame maps are built by the
    generated hypsToMap / collectActiveVars / collectActiveDvsMap, exactly as stepStmt builds them,
    and the verdict is generated checkTheorem. -/
@[inline] def verdictOf (j : Job) : Nat :=
  let ahyps : List Hyp := collectActiveHypsInOrder j.frames
  let activeHypsMap : NatMap Hyp := hypsToMap ahyps (natMapEmpty Hyp)
  let av : NatMap Bool := collectActiveVars j.frames (natMapEmpty Bool)
  let activeDvsMap : NatMap (List Nat) := collectActiveDvsMap j.frames (natMapEmpty (List Nat))
  verifyResultCode (checkTheorem j.stmt j.mandHyps activeHypsMap j.assertions av activeDvsMap j.proof)

/-- Pointer identity of two frame lists. Runtime: `ptrEq`. Logically: always false, so a `true`
    result is only ever used as a hint that is checked by keeping the cached list alive. -/
@[inline] unsafe def sameFramesUnsafe (a b : List Frame) : Bool := ptrEq a b
@[implemented_by sameFramesUnsafe] def sameFrames (_a _b : List Frame) : Bool := false

/-- Per slice cache of the three frame maps, keyed by the address of the frame list object.
    The cached frame list is kept alive by `frames`, so its address cannot be reused while cached. -/
structure FrameCache where
  valid : Bool := false
  frames : List Frame := []
  hyps : NatMap Hyp := natMapEmpty Hyp
  av : NatMap Bool := natMapEmpty Bool
  dvs : NatMap (List Nat) := natMapEmpty (List Nat)

/-- Same value as `verdictOf j`: on a cache hit the stored maps are the ones built from the same
    frame list object; on a miss they are rebuilt by the same generated functions. -/
@[inline] def verdictCached (c : FrameCache) (j : Job) : Nat × FrameCache :=
  if c.valid && sameFrames j.frames c.frames then
    (verifyResultCode (checkTheorem j.stmt j.mandHyps c.hyps j.assertions c.av c.dvs j.proof), c)
  else
    let ahyps : List Hyp := collectActiveHypsInOrder j.frames
    let activeHypsMap : NatMap Hyp := hypsToMap ahyps (natMapEmpty Hyp)
    let av : NatMap Bool := collectActiveVars j.frames (natMapEmpty Bool)
    let activeDvsMap : NatMap (List Nat) := collectActiveDvsMap j.frames (natMapEmpty (List Nat))
    (verifyResultCode (checkTheorem j.stmt j.mandHyps activeHypsMap j.assertions av activeDvsMap j.proof),
     { valid := true, frames := j.frames, hyps := activeHypsMap, av := av, dvs := activeDvsMap })

def checkRange (jobs : Array Job) (lo hi : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty (hi - lo)
  let mut cache : FrameCache := {}
  let mut i := lo
  while i < hi do
    match jobs[i]? with
    | some j =>
      let (v, c2) := verdictCached cache j
      cache := c2
      out := out.push v
    | none => pure ()
    i := i + 1
  return out

def splitRanges (n w : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let base := n / w
  let extra := n % w
  let mut start := 0
  for k in [:w] do
    let len := base + (if k < extra then 1 else 0)
    out := out.push (start, start + len)
    start := start + len
  return out

/-- Identity on the job array that the compiler may not move out of the task closure
    (`never_extract`, same attribute as `dbgTraceIfShared`, but it prints nothing). -/
@[never_extract] def keepInTask (jobs : Array Job) : Array Job := jobs

/-- Runs one slice. Called only from inside a task. -/
@[noinline] def checkSlice (jobs : Array Job) (lo hi : Nat) : IO (Array Nat) := do
  return checkRange (keepInTask jobs) lo hi

/-- Chunk size for dynamic scheduling (MM_CHUNK overrides). -/
def chunkSizeDefault : Nat := 128

/-- Dynamic scheduling: each worker repeatedly claims the next unclaimed chunk from a shared
    counter protected by a mutex, checks it, and stores its codes at the chunk's own slot.
    Chunks are disjoint, so no two workers write the same slot. -/
@[noinline] def workerLoop (jobs : Array Job) (chunks : Array (Nat × Nat)) (next : Std.Mutex Nat)
    (slots : Array (IO.Ref (Array Nat))) : IO Unit := do
  let jobs := keepInTask jobs
  let mut go := true
  while go do
    let k ← next.atomically (do let v ← get; set (v + 1); pure v)
    if k ≥ chunks.size then
      go := false
    else
      match chunks[k]?, slots[k]? with
      | some (lo, hi), some r => r.set (checkRange jobs lo hi)
      | _, _ => go := false

def checkParallel (jobs : Array Job) (workers : Nat) : IO (Array Nat) := do
  if workers ≤ 1 then
    return checkRange jobs 0 jobs.size
  let chunk ← do
    match (← IO.getEnv "MM_CHUNK") with
    | some s => pure (max 1 (s.toNat?.getD chunkSizeDefault))
    | none => pure chunkSizeDefault
  let nChunks := (jobs.size + chunk - 1) / chunk
  let mut chunks : Array (Nat × Nat) := #[]
  for k in [:nChunks] do
    chunks := chunks.push (k * chunk, min jobs.size ((k + 1) * chunk))
  let next ← Std.Mutex.new 0
  let mut slots : Array (IO.Ref (Array Nat)) := #[]
  for _ in [:nChunks] do
    slots := slots.push (← IO.mkRef #[])
  let nWorkers := min workers (max 1 nChunks)
  let mut tasks := #[]
  for _ in [:nWorkers] do
    let t ← IO.asTask (prio := Task.Priority.dedicated) (workerLoop jobs chunks next slots)
    tasks := tasks.push t
  let mut failed := false
  for t in tasks do
    match ← IO.wait t with
    | .ok _ => pure ()
    | .error _ => failed := true
  if failed then
    throw (IO.userError "a worker failed")
  -- Every chunk must have produced exactly its own number of verdicts; otherwise never OK.
  let mut out : Array Nat := Array.mkEmpty jobs.size
  for k in [:nChunks] do
    match chunks[k]?, slots[k]? with
    | some (lo, hi), some r =>
      let arr ← r.get
      if arr.size != hi - lo then
        throw (IO.userError s!"chunk {k} incomplete")
      out := out ++ arr
    | _, _ => throw (IO.userError "missing chunk")
  if out.size != jobs.size then
    throw (IO.userError "incomplete result")
  return out

def main (args : List String) : IO UInt32 := do
  match args with
  | "--check" :: file :: rest =>
    let mut workers : Nat := 1
    let mut dump : Option String := none
    let mut cur := rest
    while !cur.isEmpty do
      match cur with
      | "--workers" :: n :: tl => workers := max 1 (n.toNat?.getD 1); cur := tl
      | "--dump" :: p :: tl => dump := some p; cur := tl
      | _ :: tl => cur := tl
      | [] => break
    let t0 ← IO.monoNanosNow
    match ← runPrep (System.FilePath.mk file) with
    | .error (code, cnt, msg) =>
      let t1 ← IO.monoNanosNow
      let rss ← readPeakRssKiB
      IO.println s!"ERR\t{code}\t{cnt}\t{(t1 - t0) / 1000000}\t{rss}\t{msg}"
      return 1
    | .ok p =>
      let tPrep ← IO.monoNanosNow
      if (← IO.getEnv "MM_STOP_AFTER_PREP").isSome then
        IO.println s!"PREP_ONLY jobs={p.jobs.size} rss_kib={← readPeakRssKiB}"
        return 0
      let codes ← checkParallel p.jobs workers
      let tCheck ← IO.monoNanosNow
      let mut failed := 0
      let mut firstFail := ""
      let mut firstCode := 0
      for k in [:codes.size] do
        if codes[k]! != 0 then
          failed := failed + 1
          if firstFail == "" then
            firstFail := (match p.jobs[k]? with | some j => j.lbl | none => "?")
            firstCode := codes[k]!
      if let some dp := dump then
        let mut lines : Array String := #[]
        for k in [:p.jobs.size] do
          match p.jobs[k]?, codes[k]? with
          | some j, some c =>
            lines := lines.push (j.lbl ++ "	" ++ toString c ++ "	" ++ String.intercalate " " (((listToArr j.citedIds).map toString).toList))
          | _, _ => pure ()
        IO.FS.writeFile (System.FilePath.mk dp) (String.intercalate "\n" lines.toList ++ "\n")
      let t1 ← IO.monoNanosNow
      let rss ← readPeakRssKiB
      let ms := fun (a b : Nat) => (b - a) / 1000000
      if failed == 0 && p.eofOk then
        IO.println s!"OK\t{p.thmCount}\t{p.axCount}\tworkers={workers}\tload_ms={p.loadNs / 1000000}\tparse_ms={p.parseNs / 1000000}\tprep_ms={p.prepNs / 1000000}\tcheck_ms={ms tPrep tCheck}\ttotal_ms={ms t0 t1}\trss_kib={rss}"
        return 0
      else if failed == 0 then
        IO.println s!"ERR\t11\t{p.thmCount}\tunclosed scope at EOF\ttotal_ms={ms t0 t1}\trss_kib={rss}"
        return 1
      else
        IO.println s!"ERR\t{firstCode}\t{p.thmCount}\tfailed={failed}\tfirst={firstFail}\tworkers={workers}\tload_ms={p.loadNs / 1000000}\tparse_ms={p.parseNs / 1000000}\tprep_ms={p.prepNs / 1000000}\tcheck_ms={ms tPrep tCheck}\ttotal_ms={ms t0 t1}\trss_kib={rss}"
        return 1
  | _ =>
    IO.eprintln "Usage: mm-par --check <file.mm> [--workers N] [--dump out.tsv]"
    return 2

end MmHost

public def main (args : List String) : IO UInt32 := MmHost.main args
