import Lean

open Lean

namespace SliceToOlean

structure State where
  names  : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs  : Array Expr := #[]
  renameMap : Std.HashMap Name Name := {}
  added  : Nat := 0
  skippedIdentical : Nat := 0
  renamedCompat : Nat := 0

def getName (s : State) (i : Nat) : IO Name :=
  if h : i < s.names.size then pure s.names[i]
  else throw <| IO.userError s!"missing name index {i}"

def getLevel (s : State) (i : Nat) : IO Level :=
  if h : i < s.levels.size then pure s.levels[i]
  else throw <| IO.userError s!"missing level index {i}"

def getExpr (s : State) (i : Nat) : IO Expr :=
  if h : i < s.exprs.size then pure s.exprs[i]
  else throw <| IO.userError s!"missing expr index {i}"

def parseBinderInfo (s : String) : BinderInfo :=
  match s with
  | "implicit" => .implicit
  | "strictImplicit" => .strictImplicit
  | "instImplicit" => .instImplicit
  | _ => .default

def parseHint (j : Json) : IO ReducibilityHints := do
  match j with
  | .str "opaque" => pure .opaque
  | .str "abbrev" => pure .abbrev
  | .obj m =>
    match m.get? "regular" with
    | some (.num n) => pure (.regular n.mantissa.toNat.toUInt32)
    | _ => pure .opaque
  | _ => pure .opaque

def parseSafety (s : String) : DefinitionSafety :=
  match s with
  | "unsafe" => .unsafe
  | "partial" => .partial
  | _ => .safe

def getNatField (j : Json) (k : String) : IO Nat :=
  match j.getObjValAs? Nat k with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"field {k}: {e}"

def getStrField (j : Json) (k : String) : IO String :=
  match j.getObjValAs? String k with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"field {k}: {e}"

def getNatArr (j : Json) (k : String) : IO (Array Nat) :=
  match j.getObjValAs? (Array Nat) k with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"field {k}: {e}"

def setAt {α : Type} [Inhabited α] (arr : Array α) (idx : Nat) (v : α) : Array α :=
  let arr := if idx >= arr.size then arr ++ Array.replicate (idx - arr.size + 1) default else arr
  arr.set! idx v

def safetyEq (a b : DefinitionSafety) : Bool :=
  match a, b with
  | .unsafe, .unsafe => true
  | .safe, .safe => true
  | .partial, .partial => true
  | _, _ => false

/-- Kernel-level structural equality on Expr: strips mdata (ignored by Lean's kernel)
    and ignores binder names / letE nondep (elaborator hints not part of kernel terms),
    while requiring exact match on every bvar, sort, const+levels, app, lam, forallE,
    letE (type/value/body), lit, and proj. -/
partial def exprKernelEq (a b : Expr) : Bool :=
  match a, b with
  | .mdata _ a', b' => exprKernelEq a' b'
  | a', .mdata _ b' => exprKernelEq a' b'
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 us1, .const n2 us2 => n1 == n2 && us1 == us2
  | .app f1 a1, .app f2 a2 => exprKernelEq f1 f2 && exprKernelEq a1 a2
  | .lam _ t1 b1 _, .lam _ t2 b2 _ => exprKernelEq t1 t2 && exprKernelEq b1 b2
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _ => exprKernelEq t1 t2 && exprKernelEq b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ => exprKernelEq t1 t2 && exprKernelEq v1 v2 && exprKernelEq b1 b2
  | .lit l1, .lit l2 => l1 == l2
  | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && exprKernelEq s1 s2
  | _, _ => false

def compatName (nm : Name) : Name :=
  Name.str (Name.str .anonymous "UORSlice") "Compat" ++ nm

/-- Rewrite all constant references in an Expr through the consistent renameMap. -/
def rewriteExpr (rmap : Std.HashMap Name Name) (e : Expr) : Expr :=
  if rmap.isEmpty then e
  else e.replace fun sub =>
    match sub with
    | .const nm us =>
      match rmap.get? nm with
      | some nm' => some (.const nm' us)
      | none => none
    | _ => none

def processLine (coreEnv : Environment) (env : Environment) (st : State) (line : String) : IO (Environment × State) := do
  let j ← IO.ofExcept (Json.parse line)
  if (j.getObjVal? "meta").isOk then
    return (env, st)
  if let .ok idx := j.getObjValAs? Nat "in" then
    let n ←
      if let .ok o := j.getObjVal? "str" then
        let pre ← getName st (← getNatField o "pre")
        let s ← getStrField o "str"
        pure (Name.str pre s)
      else if let .ok o := j.getObjVal? "num" then
        let pre ← getName st (← getNatField o "pre")
        let v ← getNatField o "i"
        pure (Name.num pre v)
      else throw <| IO.userError s!"bad name line: {line}"
    return (env, { st with names := setAt st.names idx n })
  if let .ok idx := j.getObjValAs? Nat "il" then
    let l ←
      if let .ok p := j.getObjValAs? Nat "succ" then
        pure (Level.succ (← getLevel st p))
      else if let .ok arr := j.getObjValAs? (Array Nat) "max" then
        pure (Level.max (← getLevel st arr[0]!) (← getLevel st arr[1]!))
      else if let .ok arr := j.getObjValAs? (Array Nat) "imax" then
        pure (Level.imax (← getLevel st arr[0]!) (← getLevel st arr[1]!))
      else if let .ok p := j.getObjValAs? Nat "param" then
        pure (Level.param (← getName st p))
      else throw <| IO.userError s!"bad level line: {line}"
    return (env, { st with levels := setAt st.levels idx l })
  if let .ok idx := j.getObjValAs? Nat "ie" then
    let e ←
      if let .ok b := j.getObjValAs? Nat "bvar" then pure (Expr.bvar b)
      else if let .ok l := j.getObjValAs? Nat "sort" then pure (Expr.sort (← getLevel st l))
      else if let .ok o := j.getObjVal? "const" then
        let nm ← getName st (← getNatField o "name")
        let us ← (← getNatArr o "us").mapM (getLevel st)
        pure (Expr.const nm us.toList)
      else if let .ok o := j.getObjVal? "app" then
        pure (Expr.app (← getExpr st (← getNatField o "fn")) (← getExpr st (← getNatField o "arg")))
      else if let .ok o := j.getObjVal? "lam" then
        let nm ← getName st (← getNatField o "name")
        let ty ← getExpr st (← getNatField o "type")
        let bd ← getExpr st (← getNatField o "body")
        let bi := parseBinderInfo (← getStrField o "binderInfo")
        pure (Expr.lam nm ty bd bi)
      else if let .ok o := j.getObjVal? "forallE" then
        let nm ← getName st (← getNatField o "name")
        let ty ← getExpr st (← getNatField o "type")
        let bd ← getExpr st (← getNatField o "body")
        let bi := parseBinderInfo (← getStrField o "binderInfo")
        pure (Expr.forallE nm ty bd bi)
      else if let .ok o := j.getObjVal? "letE" then
        let nm ← getName st (← getNatField o "name")
        let ty ← getExpr st (← getNatField o "type")
        let vl ← getExpr st (← getNatField o "value")
        let bd ← getExpr st (← getNatField o "body")
        let nd := match o.getObjValAs? Bool "nondep" with | .ok b => b | .error _ => false
        pure (Expr.letE nm ty vl bd nd)
      else if let .ok o := j.getObjVal? "proj" then
        let tn ← getName st (← getNatField o "typeName")
        let ix ← getNatField o "idx"
        let sr ← getExpr st (← getNatField o "struct")
        pure (Expr.proj tn ix sr)
      else if let .ok s := j.getObjValAs? String "natVal" then
        match s.toNat? with
        | some n => pure (Expr.lit (.natVal n))
        | none => throw <| IO.userError s!"bad natVal: {s}"
      else if let .ok s := j.getObjValAs? String "strVal" then
        pure (Expr.lit (.strVal s))
      else throw <| IO.userError s!"bad expr line: {line}"
    return (env, { st with exprs := setAt st.exprs idx e })

  -- Declarations:
  -- Check against coreEnv (which loads Init at OLeanLevel.private, including _private.Init.*)
  -- and against env (already added declarations).
  -- 1. Leave out a declaration ONLY when coreEnv/env has it with identical kind, levelParams,
  --    type, and value (exprKernelEq).
  -- 2. If a thm/def/opaque exists in core with identical kind, levelParams, and type,
  --    but a genuinely different value, rename consistently to UORSlice.Compat.<name>
  --    and replay the slice's own value through Lean's kernel.
  -- 3. If an axiom/inductive/quot differs, or any declaration differs in kind/levelParams/type,
  --    refuse immediately with CORE MISMATCH. Never silently replace with a different core decl.

  let findExisting (nm : Name) : Option ConstantInfo :=
    match env.constants.map₂.find? nm with
    | some ci => some ci
    | none => coreEnv.find? nm

  if let .ok o := j.getObjVal? "axiom" then
    let nm ← getName st (← getNatField o "name")
    let lp ← (← getNatArr o "levelParams").mapM (getName st)
    let ty := rewriteExpr st.renameMap (← getExpr st (← getNatField o "type"))
    let isUnsafe := match o.getObjValAs? Bool "isUnsafe" with | .ok b => b | .error _ => false
    if let some ci := findExisting nm then
      match ci with
      | .axiomInfo v =>
        if v.levelParams == lp.toList && exprKernelEq v.type ty && v.isUnsafe == isUnsafe then
          return (env, { st with skippedIdentical := st.skippedIdentical + 1 })
        else
          throw <| IO.userError s!"CORE MISMATCH on axiom {nm}: imported declaration differs in levelParams, type, or isUnsafe"
      | _ =>
        throw <| IO.userError s!"CORE MISMATCH on axiom {nm}: imported declaration has different kind"
    let env' ← IO.ofExcept <| (env.addDeclCore 0 (.axiomDecl { name := nm, levelParams := lp.toList, type := ty, isUnsafe }) none).mapError (fun _ => s!"axiom {nm}")
    return (env', { st with added := st.added + 1 })

  if let .ok o := j.getObjVal? "def" then
    let nm ← getName st (← getNatField o "name")
    let lp ← (← getNatArr o "levelParams").mapM (getName st)
    let ty := rewriteExpr st.renameMap (← getExpr st (← getNatField o "type"))
    let vl := rewriteExpr st.renameMap (← getExpr st (← getNatField o "value"))
    let hints ← parseHint (← IO.ofExcept (o.getObjVal? "hints"))
    let safety := parseSafety (← getStrField o "safety")
    if let some ci := findExisting nm then
      match ci with
      | .defnInfo v =>
        if v.levelParams == lp.toList && exprKernelEq v.type ty && exprKernelEq v.value vl && safetyEq v.safety safety then
          return (env, { st with skippedIdentical := st.skippedIdentical + 1 })
        else if v.levelParams == lp.toList && exprKernelEq v.type ty && safetyEq v.safety safety then
          let nm' := compatName nm
          let env' ← IO.ofExcept <| (env.addDeclCore 0 (.defnDecl { name := nm', levelParams := lp.toList, type := ty, value := vl, hints, safety }) none).mapError (fun _ => s!"def(compat) {nm'}")
          return (env', { st with renameMap := st.renameMap.insert nm nm', added := st.added + 1, renamedCompat := st.renamedCompat + 1 })
        else
          throw <| IO.userError s!"CORE MISMATCH on def {nm}: imported declaration differs in levelParams, type, or safety"
      | _ =>
        throw <| IO.userError s!"CORE MISMATCH on def {nm}: imported declaration has different kind"
    let env' ← IO.ofExcept <| (env.addDeclCore 0 (.defnDecl { name := nm, levelParams := lp.toList, type := ty, value := vl, hints, safety }) none).mapError (fun _ => s!"def {nm}")
    return (env', { st with added := st.added + 1 })

  if let .ok o := j.getObjVal? "thm" then
    let nm ← getName st (← getNatField o "name")
    let lp ← (← getNatArr o "levelParams").mapM (getName st)
    let ty := rewriteExpr st.renameMap (← getExpr st (← getNatField o "type"))
    let vl := rewriteExpr st.renameMap (← getExpr st (← getNatField o "value"))
    if let some ci := findExisting nm then
      match ci with
      | .thmInfo v =>
        if v.levelParams == lp.toList && exprKernelEq v.type ty && exprKernelEq v.value vl then
          return (env, { st with skippedIdentical := st.skippedIdentical + 1 })
        else if v.levelParams == lp.toList && exprKernelEq v.type ty then
          let nm' := compatName nm
          let env' ← IO.ofExcept <| (env.addDeclCore 0 (.thmDecl { name := nm', levelParams := lp.toList, type := ty, value := vl }) none).mapError (fun _ => s!"thm(compat) {nm'}")
          return (env', { st with renameMap := st.renameMap.insert nm nm', added := st.added + 1, renamedCompat := st.renamedCompat + 1 })
        else
          throw <| IO.userError s!"CORE MISMATCH on thm {nm}: imported declaration differs in levelParams or type"
      | _ =>
        throw <| IO.userError s!"CORE MISMATCH on thm {nm}: imported declaration has different kind"
    let env' ← IO.ofExcept <| (env.addDeclCore 0 (.thmDecl { name := nm, levelParams := lp.toList, type := ty, value := vl }) none).mapError (fun _ => s!"thm {nm}")
    return (env', { st with added := st.added + 1 })

  if let .ok o := j.getObjVal? "opaque" then
    let nm ← getName st (← getNatField o "name")
    let lp ← (← getNatArr o "levelParams").mapM (getName st)
    let ty := rewriteExpr st.renameMap (← getExpr st (← getNatField o "type"))
    let vl := rewriteExpr st.renameMap (← getExpr st (← getNatField o "value"))
    let isUnsafe := match o.getObjValAs? Bool "isUnsafe" with | .ok b => b | .error _ => false
    if let some ci := findExisting nm then
      match ci with
      | .opaqueInfo v =>
        if v.levelParams == lp.toList && exprKernelEq v.type ty && exprKernelEq v.value vl && v.isUnsafe == isUnsafe then
          return (env, { st with skippedIdentical := st.skippedIdentical + 1 })
        else if v.levelParams == lp.toList && exprKernelEq v.type ty && v.isUnsafe == isUnsafe then
          let nm' := compatName nm
          let env' ← IO.ofExcept <| (env.addDeclCore 0 (.opaqueDecl { name := nm', levelParams := lp.toList, type := ty, value := vl, isUnsafe }) none).mapError (fun _ => s!"opaque(compat) {nm'}")
          return (env', { st with renameMap := st.renameMap.insert nm nm', added := st.added + 1, renamedCompat := st.renamedCompat + 1 })
        else
          throw <| IO.userError s!"CORE MISMATCH on opaque {nm}: imported declaration differs in levelParams, type, or isUnsafe"
      | _ =>
        throw <| IO.userError s!"CORE MISMATCH on opaque {nm}: imported declaration has different kind"
    let env' ← IO.ofExcept <| (env.addDeclCore 0 (.opaqueDecl { name := nm, levelParams := lp.toList, type := ty, value := vl, isUnsafe }) none).mapError (fun _ => s!"opaque {nm}")
    return (env', { st with added := st.added + 1 })

  if let .ok o := j.getObjVal? "quot" then
    let nm ← getName st (← getNatField o "name")
    if let some ci := findExisting nm then
      match ci with
      | .quotInfo _ =>
        return (env, { st with skippedIdentical := st.skippedIdentical + 1 })
      | _ =>
        throw <| IO.userError s!"CORE MISMATCH on quot {nm}: imported declaration has different kind"
    let env' ← IO.ofExcept <| (env.addDeclCore 0 .quotDecl none).mapError (fun _ => s!"quot {nm}")
    return (env', { st with added := st.added + 1 })

  if let .ok o := j.getObjVal? "inductive" then
    let typesArr ← match o.getObjValAs? (Array Json) "types" with
      | .ok a => pure a
      | .error e => throw <| IO.userError s!"inductive types: {e}"
    let firstNm ← getName st (← getNatField typesArr[0]! "name")
    let lps ← (← getNatArr typesArr[0]! "levelParams").mapM (getName st)
    let numParams ← getNatField typesArr[0]! "numParams"
    let isUnsafe := match typesArr[0]!.getObjValAs? Bool "isUnsafe" with | .ok b => b | .error _ => false
    let mut indTypes : List InductiveType := []
    for t in typesArr do
      let tnm ← getName st (← getNatField t "name")
      let tty := rewriteExpr st.renameMap (← getExpr st (← getNatField t "type"))
      let ctorsArr ← match t.getObjValAs? (Array Json) "ctors" with
        | .ok a => pure a
        | .error e => throw <| IO.userError s!"ctors: {e}"
      let mut ctors : List Constructor := []
      for c in ctorsArr do
        let cnm ← getName st (← getNatField c "name")
        let cty := rewriteExpr st.renameMap (← getExpr st (← getNatField c "type"))
        ctors := ctors ++ [{ name := cnm, type := cty }]
      indTypes := indTypes ++ [{ name := tnm, type := tty, ctors }]
    if let some _ := findExisting firstNm then
      for t in indTypes do
        match findExisting t.name with
        | some (.inductInfo v) =>
          if !(v.levelParams == lps.toList && v.numParams == numParams && exprKernelEq v.type t.type && v.isUnsafe == isUnsafe && v.ctors == t.ctors.map (·.name)) then
            throw <| IO.userError s!"CORE MISMATCH on inductive {t.name}: imported inductive differs"
          for c in t.ctors do
            match findExisting c.name with
            | some (.ctorInfo cv) =>
              if !(cv.levelParams == lps.toList && exprKernelEq cv.type c.type) then
                throw <| IO.userError s!"CORE MISMATCH on constructor {c.name}: imported constructor differs"
            | _ =>
              throw <| IO.userError s!"CORE MISMATCH on constructor {c.name}: missing or wrong kind in imported env"
        | _ =>
          throw <| IO.userError s!"CORE MISMATCH on inductive {t.name}: missing or wrong kind in imported env"
      return (env, { st with skippedIdentical := st.skippedIdentical + 1 })
    let env' ← IO.ofExcept <| (env.addDeclCore 0 (.inductDecl lps.toList numParams indTypes isUnsafe) none).mapError (fun _ => s!"inductive {firstNm}")
    return (env', { st with added := st.added + 1 })

  return (env, st)

end SliceToOlean

unsafe def main (args : List String) : IO Unit := do
  match args with
  | [ndjsonPath, outOlean] =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let mut env ← importModules #[{ module := `Init }] {} (loadExts := true) (level := OLeanLevel.exported)
    let coreEnv ← importModules #[{ module := `Init }] {} (level := OLeanLevel.private)
    let mut st : SliceToOlean.State := {}
    let content ← IO.FS.readFile ndjsonPath
    for line in content.splitOn "\n" do
      let line := line.trimAscii.toString
      if line.isEmpty then continue
      let (env', st') ← SliceToOlean.processLine coreEnv env st line
      env := env'
      st := st'
    writeModule env outOlean
    IO.println s!"Wrote {outOlean} (added={st.added}, skippedIdentical={st.skippedIdentical}, renamedCompat={st.renamedCompat}, isModule={env.header.isModule}, verified via Lean {Lean.versionString} kernel)"
  | _ =>
    throw <| IO.userError "usage: lean --run SliceToOleanModule.lean <slice.ndjson> <out.olean>"
