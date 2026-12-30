module
public import Init
public import LexLeanRuntime.Portable
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace UniversalKernel.MmKernel

public inductive NatMap (Val : Type) where
  | empty
  | node (_ : Option (Val)) (_ : NatMap (Val)) (_ : NatMap (Val))

@[expose] public def natMapEmpty (Val : Type) : NatMap (Val) := NatMap.empty

@[expose] public def natMapGetFuel (Val : Type) : (fuel : Nat) -> (m : NatMap (Val)) -> (k : Nat) -> Option (Val)
  | Nat.zero, _m, _k => Option.none
  | Nat.succ f, m, k => (match m with | NatMap.empty => Option.none | NatMap.node v l r => (if (Nat.beq (k) (0)) then v else (if (Nat.beq ((LexLeanRuntime.remainder (k) (2) (0) : Nat)) (0)) then natMapGetFuel (Val) (f) (l) ((LexLeanRuntime.quotient (k) (2) (0) : Nat)) else natMapGetFuel (Val) (f) (r) ((LexLeanRuntime.quotient (k) (2) (0) : Nat)))))

@[expose] public def natMapGet (Val : Type) (m : NatMap (Val)) (k : Nat) : Option (Val) := natMapGetFuel (Val) (24) (m) (k)

@[expose] public def natMapSetFuel (Val : Type) : (fuel : Nat) -> (m : NatMap (Val)) -> (k : Nat) -> (v : Val) -> NatMap (Val)
  | Nat.zero, m, _k, _v => m
  | Nat.succ f, m, k, v => (match m with | NatMap.empty => (if (Nat.beq (k) (0)) then NatMap.node (Option.some (v)) (NatMap.empty) (NatMap.empty) else (if (Nat.beq ((LexLeanRuntime.remainder (k) (2) (0) : Nat)) (0)) then NatMap.node (Option.none) (natMapSetFuel (Val) (f) (NatMap.empty) ((LexLeanRuntime.quotient (k) (2) (0) : Nat)) (v)) (NatMap.empty) else NatMap.node (Option.none) (NatMap.empty) (natMapSetFuel (Val) (f) (NatMap.empty) ((LexLeanRuntime.quotient (k) (2) (0) : Nat)) (v)))) | NatMap.node cur l r => (if (Nat.beq (k) (0)) then NatMap.node (Option.some (v)) (l) (r) else (if (Nat.beq ((LexLeanRuntime.remainder (k) (2) (0) : Nat)) (0)) then NatMap.node (cur) (natMapSetFuel (Val) (f) (l) ((LexLeanRuntime.quotient (k) (2) (0) : Nat)) (v)) (r) else NatMap.node (cur) (l) (natMapSetFuel (Val) (f) (r) ((LexLeanRuntime.quotient (k) (2) (0) : Nat)) (v)))))

@[expose] public def natMapSet (Val : Type) (m : NatMap (Val)) (k : Nat) (v : Val) : NatMap (Val) := natMapSetFuel (Val) (24) (m) (k) (v)

@[expose] public def natMapHasBool (m : NatMap (Bool)) (k : Nat) : Bool := (match natMapGet (Bool) (m) (k) with | Option.none => false | Option.some b => b)

@[expose] public def natListEq : (a : List (Nat)) -> (b : List (Nat)) -> Bool
  | List.nil, b => (match b with | List.nil => true | List.cons _ _ => false)
  | List.cons ha ta, b => (match b with | List.nil => false | List.cons hb tb => (if (Nat.beq (ha) (hb)) then natListEq (ta) (tb) else false))

@[expose] public def natListMem : (x : Nat) -> (xs : List (Nat)) -> Bool
  | _x, List.nil => false
  | x, List.cons h t => (if (Nat.beq (x) (h)) then true else natListMem (x) (t))

@[expose] public def natListAppend : (a : List (Nat)) -> (b : List (Nat)) -> List (Nat)
  | List.nil, b => b
  | List.cons h t, b => (h :: natListAppend (t) (b))

@[expose] public def listLen (Item : Type) : (xs : List (Item)) -> Nat
  | List.nil => 0
  | List.cons _ t => (1 + listLen (Item) (t))

@[expose] public def listRevAux (Item : Type) : (xs : List (Item)) -> (acc : List (Item)) -> List (Item)
  | List.nil, acc => acc
  | List.cons h t, acc => listRevAux (Item) (t) ((h :: acc))

@[expose] public def listRev (Item : Type) (xs : List (Item)) : List (Item) := listRevAux (Item) (xs) (([] : List (Item)))

@[expose] public def listAppend (Item : Type) : (a : List (Item)) -> (b : List (Item)) -> List (Item)
  | List.nil, b => b
  | List.cons h t, b => (h :: listAppend (Item) (t) (b))

public inductive DvPair where
  | mk (_ : Nat) (_ : Nat)

public inductive Hyp where
  | float (_ : Nat) (_ : Nat) (_ : Nat)
  | ess (_ : Nat) (_ : List (Nat))

@[expose] public def hypLabel (h : Hyp) : Nat := (match h with | Hyp.float lbl _ _ => lbl | Hyp.ess lbl _ => lbl)

@[expose] public def hypExpr (h : Hyp) : List (Nat) := (match h with | Hyp.float _ tc v => (tc :: (v :: ([] : List (Nat)))) | Hyp.ess _ e => e)

public inductive Assertion where
  | mk (_ : Bool) (_ : Nat) (_ : List (Nat)) (_ : List (Hyp)) (_ : List (DvPair))

public inductive ProofData where
  | normal (_ : List (Nat))
  | compressed (_ : List (Nat)) (_ : List (Nat))

public inductive Stmt where
  | beginScope
  | endScope
  | constDecl (_ : List (Nat))
  | varDecl (_ : List (Nat))
  | dvDecl (_ : List (Nat))
  | floatDecl (_ : Nat) (_ : Nat) (_ : Nat)
  | essDecl (_ : Nat) (_ : List (Nat))
  | axiomDecl (_ : Nat) (_ : List (Nat))
  | provableDecl (_ : Nat) (_ : List (Nat)) (_ : ProofData)

public inductive VerifyResult where
  | ok
  | err (_ : Nat)

public inductive SubstEntry where
  | mk (_ : Nat) (_ : List (Nat))

@[expose] public def substLookup : (s : List (SubstEntry)) -> (sym : Nat) -> Option (List (Nat))
  | List.nil, _sym => Option.none
  | List.cons entry rest, sym => (match entry with | SubstEntry.mk v e => (if (Nat.beq (v) (sym)) then Option.some (e) else substLookup (rest) (sym)))

@[expose] public def substExpr : (s : List (SubstEntry)) -> (e : List (Nat)) -> List (Nat)
  | _s, List.nil => ([] : List (Nat))
  | s, List.cons sym rest => (match substLookup (s) (sym) with | Option.none => (sym :: substExpr (s) (rest)) | Option.some repl => natListAppend (repl) (substExpr (s) (rest)))

@[expose] public def addDvPair (dvs : NatMap (List (Nat))) (u : Nat) (v : Nat) : NatMap (List (Nat)) := (let a : Nat := (if (Nat.ble (u) (v)) then u else v); (let b : Nat := (if (Nat.ble (u) (v)) then v else u); (match natMapGet (List (Nat)) (dvs) (a) with | Option.none => natMapSet (List (Nat)) (dvs) (a) ((b :: ([] : List (Nat)))) | Option.some bs => (if natListMem (b) (bs) then dvs else natMapSet (List (Nat)) (dvs) (a) ((b :: bs))))))

@[expose] public def hasDv (dvs : NatMap (List (Nat))) (u : Nat) (v : Nat) : Bool := (if (Nat.beq (u) (v)) then false else (let a : Nat := (if (Nat.ble (u) (v)) then u else v); (let b : Nat := (if (Nat.ble (u) (v)) then v else u); (match natMapGet (List (Nat)) (dvs) (a) with | Option.none => false | Option.some bs => natListMem (b) (bs)))))

@[expose] public def exprVars : (activeVars : NatMap (Bool)) -> (e : List (Nat)) -> List (Nat)
  | _activeVars, List.nil => ([] : List (Nat))
  | activeVars, List.cons s rest => (if natMapHasBool (activeVars) (s) then (s :: exprVars (activeVars) (rest)) else exprVars (activeVars) (rest))

@[expose] public def checkDvOne : (dvs : NatMap (List (Nat))) -> (u : Nat) -> (vs : List (Nat)) -> Bool
  | _dvs, _u, List.nil => true
  | dvs, u, List.cons v rest => (if hasDv (dvs) (u) (v) then checkDvOne (dvs) (u) (rest) else false)

@[expose] public def checkDvLists : (dvs : NatMap (List (Nat))) -> (us : List (Nat)) -> (vs : List (Nat)) -> Bool
  | _dvs, List.nil, _vs => true
  | dvs, List.cons u rest, vs => (if checkDvOne (dvs) (u) (vs) then checkDvLists (dvs) (rest) (vs) else false)

@[expose] public def substVarExpr (s : List (SubstEntry)) (v : Nat) : List (Nat) := (match substLookup (s) (v) with | Option.none => (v :: ([] : List (Nat))) | Option.some e => e)

@[expose] public def checkMandDvs : (mandDvs : List (DvPair)) -> (s : List (SubstEntry)) -> (activeVars : NatMap (Bool)) -> (activeDvs : NatMap (List (Nat))) -> Bool
  | List.nil, _s, _activeVars, _activeDvs => true
  | List.cons p rest, s, activeVars, activeDvs => (match p with | DvPair.mk x y => (let vx : List (Nat) := exprVars (activeVars) (substVarExpr (s) (x)); (let vy : List (Nat) := exprVars (activeVars) (substVarExpr (s) (y)); (if checkDvLists (activeDvs) (vx) (vy) then checkMandDvs (rest) (s) (activeVars) (activeDvs) else false))))

public inductive PopRes where
  | mk (_ : List (List (Nat))) (_ : List (List (Nat)))

@[expose] public def popNAux : (n : Nat) -> (stack : List (List (Nat))) -> (acc : List (List (Nat))) -> Option (PopRes)
  | Nat.zero, stack, acc => Option.some (PopRes.mk (acc) (stack))
  | Nat.succ k, stack, acc => (match stack with | List.nil => Option.none | List.cons top rest => popNAux (k) (rest) ((top :: acc)))

@[expose] public def buildSubst : (hyps : List (Hyp)) -> (exprs : List (List (Nat))) -> (acc : List (SubstEntry)) -> Option (List (SubstEntry))
  | List.nil, exprs, acc => (match exprs with | List.nil => Option.some (acc) | List.cons _ _ => Option.none)
  | List.cons h hrest, exprs, acc => (match exprs with | List.nil => Option.none | List.cons e erest => (match h with | Hyp.float _ tc v => (match e with | List.nil => Option.none | List.cons etc ebody => (if (Nat.beq (etc) (tc)) then buildSubst (hrest) (erest) ((SubstEntry.mk (v) (ebody) :: acc)) else Option.none)) | Hyp.ess _ _ => buildSubst (hrest) (erest) (acc)))

@[expose] public def checkEssHyps : (hyps : List (Hyp)) -> (exprs : List (List (Nat))) -> (s : List (SubstEntry)) -> Bool
  | List.nil, exprs, _s => (match exprs with | List.nil => true | List.cons _ _ => false)
  | List.cons h hrest, exprs, s => (match exprs with | List.nil => false | List.cons e erest => (match h with | Hyp.float _ _ _ => checkEssHyps (hrest) (erest) (s) | Hyp.ess _ hexpr => (if natListEq (substExpr (s) (hexpr)) (e) then checkEssHyps (hrest) (erest) (s) else false)))

public inductive StackRes where
  | ok (_ : List (List (Nat)))
  | err (_ : Nat)

@[expose] public def applyAssertion (a : Assertion) (stack : List (List (Nat))) (activeVars : NatMap (Bool)) (activeDvs : NatMap (List (Nat))) : StackRes := (match a with | Assertion.mk _ _ astmt mhyps mdvs => (let k : Nat := listLen (Hyp) (mhyps); (match popNAux (k) (stack) (([] : List (List (Nat)))) with | Option.none => StackRes.err (3) | Option.some pr => (match pr with | PopRes.mk popped rest => (match buildSubst (mhyps) (popped) (([] : List (SubstEntry))) with | Option.none => StackRes.err (4) | Option.some sigma => (if checkEssHyps (mhyps) (popped) (sigma) then (if checkMandDvs (mdvs) (sigma) (activeVars) (activeDvs) then StackRes.ok ((substExpr (sigma) (astmt) :: rest)) else StackRes.err (6)) else StackRes.err (5)))))))

@[expose] public def stepLabel (lbl : Nat) (stack : List (List (Nat))) (activeHyps : NatMap (Hyp)) (assertions : NatMap (Assertion)) (activeVars : NatMap (Bool)) (activeDvs : NatMap (List (Nat))) : StackRes := (if (Nat.beq (lbl) (0)) then StackRes.err (1) else (match natMapGet (Hyp) (activeHyps) (lbl) with | Option.some h => StackRes.ok ((hypExpr (h) :: stack)) | Option.none => (match natMapGet (Assertion) (assertions) (lbl) with | Option.none => StackRes.err (2) | Option.some a => applyAssertion (a) (stack) (activeVars) (activeDvs))))

@[expose] public def checkNormalSteps : (steps : List (Nat)) -> (stack : List (List (Nat))) -> (activeHyps : NatMap (Hyp)) -> (assertions : NatMap (Assertion)) -> (activeVars : NatMap (Bool)) -> (activeDvs : NatMap (List (Nat))) -> StackRes
  | List.nil, stack, _activeHyps, _assertions, _activeVars, _activeDvs => StackRes.ok (stack)
  | List.cons lbl rest, stack, activeHyps, assertions, activeVars, activeDvs => (match stepLabel (lbl) (stack) (activeHyps) (assertions) (activeVars) (activeDvs) with | StackRes.err c => StackRes.err (c) | StackRes.ok stack2 => checkNormalSteps (rest) (stack2) (activeHyps) (assertions) (activeVars) (activeDvs))

@[expose] public def checkFinalStack (stack : List (List (Nat))) (stmt : List (Nat)) : VerifyResult := (match stack with | List.nil => VerifyResult.err (7) | List.cons top rest => (match rest with | List.nil => (if natListEq (top) (stmt) then VerifyResult.ok else VerifyResult.err (8)) | List.cons _ _ => VerifyResult.err (7)))

@[expose] public def indexHypsAux : (hyps : List (Hyp)) -> (idx : Nat) -> (m : NatMap (List (Nat))) -> NatMap (List (Nat))
  | List.nil, _idx, m => m
  | List.cons h rest, idx, m => indexHypsAux (rest) ((idx + 1)) (natMapSet (List (Nat)) (m) (idx) (hypExpr (h)))

@[expose] public def indexNatsAux : (xs : List (Nat)) -> (idx : Nat) -> (m : NatMap (Nat)) -> NatMap (Nat)
  | List.nil, _idx, m => m
  | List.cons x rest, idx, m => indexNatsAux (rest) ((idx + 1)) (natMapSet (Nat) (m) (idx) (x))

@[expose] public def isSpaceByte (b : Nat) : Bool := ((Nat.beq (b) (32)) || ((Nat.beq (b) (9)) || ((Nat.beq (b) (10)) || ((Nat.beq (b) (12)) || (Nat.beq (b) (13))))))

@[expose] public def execCompressedIndex (idx : Nat) (mCount : Nat) (nCount : Nat) (savedCount : Nat) (mandMap : NatMap (List (Nat))) (labelMap : NatMap (Nat)) (savedMap : NatMap (List (Nat))) (stack : List (List (Nat))) (activeHyps : NatMap (Hyp)) (assertions : NatMap (Assertion)) (activeVars : NatMap (Bool)) (activeDvs : NatMap (List (Nat))) : StackRes := (if (Nat.beq (idx) (0)) then StackRes.err (9) else (if (Nat.ble (idx) (mCount)) then (match natMapGet (List (Nat)) (mandMap) ((LexLeanRuntime.subtract (idx) (1) : Nat)) with | Option.none => StackRes.err (9) | Option.some e => StackRes.ok ((e :: stack))) else (if (Nat.ble (idx) ((mCount + nCount))) then (match natMapGet (Nat) (labelMap) ((LexLeanRuntime.subtract (idx) ((mCount + 1)) : Nat)) with | Option.none => StackRes.err (9) | Option.some lbl => stepLabel (lbl) (stack) (activeHyps) (assertions) (activeVars) (activeDvs)) else (if (Nat.ble (idx) (((mCount + nCount) + savedCount))) then (match natMapGet (List (Nat)) (savedMap) ((LexLeanRuntime.subtract (idx) (((mCount + nCount) + 1)) : Nat)) with | Option.none => StackRes.err (9) | Option.some e => StackRes.ok ((e :: stack))) else StackRes.err (9)))))

public inductive CompState where
  | mk (_ : Nat) (_ : List (List (Nat))) (_ : NatMap (List (Nat))) (_ : Nat)

public inductive CompCtx where
  | mk (_ : Nat) (_ : Nat) (_ : NatMap (List (Nat))) (_ : NatMap (Nat)) (_ : NatMap (Hyp)) (_ : NatMap (Assertion)) (_ : NatMap (Bool)) (_ : NatMap (List (Nat)))

public inductive CompStepRes where
  | ok (_ : CompState)
  | err (_ : Nat)

@[expose] public def finishComp (st : CompState) : StackRes := (match st with | CompState.mk acc stack _ _ => (if (Nat.beq (acc) (0)) then StackRes.ok (stack) else StackRes.err (9)))

@[expose] public def stepCompressedByte (b : Nat) (st : CompState) (ctx : CompCtx) : CompStepRes := (match st with | CompState.mk acc stack savedMap savedCount => (match ctx with | CompCtx.mk mCount nCount mandMap labelMap activeHyps assertions activeVars activeDvs => (if isSpaceByte (b) then CompStepRes.ok (st) else (if (Nat.beq (b) (63)) then CompStepRes.err (1) else (if ((Nat.ble (65) (b)) && (Nat.ble (b) (84))) then (let idx : Nat := ((LexLeanRuntime.multiply (acc) (20) : Nat) + (LexLeanRuntime.subtract (b) (64) : Nat)); (match execCompressedIndex (idx) (mCount) (nCount) (savedCount) (mandMap) (labelMap) (savedMap) (stack) (activeHyps) (assertions) (activeVars) (activeDvs) with | StackRes.err c => CompStepRes.err (c) | StackRes.ok stack2 => CompStepRes.ok (CompState.mk (0) (stack2) (savedMap) (savedCount)))) else (if ((Nat.ble (85) (b)) && (Nat.ble (b) (89))) then CompStepRes.ok (CompState.mk (((LexLeanRuntime.multiply (acc) (5) : Nat) + (LexLeanRuntime.subtract (b) (84) : Nat))) (stack) (savedMap) (savedCount)) else (if (Nat.beq (b) (90)) then (if (Nat.beq (acc) (0)) then (match stack with | List.nil => CompStepRes.err (10) | List.cons top _ => CompStepRes.ok (CompState.mk (0) (stack) (natMapSet (List (Nat)) (savedMap) (savedCount) (top)) ((savedCount + 1)))) else CompStepRes.err (10)) else CompStepRes.err (9))))))))

@[expose] public def checkCompressedBytes : (bytes : List (Nat)) -> (st : CompState) -> (ctx : CompCtx) -> StackRes
  | List.nil, st, _ctx => finishComp (st)
  | List.cons b rest, st, ctx => (match stepCompressedByte (b) (st) (ctx) with | CompStepRes.err c => StackRes.err (c) | CompStepRes.ok st2 => checkCompressedBytes (rest) (st2) (ctx))

@[expose] public def checkTheorem (stmt : List (Nat)) (mandHyps : List (Hyp)) (activeHyps : NatMap (Hyp)) (assertions : NatMap (Assertion)) (activeVars : NatMap (Bool)) (activeDvs : NatMap (List (Nat))) (proof : ProofData) : VerifyResult := (match proof with | ProofData.normal steps => (match checkNormalSteps (steps) (([] : List (List (Nat)))) (activeHyps) (assertions) (activeVars) (activeDvs) with | StackRes.err c => VerifyResult.err (c) | StackRes.ok stack => checkFinalStack (stack) (stmt)) | ProofData.compressed labels codeBytes => (let mCount : Nat := listLen (Hyp) (mandHyps); (let nCount : Nat := listLen (Nat) (labels); (let mandMap : NatMap (List (Nat)) := indexHypsAux (mandHyps) (0) (natMapEmpty (List (Nat))); (let labelMap : NatMap (Nat) := indexNatsAux (labels) (0) (natMapEmpty (Nat)); (let st0 : CompState := CompState.mk (0) (([] : List (List (Nat)))) (natMapEmpty (List (Nat))) (0); (let ctx : CompCtx := CompCtx.mk (mCount) (nCount) (mandMap) (labelMap) (activeHyps) (assertions) (activeVars) (activeDvs); (match checkCompressedBytes (codeBytes) (st0) (ctx) with | StackRes.err c => VerifyResult.err (c) | StackRes.ok stack => checkFinalStack (stack) (stmt)))))))))

public inductive Frame where
  | mk (_ : List (Nat)) (_ : List (DvPair)) (_ : List (Hyp))

public inductive DbState where
  | mk (_ : NatMap (Bool)) (_ : List (Frame)) (_ : NatMap (Assertion)) (_ : NatMap (Bool)) (_ : Nat)

public inductive DbRes where
  | ok (_ : DbState)
  | err (_ : Nat) (_ : Nat)

@[expose] public def initDbState : DbState := DbState.mk (natMapEmpty (Bool)) ((Frame.mk (([] : List (Nat))) (([] : List (DvPair))) (([] : List (Hyp))) :: ([] : List (Frame)))) (natMapEmpty (Assertion)) (natMapEmpty (Bool)) (0)

@[expose] public def natListToMap : (xs : List (Nat)) -> (m : NatMap (Bool)) -> NatMap (Bool)
  | List.nil, m => m
  | List.cons x rest, m => natListToMap (rest) (natMapSet (Bool) (m) (x) (true))

@[expose] public def collectActiveVars : (frames : List (Frame)) -> (acc : NatMap (Bool)) -> NatMap (Bool)
  | List.nil, acc => acc
  | List.cons fr rest, acc => (match fr with | Frame.mk vs _ _ => collectActiveVars (rest) (natListToMap (vs) (acc)))

@[expose] public def addDvPairsList : (pairs : List (DvPair)) -> (m : NatMap (List (Nat))) -> NatMap (List (Nat))
  | List.nil, m => m
  | List.cons p rest, m => (match p with | DvPair.mk u v => addDvPairsList (rest) (addDvPair (m) (u) (v)))

@[expose] public def collectActiveDvsMap : (frames : List (Frame)) -> (acc : NatMap (List (Nat))) -> NatMap (List (Nat))
  | List.nil, acc => acc
  | List.cons fr rest, acc => (match fr with | Frame.mk _ dvs _ => collectActiveDvsMap (rest) (addDvPairsList (dvs) (acc)))

@[expose] public def collectActiveDvsList : (frames : List (Frame)) -> List (DvPair)
  | List.nil => ([] : List (DvPair))
  | List.cons fr rest => (match fr with | Frame.mk _ dvs _ => listAppend (DvPair) (dvs) (collectActiveDvsList (rest)))

@[expose] public def collectActiveHypsInOrder : (frames : List (Frame)) -> List (Hyp)
  | List.nil => ([] : List (Hyp))
  | List.cons fr rest => (match fr with | Frame.mk _ _ hyps => listAppend (Hyp) (collectActiveHypsInOrder (rest)) (listRev (Hyp) (hyps)))

@[expose] public def hypsToMap : (hyps : List (Hyp)) -> (m : NatMap (Hyp)) -> NatMap (Hyp)
  | List.nil, m => m
  | List.cons h rest, m => hypsToMap (rest) (natMapSet (Hyp) (m) (hypLabel (h)) (h))

@[expose] public def hasActiveFloatForVar : (hyps : List (Hyp)) -> (v : Nat) -> Bool
  | List.nil, _v => false
  | List.cons h rest, v => (match h with | Hyp.float _ _ hv => (if (Nat.beq (hv) (v)) then true else hasActiveFloatForVar (rest) (v)) | Hyp.ess _ _ => hasActiveFloatForVar (rest) (v))

@[expose] public def markExprVars : (e : List (Nat)) -> (activeVars : NatMap (Bool)) -> (m : NatMap (Bool)) -> NatMap (Bool)
  | List.nil, _activeVars, m => m
  | List.cons s rest, activeVars, m => (if natMapHasBool (activeVars) (s) then markExprVars (rest) (activeVars) (natMapSet (Bool) (m) (s) (true)) else markExprVars (rest) (activeVars) (m))

@[expose] public def markEssVars : (hyps : List (Hyp)) -> (activeVars : NatMap (Bool)) -> (m : NatMap (Bool)) -> NatMap (Bool)
  | List.nil, _activeVars, m => m
  | List.cons h rest, activeVars, m => (match h with | Hyp.float _ _ _ => markEssVars (rest) (activeVars) (m) | Hyp.ess _ e => markEssVars (rest) (activeVars) (markExprVars (e) (activeVars) (m)))

@[expose] public def filterMandHyps : (hyps : List (Hyp)) -> (neededVars : NatMap (Bool)) -> List (Hyp)
  | List.nil, _neededVars => ([] : List (Hyp))
  | List.cons h rest, neededVars => (match h with | Hyp.ess _ _ => (h :: filterMandHyps (rest) (neededVars)) | Hyp.float _ _ v => (if natMapHasBool (neededVars) (v) then (h :: filterMandHyps (rest) (neededVars)) else filterMandHyps (rest) (neededVars)))

@[expose] public def filterMandDvs : (dvs : List (DvPair)) -> (neededVars : NatMap (Bool)) -> List (DvPair)
  | List.nil, _neededVars => ([] : List (DvPair))
  | List.cons p rest, neededVars => (match p with | DvPair.mk u v => (if (natMapHasBool (neededVars) (u) && natMapHasBool (neededVars) (v)) then (p :: filterMandDvs (rest) (neededVars)) else filterMandDvs (rest) (neededVars)))

@[expose] public def allSymsActive : (syms : List (Nat)) -> (consts : NatMap (Bool)) -> (activeVars : NatMap (Bool)) -> Bool
  | List.nil, _consts, _activeVars => true
  | List.cons s rest, consts, activeVars => (if (natMapHasBool (consts) (s) || natMapHasBool (activeVars) (s)) then allSymsActive (rest) (consts) (activeVars) else false)

@[expose] public def isValidExpr (e : List (Nat)) (consts : NatMap (Bool)) (activeVars : NatMap (Bool)) : Bool := (match e with | List.nil => false | List.cons tc body => (if natMapHasBool (consts) (tc) then allSymsActive (body) (consts) (activeVars) else false))

@[expose] public def varsHaveActiveFloat : (e : List (Nat)) -> (activeVars : NatMap (Bool)) -> (ahyps : List (Hyp)) -> Bool
  | List.nil, _activeVars, _ahyps => true
  | List.cons s rest, activeVars, ahyps => (if (natMapHasBool (activeVars) (s) && (!hasActiveFloatForVar (ahyps) (s))) then false else varsHaveActiveFloat (rest) (activeVars) (ahyps))

@[expose] public def isLabelByte (b : Nat) : Bool := (((Nat.ble (48) (b)) && (Nat.ble (b) (57))) || (((Nat.ble (65) (b)) && (Nat.ble (b) (90))) || (((Nat.ble (97) (b)) && (Nat.ble (b) (122))) || ((Nat.beq (b) (45)) || ((Nat.beq (b) (46)) || (Nat.beq (b) (95)))))))

@[expose] public def allLabelBytes : (bs : List (Nat)) -> Bool
  | List.nil => true
  | List.cons b rest => (isLabelByte (b) && allLabelBytes (rest))

@[expose] public def isValidLabelBytes : (bs : List (Nat)) -> Bool
  | List.nil => false
  | List.cons b rest => (isLabelByte (b) && allLabelBytes (rest))

@[expose] public def isMathSymbolByte (b : Nat) : Bool := (((Nat.ble (33) (b)) && (Nat.ble (b) (126))) && (!(Nat.beq (b) (36))))

@[expose] public def allMathSymbolBytes : (bs : List (Nat)) -> Bool
  | List.nil => true
  | List.cons b rest => (isMathSymbolByte (b) && allMathSymbolBytes (rest))

@[expose] public def isValidMathSymbolBytes : (bs : List (Nat)) -> Bool
  | List.nil => false
  | List.cons b rest => (isMathSymbolByte (b) && allMathSymbolBytes (rest))

@[expose] public def addConsts : (syms : List (Nat)) -> (consts : NatMap (Bool)) -> (activeVars : NatMap (Bool)) -> Option (NatMap (Bool))
  | List.nil, consts, _activeVars => Option.some (consts)
  | List.cons s rest, consts, activeVars => (if (natMapHasBool (consts) (s) || natMapHasBool (activeVars) (s)) then Option.none else addConsts (rest) (natMapSet (Bool) (consts) (s) (true)) (activeVars))

@[expose] public def addVars : (syms : List (Nat)) -> (consts : NatMap (Bool)) -> (activeVars : NatMap (Bool)) -> (frameVars : List (Nat)) -> Option (List (Nat))
  | List.nil, _consts, _activeVars, frameVars => Option.some (frameVars)
  | List.cons s rest, consts, activeVars, frameVars => (if (natMapHasBool (consts) (s) || natMapHasBool (activeVars) (s)) then Option.none else addVars (rest) (consts) (natMapSet (Bool) (activeVars) (s) (true)) ((s :: frameVars)))

@[expose] public def makePairsWith : (x : Nat) -> (ys : List (Nat)) -> (acc : List (DvPair)) -> List (DvPair)
  | _x, List.nil, acc => acc
  | x, List.cons y rest, acc => makePairsWith (x) (rest) ((DvPair.mk (x) (y) :: acc))

@[expose] public def makeAllDvPairs : (vs : List (Nat)) -> (acc : List (DvPair)) -> List (DvPair)
  | List.nil, acc => acc
  | List.cons x rest, acc => makeAllDvPairs (rest) (makePairsWith (x) (rest) (acc))

@[expose] public def allDistinctActiveVars : (vs : List (Nat)) -> (activeVars : NatMap (Bool)) -> (seen : NatMap (Bool)) -> Bool
  | List.nil, _activeVars, _seen => true
  | List.cons v rest, activeVars, seen => (if (natMapHasBool (activeVars) (v) && (!natMapHasBool (seen) (v))) then allDistinctActiveVars (rest) (activeVars) (natMapSet (Bool) (seen) (v) (true)) else false)

@[expose] public def stepStmt (st : DbState) (s : Stmt) : DbRes := (match st with | DbState.mk consts frames assertions allLabels checkedCnt => (match s with | Stmt.beginScope => DbRes.ok (DbState.mk (consts) ((Frame.mk (([] : List (Nat))) (([] : List (DvPair))) (([] : List (Hyp))) :: frames)) (assertions) (allLabels) (checkedCnt)) | Stmt.endScope => (match frames with | List.nil => DbRes.err (11) (checkedCnt) | List.cons _ rest => (match rest with | List.nil => DbRes.err (11) (checkedCnt) | List.cons _ _ => DbRes.ok (DbState.mk (consts) (rest) (assertions) (allLabels) (checkedCnt)))) | Stmt.constDecl syms => (match frames with | List.nil => DbRes.err (11) (checkedCnt) | List.cons _ rest => (match rest with | List.cons _ _ => DbRes.err (11) (checkedCnt) | List.nil => (let av : NatMap (Bool) := collectActiveVars (frames) (natMapEmpty (Bool)); (match addConsts (syms) (consts) (av) with | Option.none => DbRes.err (11) (checkedCnt) | Option.some c2 => DbRes.ok (DbState.mk (c2) (frames) (assertions) (allLabels) (checkedCnt)))))) | Stmt.varDecl syms => (match frames with | List.nil => DbRes.err (11) (checkedCnt) | List.cons fr rest => (match fr with | Frame.mk fvs fdvs fhyps => (let av : NatMap (Bool) := collectActiveVars (frames) (natMapEmpty (Bool)); (match addVars (syms) (consts) (av) (fvs) with | Option.none => DbRes.err (11) (checkedCnt) | Option.some fvs2 => DbRes.ok (DbState.mk (consts) ((Frame.mk (fvs2) (fdvs) (fhyps) :: rest)) (assertions) (allLabels) (checkedCnt)))))) | Stmt.dvDecl vs => (match frames with | List.nil => DbRes.err (11) (checkedCnt) | List.cons fr rest => (match fr with | Frame.mk fvs fdvs fhyps => (let av : NatMap (Bool) := collectActiveVars (frames) (natMapEmpty (Bool)); (if ((Nat.ble (2) (listLen (Nat) (vs))) && allDistinctActiveVars (vs) (av) (natMapEmpty (Bool))) then DbRes.ok (DbState.mk (consts) ((Frame.mk (fvs) (makeAllDvPairs (vs) (fdvs)) (fhyps) :: rest)) (assertions) (allLabels) (checkedCnt)) else DbRes.err (11) (checkedCnt))))) | Stmt.floatDecl lbl tc v => (match frames with | List.nil => DbRes.err (11) (checkedCnt) | List.cons fr rest => (match fr with | Frame.mk fvs fdvs fhyps => (let av : NatMap (Bool) := collectActiveVars (frames) (natMapEmpty (Bool)); (let ahyps : List (Hyp) := collectActiveHypsInOrder (frames); (if ((!(Nat.beq (lbl) (0))) && ((!natMapHasBool (allLabels) (lbl)) && (natMapHasBool (consts) (tc) && (natMapHasBool (av) (v) && (!hasActiveFloatForVar (ahyps) (v)))))) then DbRes.ok (DbState.mk (consts) ((Frame.mk (fvs) (fdvs) ((Hyp.float (lbl) (tc) (v) :: fhyps)) :: rest)) (assertions) (natMapSet (Bool) (allLabels) (lbl) (true)) (checkedCnt)) else DbRes.err (11) (checkedCnt)))))) | Stmt.essDecl lbl expr => (match frames with | List.nil => DbRes.err (11) (checkedCnt) | List.cons fr rest => (match fr with | Frame.mk fvs fdvs fhyps => (let av : NatMap (Bool) := collectActiveVars (frames) (natMapEmpty (Bool)); (if ((!(Nat.beq (lbl) (0))) && ((!natMapHasBool (allLabels) (lbl)) && (isValidExpr (expr) (consts) (av) && varsHaveActiveFloat (expr) (av) (collectActiveHypsInOrder (frames))))) then DbRes.ok (DbState.mk (consts) ((Frame.mk (fvs) (fdvs) ((Hyp.ess (lbl) (expr) :: fhyps)) :: rest)) (assertions) (natMapSet (Bool) (allLabels) (lbl) (true)) (checkedCnt)) else DbRes.err (11) (checkedCnt))))) | Stmt.axiomDecl lbl expr => (let av : NatMap (Bool) := collectActiveVars (frames) (natMapEmpty (Bool)); (if ((!(Nat.beq (lbl) (0))) && ((!natMapHasBool (allLabels) (lbl)) && (isValidExpr (expr) (consts) (av) && varsHaveActiveFloat (expr) (av) (collectActiveHypsInOrder (frames))))) then (let ahyps : List (Hyp) := collectActiveHypsInOrder (frames); (let needed : NatMap (Bool) := markEssVars (ahyps) (av) (markExprVars (expr) (av) (natMapEmpty (Bool))); (let mhyps : List (Hyp) := filterMandHyps (ahyps) (needed); (let mdvs : List (DvPair) := filterMandDvs (collectActiveDvsList (frames)) (needed); (let a : Assertion := Assertion.mk (true) (lbl) (expr) (mhyps) (mdvs); DbRes.ok (DbState.mk (consts) (frames) (natMapSet (Assertion) (assertions) (lbl) (a)) (natMapSet (Bool) (allLabels) (lbl) (true)) (checkedCnt))))))) else DbRes.err (11) (checkedCnt))) | Stmt.provableDecl lbl expr proof => (let av : NatMap (Bool) := collectActiveVars (frames) (natMapEmpty (Bool)); (if ((!(Nat.beq (lbl) (0))) && ((!natMapHasBool (allLabels) (lbl)) && (isValidExpr (expr) (consts) (av) && varsHaveActiveFloat (expr) (av) (collectActiveHypsInOrder (frames))))) then (let ahyps : List (Hyp) := collectActiveHypsInOrder (frames); (let needed : NatMap (Bool) := markEssVars (ahyps) (av) (markExprVars (expr) (av) (natMapEmpty (Bool))); (let mhyps : List (Hyp) := filterMandHyps (ahyps) (needed); (let mdvs : List (DvPair) := filterMandDvs (collectActiveDvsList (frames)) (needed); (let activeHypsMap : NatMap (Hyp) := hypsToMap (ahyps) (natMapEmpty (Hyp)); (let activeDvsMap : NatMap (List (Nat)) := collectActiveDvsMap (frames) (natMapEmpty (List (Nat))); (match checkTheorem (expr) (mhyps) (activeHypsMap) (assertions) (av) (activeDvsMap) (proof) with | VerifyResult.err code => DbRes.err (code) (checkedCnt) | VerifyResult.ok => (let a : Assertion := Assertion.mk (false) (lbl) (expr) (mhyps) (mdvs); DbRes.ok (DbState.mk (consts) (frames) (natMapSet (Assertion) (assertions) (lbl) (a)) (natMapSet (Bool) (allLabels) (lbl) (true)) ((checkedCnt + 1))))))))))) else DbRes.err (11) (checkedCnt)))))

@[expose] public def checkDatabaseAux : (stmts : List (Stmt)) -> (st : DbState) -> DbRes
  | List.nil, st => (match st with | DbState.mk _ frames _ _ checkedCnt => (match frames with | List.nil => DbRes.err (11) (checkedCnt) | List.cons _ rest => (match rest with | List.nil => DbRes.ok (st) | List.cons _ _ => DbRes.err (11) (checkedCnt))))
  | List.cons s rest, st => (match stepStmt (st) (s) with | DbRes.err c k => DbRes.err (c) (k) | DbRes.ok st2 => checkDatabaseAux (rest) (st2))

@[expose] public def checkDatabase (stmts : List (Stmt)) : DbRes := checkDatabaseAux (stmts) (initDbState)

@[expose] public def verifyResultCode (r : VerifyResult) : Nat := (match r with | VerifyResult.ok => 0 | VerifyResult.err c => c)

public theorem question_mark_rejected_normal : (verifyResultCode (checkTheorem ((1 :: (2 :: ([] : List (Nat))))) (([] : List (Hyp))) (natMapEmpty (Hyp)) (natMapEmpty (Assertion)) (natMapEmpty (Bool)) (natMapEmpty (List (Nat))) (ProofData.normal ((0 :: ([] : List (Nat)))))) = 1) := by
  decide

public theorem question_mark_rejected_compressed : (verifyResultCode (checkTheorem ((1 :: (2 :: ([] : List (Nat))))) (([] : List (Hyp))) (natMapEmpty (Hyp)) (natMapEmpty (Assertion)) (natMapEmpty (Bool)) (natMapEmpty (List (Nat))) (ProofData.compressed (([] : List (Nat))) ((63 :: ([] : List (Nat)))))) = 1) := by
  decide

end UniversalKernel.MmKernel
