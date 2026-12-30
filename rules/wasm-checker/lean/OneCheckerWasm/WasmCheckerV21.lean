module
public import Init
public import LexLeanRuntime.Portable
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace OneCheckerWasm.WasmCheckerV21

@[expose] public def u32Limit : Nat := 4294967296

@[expose] public def u32Max : Nat := 4294967295

public inductive SrcType where
  | u32
  | bool

public inductive Val where
  | u32 (_ : Nat)
  | b (_ : Bool)

public inductive BinOp where
  | checkedAdd
  | checkedSub
  | checkedMul
  | checkedDiv
  | checkedRem
  | eqU32
  | neU32
  | ltU32
  | leU32
  | gtU32
  | geU32
  | andBool
  | orBool

public inductive SrcExpr where
  | constU32 (_ : Nat)
  | constBool (_ : Bool)
  | var (_ : Nat)
  | letE (_ : SrcExpr) (_ : SrcExpr)
  | ifE (_ : SrcExpr) (_ : SrcExpr) (_ : SrcExpr)
  | notE (_ : SrcExpr)
  | binE (_ : BinOp) (_ : SrcExpr) (_ : SrcExpr)
  | memLen
  | loadByte (_ : SrcExpr)

public structure SrcFunc where
  paramTypes : List (SrcType)
  retType : SrcType
  body : SrcExpr

public inductive Outcome where
  | val (_ : Val)
  | trap
  | stuck

public inductive Instr where
  | unreachable
  | nop
  | drop
  | localGet (_ : Nat)
  | localSet (_ : Nat)
  | i32Const (_ : Nat)
  | i32Eqz
  | i32Eq
  | i32Ne
  | i32LtU
  | i32GtU
  | i32LeU
  | i32GeU
  | i32Add
  | i32Sub
  | i32Mul
  | i32DivU
  | i32RemU
  | i32And
  | i32Or
  | ifI32 (_ : List (Instr)) (_ : List (Instr))
  | ifVoid (_ : List (Instr))
  | i32Load8U

public structure WasmModule where
  numParams : Nat
  numExtraLocals : Nat
  memPages : Nat
  body : List (Instr)

public inductive Cert where
  | cConstU32
  | cConstBool
  | cVar
  | cLet (_ : Cert) (_ : Cert)
  | cIf (_ : Cert) (_ : Cert) (_ : Cert)
  | cNot (_ : Cert)
  | cSimpleBin (_ : Cert) (_ : Cert)
  | cCheckedAdd (_ : Nat) (_ : Nat) (_ : Nat) (_ : Cert) (_ : Cert)
  | cCheckedSub (_ : Nat) (_ : Nat) (_ : Cert) (_ : Cert)
  | cCheckedMul (_ : Nat) (_ : Nat) (_ : Cert) (_ : Cert)
  | cConstFold (_ : Nat)
  | cConstTrap
  | cAddZeroRight (_ : Cert)
  | cAddZeroLeft (_ : Cert)
  | cSubZero (_ : Cert)
  | cMulOneRight (_ : Cert)
  | cMulOneLeft (_ : Cert)
  | cIfConstTrue (_ : Cert)
  | cIfConstFalse (_ : Cert)
  | cDoubleNot (_ : Cert)
  | cIfTrueVar (_ : Cert)
  | cMemLen
  | cLoadByte (_ : Nat) (_ : Cert)

public inductive NatBytes where
  | mk (_ : Nat) (_ : List (Nat))

public inductive BytesBytes where
  | mk (_ : List (Nat)) (_ : List (Nat))

public inductive InstrsBytes where
  | mk (_ : List (Instr)) (_ : List (Nat))

@[expose] public def natMax (a : Nat) (b : Nat) : Nat := (if (Nat.ble (a) (b)) then b else a)

@[expose] public def listLen (Item : Type) : (xs : List (Item)) -> Nat
  | List.nil => 0
  | List.cons _ t => (1 + listLen (Item) (t))

@[expose] public def listAppend (Item : Type) : (a : List (Item)) -> (b : List (Item)) -> List (Item)
  | List.nil, b => b
  | List.cons h t, b => (h :: listAppend (Item) (t) (b))

@[expose] public def listGet (Item : Type) : (xs : List (Item)) -> (idx : Nat) -> Option (Item)
  | List.nil, _idx => Option.none
  | List.cons h t, idx => (match idx with | Nat.zero => Option.some (h) | Nat.succ k => listGet (Item) (t) (k))

@[expose] public def listSnoc (Item : Type) : (xs : List (Item)) -> (v : Item) -> List (Item)
  | List.nil, v => (v :: ([] : List (Item)))
  | List.cons h t, v => (h :: listSnoc (Item) (t) (v))

@[expose] public def listTake (Item : Type) : (n : Nat) -> (xs : List (Item)) -> List (Item)
  | Nat.zero, _xs => ([] : List (Item))
  | Nat.succ k, xs => (match xs with | List.nil => ([] : List (Item)) | List.cons h t => (h :: listTake (Item) (k) (t)))

@[expose] public def listDrop (Item : Type) : (n : Nat) -> (xs : List (Item)) -> List (Item)
  | Nat.zero, xs => xs
  | Nat.succ k, xs => (match xs with | List.nil => ([] : List (Item)) | List.cons _ t => listDrop (Item) (k) (t))

@[expose] public def listReplicateNat : (n : Nat) -> (v : Nat) -> List (Nat)
  | Nat.zero, _v => ([] : List (Nat))
  | Nat.succ k, v => (v :: listReplicateNat (k) (v))

@[expose] public def natListEq : (a : List (Nat)) -> (b : List (Nat)) -> Bool
  | List.nil, b => (match b with | List.nil => true | List.cons _ _ => false)
  | List.cons ha ta, b => (match b with | List.nil => false | List.cons hb tb => (if (Nat.beq (ha) (hb)) then natListEq (ta) (tb) else false))

@[expose] public def srcTypeEq (a : SrcType) (b : SrcType) : Bool := (match a with | SrcType.u32 => (match b with | SrcType.u32 => true | SrcType.bool => false) | SrcType.bool => (match b with | SrcType.u32 => false | SrcType.bool => true))

@[expose] public def binOpLhsType (op : BinOp) : SrcType := (match op with | BinOp.andBool => SrcType.bool | BinOp.orBool => SrcType.bool | BinOp.checkedAdd => SrcType.u32 | BinOp.checkedSub => SrcType.u32 | BinOp.checkedMul => SrcType.u32 | BinOp.checkedDiv => SrcType.u32 | BinOp.checkedRem => SrcType.u32 | BinOp.eqU32 => SrcType.u32 | BinOp.neU32 => SrcType.u32 | BinOp.ltU32 => SrcType.u32 | BinOp.leU32 => SrcType.u32 | BinOp.gtU32 => SrcType.u32 | BinOp.geU32 => SrcType.u32)

@[expose] public def binOpRetType (op : BinOp) : SrcType := (match op with | BinOp.checkedAdd => SrcType.u32 | BinOp.checkedSub => SrcType.u32 | BinOp.checkedMul => SrcType.u32 | BinOp.checkedDiv => SrcType.u32 | BinOp.checkedRem => SrcType.u32 | BinOp.eqU32 => SrcType.bool | BinOp.neU32 => SrcType.bool | BinOp.ltU32 => SrcType.bool | BinOp.leU32 => SrcType.bool | BinOp.gtU32 => SrcType.bool | BinOp.geU32 => SrcType.bool | BinOp.andBool => SrcType.bool | BinOp.orBool => SrcType.bool)

@[expose] public def typeOf : (tenv : List (SrcType)) -> (e : SrcExpr) -> Option (SrcType)
  | _tenv, SrcExpr.constU32 n => (if (Nat.blt (n) (u32Limit)) then Option.some (SrcType.u32) else Option.none)
  | _tenv, SrcExpr.constBool _ => Option.some (SrcType.bool)
  | tenv, SrcExpr.var idx => listGet (SrcType) (tenv) (idx)
  | tenv, SrcExpr.letE rhs body => (match typeOf (tenv) (rhs) with | Option.some tRhs => typeOf (listSnoc (SrcType) (tenv) (tRhs)) (body) | Option.none => Option.none)
  | tenv, SrcExpr.ifE cond thn els => (match typeOf (tenv) (cond) with | Option.some tc => (match tc with | SrcType.bool => (match typeOf (tenv) (thn) with | Option.some tt => (match typeOf (tenv) (els) with | Option.some te => (if srcTypeEq (tt) (te) then Option.some (tt) else Option.none) | Option.none => Option.none) | Option.none => Option.none) | SrcType.u32 => Option.none) | Option.none => Option.none)
  | tenv, SrcExpr.notE sub => (match typeOf (tenv) (sub) with | Option.some ts => (match ts with | SrcType.bool => Option.some (SrcType.bool) | SrcType.u32 => Option.none) | Option.none => Option.none)
  | tenv, SrcExpr.binE op l r => (let argT : SrcType := binOpLhsType (op); (match typeOf (tenv) (l) with | Option.some tl => (if srcTypeEq (tl) (argT) then (match typeOf (tenv) (r) with | Option.some tr => (if srcTypeEq (tr) (argT) then Option.some (binOpRetType (op)) else Option.none) | Option.none => Option.none) else Option.none) | Option.none => Option.none))
  | _tenv, SrcExpr.memLen => Option.some (SrcType.u32)
  | tenv, SrcExpr.loadByte idxE => (match typeOf (tenv) (idxE) with | Option.some tIdx => (match tIdx with | SrcType.u32 => Option.some (SrcType.u32) | SrcType.bool => Option.none) | Option.none => Option.none)

@[expose] public def evalBinOp (op : BinOp) (v1 : Val) (v2 : Val) : Outcome := (match op with | BinOp.checkedAdd => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => (if (Nat.blt ((a + b)) (u32Limit)) then Outcome.val (Val.u32 ((a + b))) else Outcome.trap) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.checkedSub => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => (if (Nat.ble (b) (a)) then Outcome.val (Val.u32 ((LexLeanRuntime.subtract (a) (b) : Nat))) else Outcome.trap) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.checkedMul => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => (if (Nat.blt ((LexLeanRuntime.multiply (a) (b) : Nat)) (u32Limit)) then Outcome.val (Val.u32 ((LexLeanRuntime.multiply (a) (b) : Nat))) else Outcome.trap) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.checkedDiv => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => (if (Nat.beq (b) (0)) then Outcome.trap else Outcome.val (Val.u32 ((LexLeanRuntime.quotient (a) (b) (0) : Nat)))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.checkedRem => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => (if (Nat.beq (b) (0)) then Outcome.trap else Outcome.val (Val.u32 ((LexLeanRuntime.remainder (a) (b) (0) : Nat)))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.eqU32 => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => Outcome.val (Val.b ((Nat.beq (a) (b)))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.neU32 => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => Outcome.val (Val.b ((if (Nat.beq (a) (b)) then false else true))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.ltU32 => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => Outcome.val (Val.b ((Nat.blt (a) (b)))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.leU32 => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => Outcome.val (Val.b ((Nat.ble (a) (b)))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.gtU32 => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => Outcome.val (Val.b ((Nat.blt (b) (a)))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.geU32 => (match v1 with | Val.u32 a => (match v2 with | Val.u32 b => Outcome.val (Val.b ((Nat.ble (b) (a)))) | Val.b _ => Outcome.stuck) | Val.b _ => Outcome.stuck) | BinOp.andBool => (match v1 with | Val.b a => (match v2 with | Val.b b => Outcome.val (Val.b ((if a then b else false))) | Val.u32 _ => Outcome.stuck) | Val.u32 _ => Outcome.stuck) | BinOp.orBool => (match v1 with | Val.b a => (match v2 with | Val.b b => Outcome.val (Val.b ((if a then true else b))) | Val.u32 _ => Outcome.stuck) | Val.u32 _ => Outcome.stuck))

@[expose] public def evalExpr : (mem : List (Nat)) -> (env : List (Val)) -> (e : SrcExpr) -> Outcome
  | _mem, _env, SrcExpr.constU32 n => Outcome.val (Val.u32 (n))
  | _mem, _env, SrcExpr.constBool b => Outcome.val (Val.b (b))
  | _mem, env, SrcExpr.var idx => (match listGet (Val) (env) (idx) with | Option.some v => Outcome.val (v) | Option.none => Outcome.stuck)
  | mem, env, SrcExpr.letE rhs body => (match evalExpr (mem) (env) (rhs) with | Outcome.val v => evalExpr (mem) (listSnoc (Val) (env) (v)) (body) | Outcome.trap => Outcome.trap | Outcome.stuck => Outcome.stuck)
  | mem, env, SrcExpr.ifE cond thn els => (match evalExpr (mem) (env) (cond) with | Outcome.val v => (match v with | Val.b flag => (if flag then evalExpr (mem) (env) (thn) else evalExpr (mem) (env) (els)) | Val.u32 _ => Outcome.stuck) | Outcome.trap => Outcome.trap | Outcome.stuck => Outcome.stuck)
  | mem, env, SrcExpr.notE sub => (match evalExpr (mem) (env) (sub) with | Outcome.val v => (match v with | Val.b flag => Outcome.val (Val.b ((if flag then false else true))) | Val.u32 _ => Outcome.stuck) | Outcome.trap => Outcome.trap | Outcome.stuck => Outcome.stuck)
  | mem, env, SrcExpr.binE op l r => (match evalExpr (mem) (env) (l) with | Outcome.val v1 => (match evalExpr (mem) (env) (r) with | Outcome.val v2 => evalBinOp (op) (v1) (v2) | Outcome.trap => Outcome.trap | Outcome.stuck => Outcome.stuck) | Outcome.trap => Outcome.trap | Outcome.stuck => Outcome.stuck)
  | mem, _env, SrcExpr.memLen => (if (Nat.blt (listLen (Nat) (mem)) (u32Limit)) then Outcome.val (Val.u32 (listLen (Nat) (mem))) else Outcome.trap)
  | mem, env, SrcExpr.loadByte idxE => (match evalExpr (mem) (env) (idxE) with | Outcome.val v => (match v with | Val.u32 idx => (match listGet (Nat) (mem) (idx) with | Option.some b => (if (Nat.blt (b) (256)) then Outcome.val (Val.u32 (b)) else Outcome.stuck) | Option.none => Outcome.trap) | Val.b _ => Outcome.stuck) | Outcome.trap => Outcome.trap | Outcome.stuck => Outcome.stuck)

@[expose] public def evalFunc (f : SrcFunc) (mem : List (Nat)) (args : List (Val)) : Outcome := evalExpr (mem) (args) ((f).body)

@[expose] public def isClosed : (e : SrcExpr) -> Bool
  | SrcExpr.constU32 _ => true
  | SrcExpr.constBool _ => true
  | SrcExpr.var _ => false
  | SrcExpr.letE _ _ => false
  | SrcExpr.ifE c t f => (if isClosed (c) then (if isClosed (t) then isClosed (f) else false) else false)
  | SrcExpr.notE s => isClosed (s)
  | SrcExpr.binE _ l r => (if isClosed (l) then isClosed (r) else false)
  | SrcExpr.memLen => false
  | SrcExpr.loadByte _ => false

@[expose] public def instrTag (i : Instr) : Nat := (match i with | Instr.unreachable => 0 | Instr.nop => 1 | Instr.drop => 2 | Instr.localGet _ => 3 | Instr.localSet _ => 4 | Instr.i32Const _ => 5 | Instr.i32Eqz => 6 | Instr.i32Eq => 7 | Instr.i32Ne => 8 | Instr.i32LtU => 9 | Instr.i32GtU => 10 | Instr.i32LeU => 11 | Instr.i32GeU => 12 | Instr.i32Add => 13 | Instr.i32Sub => 14 | Instr.i32Mul => 15 | Instr.i32DivU => 16 | Instr.i32RemU => 17 | Instr.i32And => 18 | Instr.i32Or => 19 | Instr.ifI32 _ _ => 20 | Instr.ifVoid _ => 21 | Instr.i32Load8U => 22)

@[expose] public def instrNatArg (i : Instr) : Nat := (match i with | Instr.unreachable => 0 | Instr.nop => 0 | Instr.drop => 0 | Instr.localGet n => n | Instr.localSet n => n | Instr.i32Const n => n | Instr.i32Eqz => 0 | Instr.i32Eq => 0 | Instr.i32Ne => 0 | Instr.i32LtU => 0 | Instr.i32GtU => 0 | Instr.i32LeU => 0 | Instr.i32GeU => 0 | Instr.i32Add => 0 | Instr.i32Sub => 0 | Instr.i32Mul => 0 | Instr.i32DivU => 0 | Instr.i32RemU => 0 | Instr.i32And => 0 | Instr.i32Or => 0 | Instr.ifI32 _ _ => 0 | Instr.ifVoid _ => 0 | Instr.i32Load8U => 0)

@[expose] public def instrThen (i : Instr) : List (Instr) := (match i with | Instr.unreachable => ([] : List (Instr)) | Instr.nop => ([] : List (Instr)) | Instr.drop => ([] : List (Instr)) | Instr.localGet _ => ([] : List (Instr)) | Instr.localSet _ => ([] : List (Instr)) | Instr.i32Const _ => ([] : List (Instr)) | Instr.i32Eqz => ([] : List (Instr)) | Instr.i32Eq => ([] : List (Instr)) | Instr.i32Ne => ([] : List (Instr)) | Instr.i32LtU => ([] : List (Instr)) | Instr.i32GtU => ([] : List (Instr)) | Instr.i32LeU => ([] : List (Instr)) | Instr.i32GeU => ([] : List (Instr)) | Instr.i32Add => ([] : List (Instr)) | Instr.i32Sub => ([] : List (Instr)) | Instr.i32Mul => ([] : List (Instr)) | Instr.i32DivU => ([] : List (Instr)) | Instr.i32RemU => ([] : List (Instr)) | Instr.i32And => ([] : List (Instr)) | Instr.i32Or => ([] : List (Instr)) | Instr.ifI32 t _ => t | Instr.ifVoid t => t | Instr.i32Load8U => ([] : List (Instr)))

@[expose] public def instrElse (i : Instr) : List (Instr) := (match i with | Instr.unreachable => ([] : List (Instr)) | Instr.nop => ([] : List (Instr)) | Instr.drop => ([] : List (Instr)) | Instr.localGet _ => ([] : List (Instr)) | Instr.localSet _ => ([] : List (Instr)) | Instr.i32Const _ => ([] : List (Instr)) | Instr.i32Eqz => ([] : List (Instr)) | Instr.i32Eq => ([] : List (Instr)) | Instr.i32Ne => ([] : List (Instr)) | Instr.i32LtU => ([] : List (Instr)) | Instr.i32GtU => ([] : List (Instr)) | Instr.i32LeU => ([] : List (Instr)) | Instr.i32GeU => ([] : List (Instr)) | Instr.i32Add => ([] : List (Instr)) | Instr.i32Sub => ([] : List (Instr)) | Instr.i32Mul => ([] : List (Instr)) | Instr.i32DivU => ([] : List (Instr)) | Instr.i32RemU => ([] : List (Instr)) | Instr.i32And => ([] : List (Instr)) | Instr.i32Or => ([] : List (Instr)) | Instr.ifI32 _ e => e | Instr.ifVoid _ => ([] : List (Instr)) | Instr.i32Load8U => ([] : List (Instr)))

@[expose] public def instrsEqFuel : (fuel : Nat) -> (xs : List (Instr)) -> (ys : List (Instr)) -> Bool
  | Nat.zero, _xs, _ys => false
  | Nat.succ f, xs, ys => (match xs with | List.nil => (match ys with | List.nil => true | List.cons _ _ => false) | List.cons hx tx => (match ys with | List.nil => false | List.cons hy ty => (if (Nat.beq (instrTag (hx)) (instrTag (hy))) then (if (Nat.beq (instrNatArg (hx)) (instrNatArg (hy))) then (if instrsEqFuel (f) (instrThen (hx)) (instrThen (hy)) then (if instrsEqFuel (f) (instrElse (hx)) (instrElse (hy)) then instrsEqFuel (f) (tx) (ty) else false) else false) else false) else false)))

@[expose] public def decodeULEB128Aux : (fuel : Nat) -> (acc : Nat) -> (shift : Nat) -> (bs : List (Nat)) -> Option (NatBytes)
  | Nat.zero, _acc, _shift, _bs => Option.none
  | Nat.succ f, acc, shift, bs => (match bs with | List.nil => Option.none | List.cons bv rest => (if (Nat.blt (bv) (256)) then (if (Nat.blt (bv) (128)) then Option.some (NatBytes.mk ((acc + (LexLeanRuntime.multiply (bv) (shift) : Nat))) (rest)) else decodeULEB128Aux (f) ((acc + (LexLeanRuntime.multiply ((LexLeanRuntime.subtract (bv) (128) : Nat)) (shift) : Nat))) ((LexLeanRuntime.multiply (shift) (128) : Nat)) (rest)) else Option.none))

@[expose] public def decodeULEB128 (bs : List (Nat)) : Option (NatBytes) := decodeULEB128Aux ((listLen (Nat) (bs) + 1)) (0) (1) (bs)

@[expose] public def decodeI32Const (bs : List (Nat)) : Option (NatBytes) := (match bs with | List.cons b0 r1 => (match r1 with | List.cons b1 r2 => (match r2 with | List.cons b2 r3 => (match r3 with | List.cons b3 r4 => (match r4 with | List.cons b4 rest => (if (if (Nat.ble (128) (b0)) then (if (Nat.blt (b0) (256)) then (if (Nat.ble (128) (b1)) then (if (Nat.blt (b1) (256)) then (if (Nat.ble (128) (b2)) then (if (Nat.blt (b2) (256)) then (if (Nat.ble (128) (b3)) then (if (Nat.blt (b3) (256)) then (if (Nat.blt (b4) (8)) then true else (if (Nat.ble (120) (b4)) then (Nat.blt (b4) (128)) else false)) else false) else false) else false) else false) else false) else false) else false) else false) then (let hi : Nat := (if (Nat.blt (b4) (8)) then b4 else (LexLeanRuntime.subtract (b4) (112) : Nat)); (let v : Nat := ((LexLeanRuntime.subtract (b0) (128) : Nat) + ((LexLeanRuntime.multiply ((LexLeanRuntime.subtract (b1) (128) : Nat)) (128) : Nat) + ((LexLeanRuntime.multiply ((LexLeanRuntime.subtract (b2) (128) : Nat)) (16384) : Nat) + ((LexLeanRuntime.multiply ((LexLeanRuntime.subtract (b3) (128) : Nat)) (2097152) : Nat) + (LexLeanRuntime.multiply (hi) (268435456) : Nat))))); Option.some (NatBytes.mk (v) (rest)))) else Option.none) | List.nil => Option.none) | List.nil => Option.none) | List.nil => Option.none) | List.nil => Option.none) | List.nil => Option.none)

@[expose] public def decodeInstrsAux : (fuel : Nat) -> (bs : List (Nat)) -> Option (InstrsBytes)
  | Nat.zero, _bs => Option.none
  | Nat.succ f, bs => (match bs with | List.nil => Option.none | List.cons op rest => (if (Nat.beq (op) (11)) then Option.some (InstrsBytes.mk (([] : List (Instr))) ((11 :: rest))) else (if (Nat.beq (op) (5)) then Option.some (InstrsBytes.mk (([] : List (Instr))) ((5 :: rest))) else (if (Nat.beq (op) (0)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.unreachable :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (1)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.nop :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (26)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.drop :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (32)) then (match decodeULEB128 (rest) with | Option.some nb => (match nb with | NatBytes.mk idx r1 => (match decodeInstrsAux (f) (r1) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.localGet (idx) :: more)) (rem))) | Option.none => Option.none)) | Option.none => Option.none) else (if (Nat.beq (op) (33)) then (match decodeULEB128 (rest) with | Option.some nb => (match nb with | NatBytes.mk idx r1 => (match decodeInstrsAux (f) (r1) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.localSet (idx) :: more)) (rem))) | Option.none => Option.none)) | Option.none => Option.none) else (if (Nat.beq (op) (65)) then (match decodeI32Const (rest) with | Option.some nb => (match nb with | NatBytes.mk v r1 => (match decodeInstrsAux (f) (r1) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Const (v) :: more)) (rem))) | Option.none => Option.none)) | Option.none => Option.none) else (if (Nat.beq (op) (69)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Eqz :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (70)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Eq :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (71)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Ne :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (73)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32LtU :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (75)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32GtU :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (77)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32LeU :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (79)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32GeU :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (106)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Add :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (107)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Sub :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (108)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Mul :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (110)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32DivU :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (112)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32RemU :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (113)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32And :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (114)) then (match decodeInstrsAux (f) (rest) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Or :: more)) (rem))) | Option.none => Option.none) else (if (Nat.beq (op) (4)) then (match rest with | List.cons bt r0 => (if (Nat.beq (bt) (127)) then (match decodeInstrsAux (f) (r0) with | Option.some r1 => (match r1 with | InstrsBytes.mk t r1b => (match r1b with | List.cons sep r2 => (if (Nat.beq (sep) (5)) then (match decodeInstrsAux (f) (r2) with | Option.some r3 => (match r3 with | InstrsBytes.mk e r3b => (match r3b with | List.cons endb r4 => (if (Nat.beq (endb) (11)) then (match decodeInstrsAux (f) (r4) with | Option.some r5 => (match r5 with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.ifI32 (t) (e) :: more)) (rem))) | Option.none => Option.none) else Option.none) | List.nil => Option.none)) | Option.none => Option.none) else Option.none) | List.nil => Option.none)) | Option.none => Option.none) else (if (Nat.beq (bt) (64)) then (match decodeInstrsAux (f) (r0) with | Option.some r1 => (match r1 with | InstrsBytes.mk t r1b => (match r1b with | List.cons endb r2 => (if (Nat.beq (endb) (11)) then (match decodeInstrsAux (f) (r2) with | Option.some r3 => (match r3 with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.ifVoid (t) :: more)) (rem))) | Option.none => Option.none) else Option.none) | List.nil => Option.none)) | Option.none => Option.none) else Option.none)) | List.nil => Option.none) else (if (Nat.beq (op) (45)) then (match rest with | List.cons a0 r1 => (match r1 with | List.cons o0 r2 => (if (if (Nat.beq (a0) (0)) then (Nat.beq (o0) (0)) else false) then (match decodeInstrsAux (f) (r2) with | Option.some r => (match r with | InstrsBytes.mk more rem => Option.some (InstrsBytes.mk ((Instr.i32Load8U :: more)) (rem))) | Option.none => Option.none) else Option.none) | List.nil => Option.none) | List.nil => Option.none) else Option.none)))))))))))))))))))))))))

@[expose] public def wasmHeader : List (Nat) := (0 :: (97 :: (115 :: (109 :: (1 :: (0 :: (0 :: (0 :: ([] : List (Nat))))))))))

@[expose] public def takeExact (n : Nat) (bs : List (Nat)) : Option (BytesBytes) := (if (Nat.ble (n) (listLen (Nat) (bs))) then Option.some (BytesBytes.mk (listTake (Nat) (n) (bs)) (listDrop (Nat) (n) (bs))) else Option.none)

@[expose] public def decodeSection (expectedId : Nat) (bs : List (Nat)) : Option (BytesBytes) := (match bs with | List.nil => Option.none | List.cons secId rest => (if (Nat.beq (secId) (expectedId)) then (match decodeULEB128 (rest) with | Option.some nb => (match nb with | NatBytes.mk len r1 => takeExact (len) (r1)) | Option.none => Option.none) else Option.none))

@[expose] public def decodeModule (bs : List (Nat)) : Option (WasmModule) := (if natListEq (listTake (Nat) (8) (bs)) (wasmHeader) then (let r0 : List (Nat) := listDrop (Nat) (8) (bs); (match decodeSection (1) (r0) with | Option.some s1 => (match s1 with | BytesBytes.mk typePay r1 => (match typePay with | List.cons t0 tRest => (if (Nat.beq (t0) (1)) then (match tRest with | List.cons t1 tr => (if (Nat.beq (t1) (96)) then (match decodeULEB128 (tr) with | Option.some nb => (match nb with | NatBytes.mk wp tr1 => (if (if (Nat.blt (0) (wp)) then natListEq (tr1) (listAppend (Nat) (listReplicateNat (wp) (127)) ((1 :: (127 :: ([] : List (Nat)))))) else false) then (let np : Nat := (LexLeanRuntime.subtract (wp) (1) : Nat); (match decodeSection (3) (r1) with | Option.some s3 => (match s3 with | BytesBytes.mk funcPay r2 => (if natListEq (funcPay) ((1 :: (0 :: ([] : List (Nat))))) then (match decodeSection (5) (r2) with | Option.some s5 => (match s5 with | BytesBytes.mk memPay r2m => (match memPay with | List.cons m0 mRest => (if (Nat.beq (m0) (1)) then (match mRest with | List.cons m1 mr => (if (Nat.beq (m1) (0)) then (match decodeULEB128 (mr) with | Option.some nbm => (match nbm with | NatBytes.mk mp mr1 => (match mr1 with | List.nil => (if (Nat.blt (0) (mp)) then (match decodeSection (7) (r2m) with | Option.some s7 => (match s7 with | BytesBytes.mk expPay r3 => (if natListEq (expPay) ((2 :: (1 :: (102 :: (0 :: (0 :: (3 :: (109 :: (101 :: (109 :: (2 :: (0 :: ([] : List (Nat)))))))))))))) then (match decodeSection (10) (r3) with | Option.some s10 => (match s10 with | BytesBytes.mk codePay r4 => (match r4 with | List.nil => (match codePay with | List.cons c0 cr => (if (Nat.beq (c0) (1)) then (match decodeULEB128 (cr) with | Option.some nb2 => (match nb2 with | NatBytes.mk bodyLen cr1 => (if (Nat.beq (listLen (Nat) (cr1)) (bodyLen)) then (match cr1 with | List.cons lTag lr => (if (Nat.beq (lTag) (0)) then (match decodeInstrsAux ((listLen (Nat) (lr) + 1)) (lr) with | Option.some ib => (match ib with | InstrsBytes.mk body rem => (if natListEq (rem) ((11 :: ([] : List (Nat)))) then Option.some (({ numParams := np, numExtraLocals := 0, memPages := mp, body := body } : WasmModule)) else Option.none)) | Option.none => Option.none) else (if (Nat.beq (lTag) (1)) then (match decodeULEB128 (lr) with | Option.some nb3 => (match nb3 with | NatBytes.mk nl lRest => (match lRest with | List.cons vt bodyBytes => (if (if (Nat.beq (vt) (127)) then (Nat.blt (0) (nl)) else false) then (match decodeInstrsAux ((listLen (Nat) (bodyBytes) + 1)) (bodyBytes) with | Option.some ib => (match ib with | InstrsBytes.mk body rem => (if natListEq (rem) ((11 :: ([] : List (Nat)))) then Option.some (({ numParams := np, numExtraLocals := nl, memPages := mp, body := body } : WasmModule)) else Option.none)) | Option.none => Option.none) else Option.none) | List.nil => Option.none)) | Option.none => Option.none) else Option.none)) | List.nil => Option.none) else Option.none)) | Option.none => Option.none) else Option.none) | List.nil => Option.none) | List.cons _ _ => Option.none)) | Option.none => Option.none) else Option.none)) | Option.none => Option.none) else Option.none) | List.cons _ _ => Option.none)) | Option.none => Option.none) else Option.none) | List.nil => Option.none) else Option.none) | List.nil => Option.none)) | Option.none => Option.none) else Option.none)) | Option.none => Option.none)) else Option.none)) | Option.none => Option.none) else Option.none) | List.nil => Option.none) else Option.none) | List.nil => Option.none)) | Option.none => Option.none)) else Option.none)

@[expose] public def simpleBinWasm (op : BinOp) : Option (Instr) := (match op with | BinOp.checkedDiv => Option.some (Instr.i32DivU) | BinOp.checkedRem => Option.some (Instr.i32RemU) | BinOp.eqU32 => Option.some (Instr.i32Eq) | BinOp.neU32 => Option.some (Instr.i32Ne) | BinOp.ltU32 => Option.some (Instr.i32LtU) | BinOp.leU32 => Option.some (Instr.i32LeU) | BinOp.gtU32 => Option.some (Instr.i32GtU) | BinOp.geU32 => Option.some (Instr.i32GeU) | BinOp.andBool => Option.some (Instr.i32And) | BinOp.orBool => Option.some (Instr.i32Or) | BinOp.checkedAdd => Option.none | BinOp.checkedSub => Option.none | BinOp.checkedMul => Option.none)

@[expose] public def maxLetDepth : (e : SrcExpr) -> Nat
  | SrcExpr.constU32 _ => 0
  | SrcExpr.constBool _ => 0
  | SrcExpr.var _ => 0
  | SrcExpr.letE rhs body => natMax (maxLetDepth (rhs)) ((1 + maxLetDepth (body)))
  | SrcExpr.ifE c t f => natMax (maxLetDepth (c)) (natMax (maxLetDepth (t)) (maxLetDepth (f)))
  | SrcExpr.notE s => maxLetDepth (s)
  | SrcExpr.binE _ l r => natMax (maxLetDepth (l)) (maxLetDepth (r))
  | SrcExpr.memLen => 0
  | SrcExpr.loadByte idxE => maxLetDepth (idxE)

@[expose] public def requiredTotalLocals : (letLimit : Nat) -> (c : Cert) -> Nat
  | letLimit, Cert.cConstU32 => letLimit
  | letLimit, Cert.cConstBool => letLimit
  | letLimit, Cert.cVar => letLimit
  | letLimit, Cert.cConstFold _ => letLimit
  | letLimit, Cert.cConstTrap => letLimit
  | letLimit, Cert.cLet cR cB => natMax (requiredTotalLocals (letLimit) (cR)) (requiredTotalLocals (letLimit) (cB))
  | letLimit, Cert.cIf cC cT cE => natMax (requiredTotalLocals (letLimit) (cC)) (natMax (requiredTotalLocals (letLimit) (cT)) (requiredTotalLocals (letLimit) (cE)))
  | letLimit, Cert.cNot cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cAddZeroRight cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cAddZeroLeft cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cSubZero cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cMulOneRight cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cMulOneLeft cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cIfConstTrue cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cIfConstFalse cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cDoubleNot cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cIfTrueVar cS => requiredTotalLocals (letLimit) (cS)
  | letLimit, Cert.cSimpleBin cL cR => natMax (requiredTotalLocals (letLimit) (cL)) (requiredTotalLocals (letLimit) (cR))
  | letLimit, Cert.cCheckedAdd _ _ t3 cL cR => natMax ((t3 + 1)) (natMax (requiredTotalLocals (letLimit) (cL)) (requiredTotalLocals (letLimit) (cR)))
  | letLimit, Cert.cCheckedSub _ t2 cL cR => natMax ((t2 + 1)) (natMax (requiredTotalLocals (letLimit) (cL)) (requiredTotalLocals (letLimit) (cR)))
  | letLimit, Cert.cCheckedMul _ t2 cL cR => natMax ((t2 + 1)) (natMax (requiredTotalLocals (letLimit) (cL)) (requiredTotalLocals (letLimit) (cR)))
  | letLimit, Cert.cMemLen => letLimit
  | letLimit, Cert.cLoadByte t1 cIdx => natMax ((t1 + 1)) (requiredTotalLocals (letLimit) (cIdx))

@[expose] public def checkCert : (envLen : Nat) -> (letLimit : Nat) -> (scratchBase : Nat) -> (totalLocals : Nat) -> (e : SrcExpr) -> (cert : Cert) -> Option (List (Instr))
  | _envLen, _letLimit, _scratchBase, _totalLocals, e, Cert.cConstU32 => (match e with | SrcExpr.constU32 n => (if (Nat.blt (n) (u32Limit)) then Option.some ((Instr.i32Const (n) :: ([] : List (Instr)))) else Option.none) | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | _envLen, _letLimit, _scratchBase, _totalLocals, e, Cert.cConstBool => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool b => Option.some ((Instr.i32Const ((if b then 1 else 0)) :: ([] : List (Instr)))) | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, _letLimit, _scratchBase, _totalLocals, e, Cert.cVar => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var idx => (if (Nat.blt (idx) (envLen)) then Option.some ((Instr.localGet ((idx + 1)) :: ([] : List (Instr)))) else Option.none) | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cLet cR cB => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE rhs body => (if (Nat.blt ((envLen + 1)) (letLimit)) then (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (rhs) (cR) with | Option.some wR => (match checkCert ((envLen + 1)) (letLimit) (scratchBase) (totalLocals) (body) (cB) with | Option.some wB => Option.some (listAppend (Instr) (wR) ((Instr.localSet ((envLen + 1)) :: wB))) | Option.none => Option.none) | Option.none => Option.none) else Option.none) | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cIf cC cT cE => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE cond thn els => (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (cond) (cC) with | Option.some wC => (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (thn) (cT) with | Option.some wT => (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (els) (cE) with | Option.some wE => Option.some (listAppend (Instr) (wC) ((Instr.ifI32 (wT) (wE) :: ([] : List (Instr))))) | Option.none => Option.none) | Option.none => Option.none) | Option.none => Option.none) | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cNot cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE sub => (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (sub) (cS) with | Option.some wS => Option.some (listAppend (Instr) (wS) ((Instr.i32Eqz :: ([] : List (Instr))))) | Option.none => Option.none) | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cSimpleBin cL cR => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match simpleBinWasm (op) with | Option.some instr => (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (l) (cL) with | Option.some wL => (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (r) (cR) with | Option.some wR => Option.some (listAppend (Instr) (wL) (listAppend (Instr) (wR) ((instr :: ([] : List (Instr)))))) | Option.none => Option.none) | Option.none => Option.none) | Option.none => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cCheckedAdd t1 t2 t3 cL cR => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => (if (if (Nat.ble (scratchBase) (t1)) then (if (Nat.blt (t1) (t2)) then (if (Nat.blt (t2) (t3)) then (Nat.blt (t3) (totalLocals)) else false) else false) else false) then (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (l) (cL) with | Option.some wL => (match checkCert (envLen) (letLimit) ((t1 + 1)) (totalLocals) (r) (cR) with | Option.some wR => Option.some (listAppend (Instr) (wL) ((Instr.localSet (t1) :: listAppend (Instr) (wR) ((Instr.localSet (t2) :: (Instr.localGet (t1) :: (Instr.localGet (t2) :: (Instr.i32Add :: (Instr.localSet (t3) :: (Instr.localGet (t3) :: (Instr.localGet (t1) :: (Instr.i32LtU :: (Instr.ifVoid ((Instr.unreachable :: ([] : List (Instr)))) :: (Instr.localGet (t3) :: ([] : List (Instr)))))))))))))))) | Option.none => Option.none) | Option.none => Option.none) else Option.none) | BinOp.checkedSub => Option.none | BinOp.checkedMul => Option.none | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cCheckedSub t1 t2 cL cR => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => Option.none | BinOp.checkedSub => (if (if (Nat.ble (scratchBase) (t1)) then (if (Nat.blt (t1) (t2)) then (Nat.blt (t2) (totalLocals)) else false) else false) then (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (l) (cL) with | Option.some wL => (match checkCert (envLen) (letLimit) ((t1 + 1)) (totalLocals) (r) (cR) with | Option.some wR => Option.some (listAppend (Instr) (wL) ((Instr.localSet (t1) :: listAppend (Instr) (wR) ((Instr.localSet (t2) :: (Instr.localGet (t1) :: (Instr.localGet (t2) :: (Instr.i32LtU :: (Instr.ifVoid ((Instr.unreachable :: ([] : List (Instr)))) :: (Instr.localGet (t1) :: (Instr.localGet (t2) :: (Instr.i32Sub :: ([] : List (Instr)))))))))))))) | Option.none => Option.none) | Option.none => Option.none) else Option.none) | BinOp.checkedMul => Option.none | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cCheckedMul t1 t2 cL cR => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => Option.none | BinOp.checkedSub => Option.none | BinOp.checkedMul => (if (if (Nat.ble (scratchBase) (t1)) then (if (Nat.blt (t1) (t2)) then (Nat.blt (t2) (totalLocals)) else false) else false) then (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (l) (cL) with | Option.some wL => (match checkCert (envLen) (letLimit) ((t1 + 1)) (totalLocals) (r) (cR) with | Option.some wR => Option.some (listAppend (Instr) (wL) ((Instr.localSet (t1) :: listAppend (Instr) (wR) ((Instr.localSet (t2) :: (Instr.localGet (t1) :: (Instr.ifVoid ((Instr.i32Const (u32Max) :: (Instr.localGet (t1) :: (Instr.i32DivU :: (Instr.localGet (t2) :: (Instr.i32LtU :: (Instr.ifVoid ((Instr.unreachable :: ([] : List (Instr)))) :: ([] : List (Instr))))))))) :: (Instr.localGet (t1) :: (Instr.localGet (t2) :: (Instr.i32Mul :: ([] : List (Instr)))))))))))) | Option.none => Option.none) | Option.none => Option.none) else Option.none) | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | _envLen, _letLimit, _scratchBase, _totalLocals, e, Cert.cConstFold n => (if (if isClosed (e) then (Nat.blt (n) (u32Limit)) else false) then (match evalExpr (([] : List (Nat))) (([] : List (Val))) (e) with | Outcome.val v => (match v with | Val.u32 k => (if (Nat.beq (k) (n)) then Option.some ((Instr.i32Const (n) :: ([] : List (Instr)))) else Option.none) | Val.b b => (if (Nat.beq ((if b then 1 else 0)) (n)) then Option.some ((Instr.i32Const (n) :: ([] : List (Instr)))) else Option.none)) | Outcome.trap => Option.none | Outcome.stuck => Option.none) else Option.none)
  | _envLen, _letLimit, _scratchBase, _totalLocals, e, Cert.cConstTrap => (if isClosed (e) then (match evalExpr (([] : List (Nat))) (([] : List (Val))) (e) with | Outcome.trap => Option.some ((Instr.unreachable :: ([] : List (Instr)))) | Outcome.val _ => Option.none | Outcome.stuck => Option.none) else Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cAddZeroRight cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => (match r with | SrcExpr.constU32 z => (if (Nat.beq (z) (0)) then checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (l) (cS) else Option.none) | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | BinOp.checkedSub => Option.none | BinOp.checkedMul => Option.none | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cAddZeroLeft cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => (match l with | SrcExpr.constU32 z => (if (Nat.beq (z) (0)) then checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (r) (cS) else Option.none) | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | BinOp.checkedSub => Option.none | BinOp.checkedMul => Option.none | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cSubZero cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => Option.none | BinOp.checkedSub => (match r with | SrcExpr.constU32 z => (if (Nat.beq (z) (0)) then checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (l) (cS) else Option.none) | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | BinOp.checkedMul => Option.none | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cMulOneRight cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => Option.none | BinOp.checkedSub => Option.none | BinOp.checkedMul => (match r with | SrcExpr.constU32 o => (if (Nat.beq (o) (1)) then checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (l) (cS) else Option.none) | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cMulOneLeft cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE op l r => (match op with | BinOp.checkedAdd => Option.none | BinOp.checkedSub => Option.none | BinOp.checkedMul => (match l with | SrcExpr.constU32 o => (if (Nat.beq (o) (1)) then checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (r) (cS) else Option.none) | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | BinOp.checkedDiv => Option.none | BinOp.checkedRem => Option.none | BinOp.eqU32 => Option.none | BinOp.neU32 => Option.none | BinOp.ltU32 => Option.none | BinOp.leU32 => Option.none | BinOp.gtU32 => Option.none | BinOp.geU32 => Option.none | BinOp.andBool => Option.none | BinOp.orBool => Option.none) | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cIfConstTrue cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE cond thn _ => (match cond with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool b => (if b then checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (thn) (cS) else Option.none) | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cIfConstFalse cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE cond _ els => (match cond with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool b => (if b then Option.none else checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (els) (cS)) | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cDoubleNot cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE inner => (match inner with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE sub => checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (sub) (cS) | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cIfTrueVar cS => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE cond thn els => (match thn with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool b1 => (if b1 then (match els with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var idx => (if (Nat.blt (idx) (envLen)) then (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (cond) (cS) with | Option.some wC => Option.some (listAppend (Instr) (wC) ((Instr.localGet ((idx + 1)) :: (Instr.i32Or :: ([] : List (Instr)))))) | Option.none => Option.none) else Option.none) | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) else Option.none) | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none) | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte _ => Option.none)
  | _envLen, _letLimit, _scratchBase, _totalLocals, e, Cert.cMemLen => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.some ((Instr.localGet (0) :: ([] : List (Instr)))) | SrcExpr.loadByte _ => Option.none)
  | envLen, letLimit, scratchBase, totalLocals, e, Cert.cLoadByte t1 cIdx => (match e with | SrcExpr.constU32 _ => Option.none | SrcExpr.constBool _ => Option.none | SrcExpr.var _ => Option.none | SrcExpr.letE _ _ => Option.none | SrcExpr.ifE _ _ _ => Option.none | SrcExpr.notE _ => Option.none | SrcExpr.binE _ _ _ => Option.none | SrcExpr.memLen => Option.none | SrcExpr.loadByte idxE => (if (if (Nat.ble (scratchBase) (t1)) then (Nat.blt (t1) (totalLocals)) else false) then (match checkCert (envLen) (letLimit) (scratchBase) (totalLocals) (idxE) (cIdx) with | Option.some wIdx => Option.some (listAppend (Instr) (wIdx) ((Instr.localSet (t1) :: (Instr.localGet (t1) :: (Instr.localGet (0) :: (Instr.i32GeU :: (Instr.ifVoid ((Instr.unreachable :: ([] : List (Instr)))) :: (Instr.localGet (t1) :: (Instr.i32Load8U :: ([] : List (Instr))))))))))) | Option.none => Option.none) else Option.none))
termination_by structural _ _ _ _ _ cert => cert

@[expose] public def checkModule (src : SrcFunc) (m : WasmModule) (cert : Cert) : Bool := (let totalLocals : Nat := ((1 + (m).numParams) + (m).numExtraLocals); (let letLimit : Nat := ((1 + listLen (SrcType) ((src).paramTypes)) + maxLetDepth ((src).body)); (if (if (Nat.beq ((m).numParams) (listLen (SrcType) ((src).paramTypes))) then (if (Nat.blt (0) ((m).memPages)) then (Nat.beq (totalLocals) (requiredTotalLocals (letLimit) (cert))) else false) else false) then (match typeOf ((src).paramTypes) ((src).body) with | Option.some rt => (if srcTypeEq (rt) ((src).retType) then (match checkCert (listLen (SrcType) ((src).paramTypes)) (letLimit) (letLimit) (totalLocals) ((src).body) (cert) with | Option.some expectedBody => instrsEqFuel (100000) ((m).body) (expectedBody) | Option.none => false) else false) | Option.none => false) else false)))

end OneCheckerWasm.WasmCheckerV21
