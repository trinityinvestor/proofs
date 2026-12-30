module
public import Init
namespace LexLeanRuntime

@[expose] public def multiply (a b : Nat) : Nat := a * b
@[expose] public def subtract (a b : Nat) : Nat := a - b
@[expose] public def quotient (a b d : Nat) : Nat := if b == 0 then d else a / b
@[expose] public def remainder (a b d : Nat) : Nat := if b == 0 then d else a % b

end LexLeanRuntime
