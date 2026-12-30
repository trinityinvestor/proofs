module
public import Init
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace LanguageTwelve.Main

@[expose] public def idNat (n : Nat) : Nat := n

end LanguageTwelve.Main
