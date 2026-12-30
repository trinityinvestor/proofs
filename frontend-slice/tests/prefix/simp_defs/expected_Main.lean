module
public import Init
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace LanguageTwelve.Main

@[expose] public def inc (n : Nat) : Nat := (n + 1)

public theorem inc_def (n : Nat) : (inc (n) = (n + 1)) := by
  simp only [inc]

end LanguageTwelve.Main
