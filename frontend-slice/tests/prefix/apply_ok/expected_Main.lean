module
public import Init
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace LanguageTwelve.Main

public theorem base_eq (n : Nat) : (n = n) := by
  rfl

public theorem use_base (n : Nat) : (n = n) := by
  exact base_eq (n)

end LanguageTwelve.Main
