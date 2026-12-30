module
public import Init
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace LanguageTwelve.Main

public theorem both_refl (n : Nat) : ((n = n) /\ ((n + 1) = (n + 1))) := by
  constructor
  ·
    rfl
  ·
    congr 1

end LanguageTwelve.Main
