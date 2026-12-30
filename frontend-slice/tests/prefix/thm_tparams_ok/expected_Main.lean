module
public import Init
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace LanguageTwelve.Main

public theorem poly_id (A : Type) (x : A) : (x = x) := by
  rfl

end LanguageTwelve.Main
