module
public import Init
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option linter.constructorNameAsVariable false
namespace LanguageTwelve.Main

public theorem boolId (b : Bool) : ((if b then true else false) = b) := by
  cases b with
  | false =>
    rfl
  | true =>
    rfl

end LanguageTwelve.Main
