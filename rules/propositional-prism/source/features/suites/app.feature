Feature: app

  The unified proof checker and bijective converter in app/src/.

  @PRF-01 @build
  Scenario: Propositional step soundness holds for all truth values and worked examples pass
    Given the model in app/src/PropLogic.lex.tex
    When prism-code check verifies the propositional logic theorems
    Then every axiom and modus ponens rule preserves truth for all Nat truth values and worked examples pass

  @PRF-02 @build
  Scenario: Verdict gating and HK37 cache rules hold for all Nat flag combinations
    Given the model in app/src/Verdict.lex.tex
    When prism-code check verifies the verdict and cache theorems
    Then Proven and Refuted never coincide, zero flags never yield Proven, and verify bypasses cache

  @PRF-03 @build
  Scenario: Worked example formulas and derivations round trip across Metamath, Lean, and LexLean
    Given the model in app/src/Codec.lex.tex
    When prism-code check verifies the worked example codec theorems
    Then the worked examples round trip without loss

  @PRF-04 @build
  Scenario: Rule set dispatch enforces concrete classical and intuitionistic checkers
    Given the model in app/src/StepVerify.lex.tex
    When prism-code check verifies the step verification theorems
    Then unknown rule sets are refused and classical ax3 is rejected under intuitionistic rules

  @PRF-05 @build
  Scenario: Proof token codec round trips for all Nat triples and worked example descriptor checks pass
    Given the model in app/src/Descriptor.lex.tex
    When prism-code check verifies the descriptor theorems
    Then token encoding round trips for all Nat triples and worked example invalid descriptors are refused

  @PRF-06 @build @rejects
  Scenario: Every request follows dispatch and unknown commands are refused
    Given the model in app/src/App.lex.tex
    When prism-code check proves App.every_answer_follows_dispatch
    Then unrecognized commands return the registered usage refusal

  @PRF-07 @open
  Scenario: General structural induction theorems remain open under prism-code 0.12.0
    Given prism-code 0.12.0 reports proof kind induction is not covered here yet
    When general soundness and round trip theorems over recursive Wff and Deriv are attempted
    Then they are recorded honestly as open rather than overclaimed

  @PRF-08 @build
  Scenario: Wrapper binding accepts only matching recomputed kappas and the running checker, and returns only the checked proof verdict
    Given the model in app/src/App.lex.tex
    When prism-code check verifies App theorems
    Then the registered guarantee holds

  @PRF-09 @build
  Scenario: The store accepts a wrapped checker only when it is the running checker, independent of the caller allow list
    Given the model in app/src/StepVerify.lex.tex
    When prism-code check verifies StepVerify theorems
    Then the registered guarantee holds

  @PRF-10 @build
  Scenario: Worked example Metamath w3a and w3o formulas read as three way conjunction and disjunction, and malformed ones are refused
    Given the model in app/src/Codec.lex.tex
    When prism-code check verifies Codec theorems
    Then the registered guarantee holds
