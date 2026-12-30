# Notice

## Mathlib

The objects in `objects/` were produced from Mathlib, https://github.com/leanprover-community/mathlib4, tag v4.32.1, commit 520045ab14e26149ee970e2e617ca04b09bde5d6, built with leanprover/lean4:v4.32.1.

Mathlib is copyright The Mathlib Community and licensed under the Apache License, Version 2.0. See LICENSE-APACHE.

The three cited theorems are declared in `Mathlib/Logic/Basic.lean`:

| Theorem | Source file | Authors named in the file |
|---|---|---|
| `imp_iff_not_or` | Mathlib/Logic/Basic.lean | Jeremy Avigad, Leonardo de Moura |
| `not_and_or` | Mathlib/Logic/Basic.lean | Jeremy Avigad, Leonardo de Moura |
| `not_imp_not` | Mathlib/Logic/Basic.lean | Jeremy Avigad, Leonardo de Moura |

The file header reads: Copyright (c) 2016 Jeremy Avigad. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE.

## Dependencies

The proof closures of the three theorems contain 148 objects: 48 theorems, 38 definitions, 11 inductive groups, 3 axioms, 1 quotient group and 47 statement objects. Apart from the three cited Mathlib theorems, the named declarations in these closures are declarations of Lean core (for example `Classical.choice`, `propext`, `Quot.sound`, `Classical.em`, `Iff`, `And`, `Or` and `Decidable`). Lean 4 is licensed under the Apache License, Version 2.0, https://github.com/leanprover/lean4.

The objects are a transformed export of Lean declarations (lean4export format, split into content addressed pieces). They are not the original source files.

## No Endorsement

This plug in is not endorsed or sponsored by the Mathlib Community, the Lean FRO or the Lean project.
