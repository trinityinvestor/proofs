# Example: Citing Mathlib Theorems in LexLean

This LexLean project cites three Mathlib theorems without installing Mathlib: `imp_iff_not_or`, `not_and_or` and `not_imp_not`. It also proves one new theorem, `use-cited-de-morgan-swapped`, which shows that for every proposition p and q, not (p and q) implies not q or not p, from the cited `not_and_or`.

The glossary entries that name the cited theorems are in `glossary/cite.mathlib`.

Build the cited modules first, from the plug in folder:

```bash
node cite.mjs --all
```

Then verify this project:

```bash
cd example
lexlean lock
lexlean verify
```

See the README in the plug in folder for details and limits.
