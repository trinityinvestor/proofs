# Everyday Logic Proof Tool

This folder holds the everyday logic proof tool (`uor/rule/prism_prop/1`). It checks formulas of propositional logic, the logic of statements joined by "and", "or", "not" and "implies". Every answer from this tool is labelled `tested`. The tool has no machine checked proof of soundness for this build.

## Try it

With no proof, the tool tries every combination of true and false:

```bash
node bin/proofs.mjs "p -> p"
node bin/proofs.mjs "p -> q"
```

With a derivation, the tool checks that derivation against the claim:

```bash
node bin/proofs.mjs "(imp p (imp q p))" --proof "(ax1 p q)"
node bin/proofs.mjs rules/propositional-prism/examples/proven.uor.json
```

A JSON bundle has `kind` set to `propositional`, a `claim` string, and an optional `proof` string.

## Rule sets

1. **Classical.** `rules-prop-classical.txt` describes classical propositional logic. It has the axioms ax1, ax2 and ax3, the definitions of iff, or and and, and modus ponens. Without a derivation, the tool decides a formula with a truth table, which is classical. A supplied derivation is checked against these rules.
2. **Intuitionistic.** `rules-intuitionistic-heyting.txt` describes intuitionistic propositional logic. It keeps ax1, ax2 and modus ponens, and refuses ax3 and the classical definitions. The LexLean source can check a derivation against these rules, but this command line tool checks derivations against the classical rules only. In a test, a wrapper that named the intuitionistic rules was answered UNDECIDED.

## Addresses

`kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x))`. The printed claim kappa is the kappa of the claim text exactly as given. A wrapper instead names the canonical form of the claim and the canonical derivation. A kappa shows that bytes are unchanged. It does not show that a claim is true.

A wrapper bundle adds `wrapper`, `claimKappa` and `proofKappa` to `claim` and `proof`. The adapter hashes the canonical claim and proof bytes, and the model compares those values with the wrapper and with the supplied kappas.

## Files

1. `proof-tool-prism.holo` holds the compiled checker and its LexLean sources. It is the full build with the browser page removed, because the command line tool does not use the page. `remove-page.mjs` makes this file from the full build.
2. `source/` holds the readable LexLean source and everything needed to rebuild. See `source/REBUILD.md`.
3. `UOR_PRISM_HOLO` selects another checker file. The checker identity changes with its bytes.

Without a checker file, a propositional bundle answers UNDECIDED with reason `PRISM_SLOT_EMPTY`, and other inline text keeps the answer it had before this tool was added.

## Limits

1. Truth tables cover at most six different variables. Larger formulas answer UNDECIDED.
2. A request longer than 16,384 bytes answers UNDECIDED.
3. The prefixed forms read here are `( w3a a b c )` and `( w3o a b c )`. The usual Metamath spelling with three formulas joined by `/\` or `\/` inside parentheses is also read.
4. This checker has no machine checked proof of soundness for this build, so its answers are labelled tested.
