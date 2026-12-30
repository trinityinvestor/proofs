# Mathlib Citation Plug In for LexLean

This plug in lets you cite three Mathlib theorems in a LexLean document and verify that document, with Lean v4.32.2 and the LexLean release/v0.5 compiler, but without installing Mathlib.

## Why

A theorem from a large library is usually trusted by name, or the whole library is downloaded and rebuilt. Here each piece of each proof is shipped as a small object named by its content address, so you can fetch only what the cited theorems need and check every byte yourself.

## How

Every object is addressed by its kappa:

```
kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x))
```

There is no envelope around the bytes. Every object is rehashed each time it is used, and a missing or changed object is refused.

A kappa shows that a piece is unchanged. It does not by itself make a proof valid. Lean's kernel check is what makes the proof valid: the pieces are reassembled, replayed by the Lean kernel into `UORSlice.Explicit`, exported again as `Mathlib.Logic.Basic`, and both modules are replayed again by `leanchecker`. The slice builder also compares every declaration that Lean core already has with the installed Lean core, and refuses with `CORE MISMATCH` if one differs.

All files are read from the local `objects` folder. No server is needed.

## What Is Shipped

| Theorem | Statement | Proof kappa | Statement kappa | Closure |
|---|---|---|---|---|
| `imp_iff_not_or` | For every proposition a and b, a implies b if and only if not a or b | `blake3:b74c55e7c84576160ce5856191ce0fe35bf5c83d2a5a69e24e273645fbb8bdd2` | `blake3:954dc99a2487df8c6eb244f8cd42f0b8806a154873d5976159c41ec704d3473e` | 129 objects |
| `not_and_or` | For every proposition a and b, not (a and b) if and only if not a or not b | `blake3:8e46e570a4a59cb39a0bebbde2d8f21e28f3508ddde34bb9babf1271cd9c568f` | `blake3:36de45f5e48f32dc1f5192b8231f7af56d841e8b5e8493cc1a1ea49ba6c6677c` | 132 objects |
| `not_imp_not` | For every proposition a and b, not a implies not b if and only if b implies a | `blake3:da6bb2c0743c8f3587704cba1ea1874cd8e43822ab99bec39da519d9e0fb4b63` | `blake3:1040a5323ebad9054babdd3e02a38aaec7213fb3c380ebf2f17389565a2ba262` | 126 objects |

The three closures share 148 objects, 256411 bytes in total.

## Files

1. `objects/`: the 148 objects, each file named by the hex part of its kappa.
2. `manifest.json`: every object with its kappa, size, kind and names, the three theorems, and the closure of each theorem.
3. `citations.json`: the three theorems with their proof and statement kappas.
4. `cite.mjs`: reads, rehashes, checks and reassembles the objects, builds the two Lean modules and runs `leanchecker`. `check.mjs` does the hash and closure checks without Lean.
5. `lib/`: BLAKE3, the kappa rule and the reassembly code.
6. `lean/SliceToOleanModule.lean`: the slice builder run by Lean.
7. `example/`: a LexLean project with its glossaries. It cites the three theorems and proves one new theorem from `not_and_or`.
8. `tests/run-tests.mjs`: the tests.
9. `NOTICE.md`, `FILES_AND_LICENCES.md`, `LICENSE-APACHE`: origin and licence of the shipped content.

## Use It

You need Node.js 22 or newer. For the Lean steps you need Lean v4.32.2 with `leanchecker`. For the last step you need the LexLean release/v0.5 compiler. Lean and LexLean are found on PATH, or given with the lean and lexlean options.

Check the objects without Lean:

```bash
node tests/run-tests.mjs
```

Build the cited modules for all three theorems:

```bash
node cite.mjs --all
```

Or one theorem, by name or by proof kappa:

```bash
node cite.mjs not_and_or
node cite.mjs blake3:8e46e570a4a59cb39a0bebbde2d8f21e28f3508ddde34bb9babf1271cd9c568f
```

Then verify the LexLean document:

```bash
cd example
lexlean lock
lexlean verify
```

LexLean finds Lean under `$ELAN_HOME/toolchains` or `$HOME/.elan/toolchains`. The test runner sets `ELAN_HOME` from the Lean you chose when it is an elan toolchain. If you run `lexlean verify` yourself and Lean is an elan toolchain outside your home folder, set `ELAN_HOME` to the folder that contains `toolchains`.

## Tests

Tests without Lean:

1. Hash check of all 148 objects, plus the BLAKE3 value of `abc`.
2. Closure check for each of the three theorems against the manifest.
3. Control: a wrong proof kappa is refused with `MISSING piece`.
4. Control: an object with one altered byte is refused with `KAPPA MISMATCH`.
5. Control: an altered statement kappa is refused with `STATEMENT MISMATCH`.
6. Control: a missing piece is refused with `MISSING piece`.

Tests with Lean and LexLean:

1. `cite.mjs --all`: full citation and check with Lean.
2. Control: a core declaration changed after reassembly is refused with `CORE MISMATCH`.
3. `lexlean lock` and `lexlean verify` of the example.
4. Control: `lexlean verify` without the cited modules fails with `unknown module prefix 'Mathlib'`.

If Lean or LexLean is missing, those tests print `NOT RUN` with the reason. They never print PASS.

## Limits

1. Only three theorems are shipped.
2. The example needs the LexLean 0.5 development version (branch release/v0.5). The current LexLean release does not support these citations.
3. Citing other Mathlib theorems needs the full object store, which is not public yet.
4. The Mathlib content comes from Mathlib v4.32.1, which was built with Lean v4.32.1. The check here runs with Lean v4.32.2.
5. The Lean check shows that the cited theorems hold in Lean. The match between the shipped objects and the Mathlib source is checked by recomputing kappas against the manifest, not proved.
