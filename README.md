# Proofs Preview: One Small Content Addressed Checker

This is an independent preview maintained in a personal repository. It is not an official LexLean release.

## Why

Proof assistants, compilers and automated agents produce claims that someone else needs to trust. Rechecking everything after every edit is slow. Trusting a saved result by file name is unsafe, because a file name does not show that the bytes or the checker stayed the same.

This preview uses one small core. Every piece of content, such as a claim, a proof, a file, a rule or a checker, is addressed by its κ, the plain BLAKE3 hash of its exact bytes. Anyone can check an object by recomputing its κ. A small record `{ rule, inputs, output }` names every input by its κ. Because the address depends on the exact content and the exact code of the checker, unchanged work can be reused and any altered byte is refused.

## What It Does

1. **One address rule.** `kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x))`. The string `abc` hashes to `blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85`, the same value as in LexLean and PrismPM.
2. **Strict kind separation.** Every read says whether it expects plain content or a record. Content is never read as a record just because it parses as one.
3. **Pluggable rules.** A language joins by registering a rule, without changing the core. This preview ships a propositional CNF rule (resolution proofs and counterexamples, no variable limit, plus DIMACS claims with LRAT proofs or models), a Metamath rule that runs with Node.js only, and an everyday logic proof tool for formulas of propositional logic, labelled tested (see Everyday Logic Proof Tool below).
4. **Checker identity from code.** A checker's κ is the κ of the exact code that runs: for JavaScript, the module and every module it imports; for a compiled runner, the exact binary. Changing one byte of that code changes the κ, so old saved results are not reused.
5. **Honest labels.** "rule proved" needs a proof record: the κ of the exact Lean source, the statement names, the Lean version, the exit code and the axioms. Without a valid record the label is "tested". The Lean proof is about the Lean function. The JavaScript that runs is a tested equivalent of it, so the label is `rule proved, runner tested`, never plain `proved`.
6. **Local saved results.** A repeated check can be answered from results saved by this machine, protected by a secret that stays on this machine. Before a saved answer is reused, the claim, proof and rule bytes are hashed again. Saved results are off when `CI=true` or the no cache option is used.

This work builds on open source work from the UOR Foundation (https://github.com/UOR-Foundation), including LexLean (https://github.com/UOR-Foundation/lexlean) and PrismPM (https://github.com/UOR-Foundation/prismpm).

## Run It

You need **Node.js 22 or newer**. No npm packages are needed.

```bash
git clone https://github.com/trinityinvestor/proofs.git
cd proofs
node bin/proofs.mjs examples/unsat-3var.uor.json
```

Run the same command again to see the saved result used. Run every test with:

```bash
npm test
```

A Metamath file works with Node.js only:

```bash
node bin/proofs.mjs examples/demo-id.mm
```

Metamath is a language for writing mathematical proofs as text files. This preview checks files written in that language.

Exit codes: 0 when an answer is printed, 2 for a usage error, and 3 when the check did not finish within the time limit. In that last case the tool prints UNDECIDED with the reason, and this does not say whether the claim is true or false. The limit is 120000 milliseconds by default. Set `UOR_PROOFS_TIMEOUT_MS` to change it, or to 0 to switch the limit off.

### Everyday Logic Proof Tool

The everyday logic proof tool checks formulas of propositional logic, the logic of statements joined by "and", "or", "not" and "implies". Every answer from it is labelled `tested`.

```bash
node bin/proofs.mjs "p -> p"
node bin/proofs.mjs "p -> q"
node bin/proofs.mjs "Nat.avg_comm"
```

To check a derivation instead of a truth table, add `--proof`:

```bash
node bin/proofs.mjs "(imp p (imp q p))" --proof "(ax1 p q)"
```

Without a derivation, the tool tries every combination of true and false. It does this for formulas with at most six different variables. A formula with more than six different variables answers UNDECIDED.

The tool knows two rule sets for derivations:

1. **Classical.** The usual rules of propositional logic, including the axiom that turns a double negation back into the statement. Truth tables are classical. The command line tool checks a supplied derivation against these rules.
2. **Intuitionistic.** A smaller set of rules that does not include that axiom. The LexLean source can check a derivation against these rules, but this command line tool checks derivations against the classical rules only. A wrapper that named the intuitionistic rules was answered UNDECIDED in a test.

The two rule sets are written out in `rules/propositional-prism/rules-prop-classical.txt` and `rules/propositional-prism/rules-intuitionistic-heyting.txt`. More detail is in `rules/propositional-prism/SLOT.md`.

#### Try It

Each block below is the output of a real run.

PROVEN, `node bin/proofs.mjs "p -> p"`:

<!-- EXAMPLE prop_proven START -->
```text
Verdict:  PROVEN
Label:    tested
Reason:   This is always true. The tool tried every combination of true and false, and all of them made it true.
Claim k:  blake3:f6161dab2d969aecb2df5c6bf612c3fc5cd38385806546e7485d204c8aaa1e9d
Record k: blake3:341e1d1e8be253b980b393b7962922a667abbc668eb29adac0adbb8c52c49232
Reused:   no (fresh check)
```
<!-- EXAMPLE prop_proven END -->

REFUTED, `node bin/proofs.mjs "p -> q"`:

<!-- EXAMPLE prop_refuted START -->
```text
Verdict:  REFUTED
Label:    tested
Reason:   This is not always true. One case makes it false: p is true, q is false.
Claim k:  blake3:e6aa0987bf0fcb2e27ea0059319a1428bac34fc07fa818fd248ecca0cdc25b26
Record k: blake3:501ada1d89595a27bcbf6c3060bc3823ac681bb584a744c36db13793b4a6386c
Reused:   no (fresh check)
```
<!-- EXAMPLE prop_refuted END -->

UNDECIDED, `node bin/proofs.mjs "Nat.avg_comm"`:

<!-- EXAMPLE prop_undecided START -->
```text
Verdict:  UNDECIDED
Label:    tested
Reason:   This tool can't check arithmetic or this notation yet, so this answer does not say whether your claim is true or false. Try a basic logic formula such as p → p.
Claim k:  blake3:db5cf0428df17d7577e0c2f15def92e10d911b1cdd9825012974c2e1387ea3c9
Record k: blake3:2f0525d5e9e841d49982f92ced1a860f8eee1b8a0da1ece9b6cd70098ae818e4
Reused:   no (fresh check)
```
<!-- EXAMPLE prop_undecided END -->

PROVEN from a derivation, `node bin/proofs.mjs rules/propositional-prism/examples/proven.uor.json`:

<!-- EXAMPLE prop_proof START -->
```text
Verdict:  PROVEN
Label:    tested
Reason:   This is true. The tool checked every step of the proof you supplied, and all of them follow the rules.
Claim k:  blake3:61f667717b61138a99617dc5a7a459ba5b21685ab887887e80b6357d9081d3f7
Record k: blake3:b914e13274a08d721a17ea4b84f653a208a53c5487febecf3b9adfc86e800d4d
Reused:   no (fresh check)
```
<!-- EXAMPLE prop_proof END -->

### DIMACS and LRAT

The existing CNF rule also accepts a DIMACS file with a text or binary LRAT proof, or a model. Build its native runner with Lean 4 (v4.32.2):

```bash
node rules/sat/build.mjs
node bin/proofs.mjs rules/sat/examples/pigeonhole.cnf --proof rules/sat/examples/pigeonhole.lrat
```

DIMACS answers are labelled `tested`. PROVEN means the claim is unsatisfiable, not that the file is a well formed LRAT file. Without Lean 4 (v4.32.2) or without the built runner, a DIMACS check answers UNDECIDED. See `rules/sat/SLOT.md` for the limits.

### Optional Native Metamath Runner

If you have Lean 4 (v4.32.2), build the native runner with one command from the repository folder:

```bash
npm run build:metamath
```

This command builds the runner, rebuilds the Metamath soundness proof and replays that proof with `leanchecker`. It prints the κ of the binary. After that, the command line tool uses the native runner automatically for Metamath files. The checker's κ is the κ of the exact binary. To use Node.js even when the native runner is built, add `--node`:

```bash
node bin/proofs.mjs examples/demo-id.mm --node
```

The repository contains no compiled binary. The native runner reads the file and computes BLAKE3 in Lean. It does not call Node.js.

### What Needs Lean 4

1. **Node.js only:** the core, the command line tool, the CNF rule, the Metamath rule, the everyday logic proof tool, all tests and attack suites, and the safety checks.
2. **Lean 4 (v4.32.2):** building and using the DIMACS and LRAT checker, building the optional native Metamath runner, rechecking the Lean proofs in `core/lean-proofs/UniversalObject.lean` and `rules/metamath/lean-host/MmSoundness.lean`, and producing the proof records with `node scripts/proof-record.mjs produce`. The Metamath record needs both `lean` and `lake` on PATH. Without Lean, `node scripts/proof-record.mjs check` still checks the record fields and the source κs, and says the Lean rerun was not run.
3. **LexLean compiler:** rebuilding the models `core/model/App.lex.tex` and `rules/metamath/mm-lexlean/src/MmKernel.lex.tex`, or regenerating `rules/metamath/js/mm-kernel.generated.js`. With the LexLean compiler from the release/v0.5 line that supports the js std target, run:

   ```bash
   node scripts/generate-metamath-js.mjs /path/to/lexlean
   ```

   Add `--check` to compare the compiler output with the shipped file without writing anything. If either model changes, produce the proof records again with Lean.
4. **Rebuilding the everyday logic proof tool:** `prism-code` 0.12.0 and Lean 4 (v4.32.2). The steps and the expected kappas are in `rules/propositional-prism/source/REBUILD.md`.

## Example Output

Every block below is written by `node scripts/readme-examples.mjs` from a real run, and `npm test` fails if a block differs from a real run.

First run of `node bin/proofs.mjs examples/unsat-3var.uor.json`:

<!-- EXAMPLE unsat_first START -->
```text
Verdict:  PROVEN
Label:    rule proved, runner tested
Reason:   Binary resolution certificate derived the empty clause, proving the CNF formula unsatisfiable.
Claim k:  blake3:e89bc36aafb87e07666143ac1cc109bb80d1679f3492a591e0939c8491219a23
Record k: blake3:e7cb246046f3e31ed4f3bde3120011c50a4e9fdbbef23481b80562277c8d2261
Reused:   no (fresh check)
```
<!-- EXAMPLE unsat_first END -->

Second run of the same command, answered from this machine's saved result:

<!-- EXAMPLE unsat_second START -->
```text
Verdict:  PROVEN
Label:    rule proved, runner tested
Reason:   Answered from local verified saved result matching the exact claim, rule, checker, and evidence kappas.
Claim k:  blake3:e89bc36aafb87e07666143ac1cc109bb80d1679f3492a591e0939c8491219a23
Record k: blake3:e7cb246046f3e31ed4f3bde3120011c50a4e9fdbbef23481b80562277c8d2261
Reused:   yes (local saved result)
```
<!-- EXAMPLE unsat_second END -->

Counterexample, `node bin/proofs.mjs examples/sat-3var-cex.uor.json`:

<!-- EXAMPLE sat_cex START -->
```text
Verdict:  REFUTED
Label:    rule proved, runner tested
Reason:   Counterexample assignment satisfies every clause, refuting the unsatisfiability claim.
Claim k:  blake3:e8746d3830aa4e994463723e00021d23c82ec97c1fc45c4e9390bb5b9e80ba41
Record k: blake3:a15b7bfad897f759de7d1a79d14aefb87998070d2bd6334bcd2e47344a491785
Reused:   no (fresh check)
```
<!-- EXAMPLE sat_cex END -->

Metamath with Node.js, `node bin/proofs.mjs examples/demo-id.mm --node`:

<!-- EXAMPLE mm_demo START -->
```text
Verdict:  PROVEN
Label:    rule proved, runner tested
Reason:   Metamath checker verified every theorem proof in the database.
Claim k:  blake3:5b2006882ba756c787fe724376ffa814eec3045dc507153042355896032e374c
Record k: blake3:cf31539d0dac4ce5a27e40e830355e841f41d99c917a32da0c8cc938548ff113
Reused:   no (fresh check)
```
<!-- EXAMPLE mm_demo END -->

## What Is Proved, Tested, Assumed and Not Done

### Proved in Lean 4

1. **Record encoding:** `decode_encode`, `encode_decode` and `canonicalId_eq_iff` in `core/lean-proofs/UniversalObject.lean`.
2. **Kind separation:** `content_never_read_as_record`, `record_never_read_as_content`, `encoded_record_stored_as_content_never_read_as_record` and `readTyped_eq_some_iff`.
3. **Reuse:** `reuse_changed_key_misses`, `reuse_preserves_verdict` and `incremental_eq_full_rebuild`.
4. **CNF certificates:** `checkResProof_sound` and `checkCounterexample_sound`. The proof record for the CNF rule names these two statements.
5. **Metamath:** `checkDatabase_sound` in `rules/metamath/lean-host/MmSoundness.lean` covers a whole file as a list of statements, against an independent statement of Metamath's rules from the Metamath book. It uses only the axioms `propext` and `Quot.sound`. Also `checkTheorem_sound`, `question_mark_normal_never_ok` and `question_mark_compressed_never_ok`. The checker also refuses a `$e`, `$a` or `$p` statement that uses a variable without an active `$f`. The Metamath proof record is `rules/metamath/lean-host/metamath.proof-record.json`. If that record is missing or invalid, or if the soundness proof or a file listed in the record has changed, the Metamath label is `tested`.

### Tested, Not Proved

1. The JavaScript core and command line tool, including the attack suites.
2. That the JavaScript checkers give the same answers as the Lean functions the proofs are about.
3. How a Metamath text file becomes the list of statements that `checkDatabase_sound` is about. This includes tokenizing, comments, includes and turning names into numbers. This applies to both the JavaScript reader and the native Lean reader in `rules/metamath/lean-host/Main.lean`. Computing BLAKE3 hashes is also tested, not proved, in both JavaScript and Lean.
4. The JavaScript Metamath checker printed by the LexLean compiler from the LexLean model (js std target, which the compiler marks uncertified).
   1. A label contains any character other than an ASCII letter, an ASCII digit, an underscore, a hyphen or a period.
   2. A math symbol contains `$`.
   3. A label equals a constant or a variable declared anywhere in the database, before or after the label.
   4. A `$e`, `$a` or `$p` statement uses a variable that has no active `$f` statement.
   5. Two `$f` statements give the same variable different types, even in separate scopes.

   Such a file answers UNDECIDED.
5. The everyday logic proof tool in `rules/propositional-prism/`, including its compiled checker, the adapter that runs it and the reader of the checker file. Its Lean theorems are about parts of the model, and there is no machine checked soundness proof for the whole tool, so every answer from it is labelled `tested`.

### Measured Times

These times were measured for this preview on one Linux x64 machine with 8 cores and 16 GB of memory.

Each time is one run of the runner itself, without the command line tool. Other programs were using the same machine.

| File | Theorems | Native runner (seconds) | Node.js runner (seconds) | Result |
|---|---:|---:|---:|---|
| `demo0.mm` | 1 | 0.012 | 0.003 | Both accepted |
| `hol.mm` | 151 | 0.066 | 0.134 | Both accepted |
| `ql.mm` | 1140 | 0.327 | 0.526 | Both accepted |
| `set.mm` | 48699 | 53.184 | NOT RUN | Native runner accepted |

On the set of 94 rule files, the native runner and the Node.js runner gave the same accept or refuse result for 91. The other 3 contain include commands. In those cases the native runner refused the file, while the Node.js loader did not reject it. The command line tool gave the same verdict with both runners for 94 of the 94 files and refused every include.

NOT RUN for this preview: `set.mm` through the command line tool, `set.mm` with Node.js, `iset.mm`, `nf.mm` and the earlier large suites of randomly altered files. The native runner checks each file in sequence. A separate multi core runner is described below.

### Assumed

1. BLAKE3 collision resistance.
2. The Lean 4 kernel.
3. That the formal statements in the Lean files say what they are meant to say.
4. Node.js, the Lean compiler, the C toolchain and the operating system.
5. A κ shows that bytes have not changed. It does not by itself show that a claim is true.

### Limits

1. The everyday logic proof tool in `rules/propositional-prism/` is labelled tested, not proved. Without a derivation it checks formulas with at most six different variables. It checks derivations against the classical rules only.
2. Saved results are local to one machine. They are switched off if the secret file can be read by other users. Someone who can read the secret can forge saved results.
3. Checking the large Metamath library `set.mm` with Node.js was slow and used a lot of memory in the first preview. It was NOT RUN with Node.js for this preview. See `examples/FETCH_SET_MM.md`.
4. A Metamath file with no theorems, which includes a file cut off before its first theorem, answers UNDECIDED.
5. `set.mm` and Mathlib are not included.
6. The command line tool checks a Metamath file as a single file. A file that uses the include command `$[` answers UNDECIDED. The loader called directly can read includes, but it does not check every rule about where an include may appear or whether an included file ends with a complete statement.
7. This checker follows the Metamath book and refuses a variable whose `$f` type changes between scopes. It is stricter than the official Metamath program, which accepts such a change between separate scopes. It also follows the book and refuses a `$e` hypothesis that uses a variable without an active `$f`, even when no theorem uses that hypothesis; the official program accepted one such regression file.
8. Each push to `main` runs the tests in `.github/workflows/ci.yml` on Linux x64, Linux ARM, macOS and Windows with Node.js 22. For the third preview, Linux x64, Linux ARM and Windows passed in https://github.com/trinityinvestor/proofs/actions/runs/52686572672. macOS did not run there because GitHub had no machine free, so the comparison of the four systems was skipped. That workflow does not install Lean or the LexLean compiler, so the parts that need them print NOT RUN there. Before publishing, this fourth preview was tested on Linux x64 only. The fifth preview was also tested on Linux x64 only before publishing.
9. The WebAssembly checker with helper calls (V23) covers 32 bit whole numbers and booleans, helpers with one input, no recursion, and one memory page of 65536 bytes. Its proofs are about our own Lean model of WebAssembly. Agreement with real engines is tested in Node.js only. `npm test` runs the shipped subsets, not the full suites of 56000 cases.

## Fourth Preview: Five Added Parts

This preview adds five parts. None of them is needed to run the command line tool. Each part that needs Lean 4 or the LexLean compiler prints NOT RUN, with the reason, when that tool is missing.

### Mathlib Citation

`rules/mathlib-citation/` lets you cite three Mathlib theorems by their kappa, without downloading Mathlib. The three theorems are `imp_iff_not_or`, `not_and_or` and `not_imp_not`. Their proof pieces are shipped as 148 objects, each named by the BLAKE3 hash of its bytes.

Without Lean, `node rules/mathlib-citation/tests/run-tests.mjs` checks the hashes and the closures. With Lean 4 (v4.32.2), `node rules/mathlib-citation/cite.mjs --all` rebuilds the cited modules and replays them with `leanchecker`. The Lean check shows that the cited theorems hold in Lean. The match between the shipped objects and the Mathlib source is checked by recomputing kappas, not proved. Only three theorems are shipped. Details are in `rules/mathlib-citation/README.md`.

### Streaming Metamath Checker

`rules/metamath-stream/` checks a Metamath file as a stream of pieces. Build the checker with Lean 4 (v4.32.2):

```bash
cd rules/metamath-stream/checker && lake build stream-checker && cd ../../..
node rules/metamath-stream/tests/stream-release.mjs
```

The reader, the hashing and the incremental logic are tested, not proved. The session attack test ran 5500 attacks with 0 false ACCEPTED results. Without the built checker, the tests print NOT RUN.

### Multi Core Metamath Checker

`rules/metamath/lean-host/MainPar.lean` splits the theorems of one file across worker threads. Build it with Lean 4 (v4.32.2):

```bash
npm run build:metamath-parallel
node tests/metamath-parallel.mjs
```

Splitting the work across cores is tested, not proved. In the test, 117 of 117 files gave the same result with 1 worker and with 4 workers, and 106 of those agreed with the Node.js checker. The other 11 contain include commands and were not compared. No speed claim is made here. Without the built runner, the test prints NOT RUN.

### WebAssembly Checker

`rules/wasm-checker/` holds a WebAssembly checker written in LexLean, in three steps: Step 1, Step 2.1 with byte arrays (V21), and Step 2.2 with bounded loops (V22). Build the runners with Lean 4 (v4.32.2):

```bash
npm run build:wasm-checker
node tests/wasm-checker.mjs
```

`checkModule_sound` is proved in Lean for each step, in `rules/wasm-checker/lean/WasmSoundnessV1Gen.lean`, `WasmSoundnessV21Gen.lean` and `WasmSoundnessV22Gen.lean`. The proof is about our Lean model of WebAssembly. The match between that model and real engines is tested: each step compares 10000 programs with the Node.js WebAssembly engine. WebAssembly function calls (V23) were not in the fourth preview. They are added in the fifth preview, described below.

### LexLean Front End Slice

`frontend-slice/` holds a front end slice of the LexLean compiler, written in LexLean. It is a slice, not the whole compiler. The runner binaries are not shipped. Build them with Lean 4 (v4.32.2):

```bash
npm run build:frontend-slice
node frontend-slice/test.mjs
```

The runners are compiled from the Lean text that `lexlean verify` proved with LexLean 0.4.0, shipped in `frontend-slice/generated-lean/verified-0.4.0/`. The fixed point, the regressions and the forged glossary check are tested, not proved. The file reading glue in the runners is handwritten, tested not proved. See `frontend-slice/README.md`.

## Fifth Preview: WebAssembly Checker with Helper Function Calls

This preview adds Step 2.3 of the WebAssembly checker. A WebAssembly program is a small program that runs inside a browser or another engine. The checker reads a source program, a certificate and the compiled WebAssembly bytes. A certificate is a note, written next to the source program, that records the type of each part and the checks the compiler added. If the checker accepts, the compiled program does what the source program says, including stopping with an error (a trap) at the same point.

People share compiled programs and need to know that a compiled program still does what its source says. Reading the bytes by hand is slow and easy to get wrong. A certificate lets a small checker confirm this without trusting the compiler.

The checker is written in LexLean and translated to Lean 4. Lean checks the proofs about it. For testing, small programs are run in the Node.js WebAssembly engine, and a runner built from the Lean code compares the checker and our Lean model of WebAssembly with those results.

`rules/wasm-checker/` now holds four steps: Step 1, Step 2.1 with byte arrays (V21), Step 2.2 with bounded loops (V22) and Step 2.3 with helper function calls (V23). The earlier steps stay, because V23 is a new checker with its own proofs, not the same code. Its reader also accepts modules with several functions, which the V22 reader refuses, and the V22 proofs are about the V22 code. Build the runners with Lean 4 (v4.32.2):

```bash
npm run build:wasm-checker
node tests/wasm-checker.mjs
```

What is proved in Lean 4 for V23, in `rules/wasm-checker/lean/`:

1. `checkProgram_sound` and `checkProgramBytes_sound` (`V23ProgSound.lean`): if the checker accepts a source program with helper functions, its certificates and the compiled module, then the module declares one memory page, and running the compiled module in our Lean model gives the same result as the source program, values and traps alike.
2. `checkProgram_sound_page` (`V23PageProgSound.lean`): the same for memory of up to 65536 bytes, where a read past the end of the data but inside the page would otherwise return zero. The certificate forces a bounds check against the data length before every byte read, so such a read traps.
3. `evalCallFuel_eq_evalProgramSrc` (`V23EvalCallEquiv.lean`): the evaluator written by the LexLean compiler agrees with a direct statement of the source language, when it has enough fuel (a limit on the number of steps).
4. `decodeModule_encodeModuleFull` (`V23CodecMulti.lean`): reading back the bytes of a well formed module with up to 126 helper functions gives the same module.
5. `checkModule_sound` (`WasmSoundnessV23Gen.lean`): the same soundness for a single function with no calls.

What is only tested: that the checker and our Lean model agree with the Node.js WebAssembly engine. The full suites have 56000 cases in 8 files, about 38 MB. They were run before this preview: every case that should be accepted was accepted, every case that should be refused was refused, and the answers matched, except that one file stores verdicts only, so its answer comparison does not count. This repository ships fixed subsets of those files, 1100 cases in all, plus the generators with their seeds for the random, edge, mixed, altered and large memory sets. The security sets and the sets shared with V22 have no generator in this repository, so only their shipped subsets can be rerun. `npm test` runs the shipped subsets only.

The large memory set has 204 cases, 102 with 65535 bytes of memory and 102 with 65536 bytes. It reads byte 0, the last byte, one byte past the end and far past the end, in the entry function and in a called helper, and it runs loops over 300 to 500 bytes. The memory bytes are not stored. Each case stores a length and a seed, and `expand_large.mjs` rebuilds the bytes. The expected answers come from Node.js. In the shipped test, the runner and Node.js agreed on all 204 cases.

A set of 64 cases with 65537 bytes of memory is also shipped. It is outside the theorem. Node.js cannot write 65537 bytes into a one page memory, so Node.js gives no answer for it. The runner accepted all 64 cases, and its answer count compares against a placeholder, not against a Node.js answer. The test prints this as RECORD.

What is not covered:

1. Memory is one page, 65536 bytes. The proofs assume at most 65536 bytes. The checker does not pin a memory maximum in the module.
2. Values are 32 bit whole numbers and booleans. There are no 64 bit numbers and no floating point numbers.
3. There is no recursion. A function may call only a helper listed before it.
4. Helper functions take one input.
5. The proofs are about our own model of WebAssembly written in Lean, not about the official WebAssembly specification.
6. Agreement with real engines is tested in Node.js only. Other engines were not tested.
7. Turning the LexLean source into the Lean code, and the runner that reads the test files, are tested, not proved.

## Sixth Preview: Faster Self Hosted LexLean Front End

Lean must always run on the output of this slice. The translator alone accepts type errors, unknown names, duplicate definitions, proofs that cite missing definitions, and false theorems, and Lean rejects them. Official LexLean refuses the first four at translation.

This preview replaces the front end slice with a faster version. The runners are now compiled from the Lean text that `lexlean verify` proved, which is shipped in the repository, so the build needs Lean 4 (v4.32.2) and no longer needs the LexLean compiler.

On a larger outside set of 640 files, translation took 5.12 s on 8 cores, down from 48.3 s, and 23.4 s on 1 core, down from 81.8 s. All 640 files matched, with none refused and none wrong. LexLean's own 192 examples took about 28.8 s on 1 core, as before, with 56 matched and 136 refused, none wrong. Each time is the middle of three runs, measured while other work was running on the machine, with a load average of about 4 to 6 on 8 cores. An independent rerun with 8 jobs on a busy machine took 5.7 to 7.4 s.

What is proved: `lexlean verify` passed on the six source modules, with attestation `blake3:9d66013e6af461c4ddf9e1f854f5ed4d7d0859114d3c9335bbc1ca9ce4803b2b`, and five theorems about the hex literal and reference rewriting code are checked in Lean with only the axioms `propext`, `Classical.choice` and `Quot.sound`. What is only tested: the agreement with expected Lean on the file sets above, the fixed point, and the regressions.

Limits, stated openly:

1. The output follows the LexLean 0.4.4 text, while the proof ran with LexLean 0.4.0. On a larger outside set of 640 files, the output is byte equal to LexLean 0.4.4 on 640 files, to LexLean 0.4.0 on 234 files and to LexLean 0.4.7 on 248 files. The differences include `Option` and `Except` labels, proof tactic text and termination clauses. These are differences in text. Whether the texts mean the same thing was compared only for the exported constants of our own six modules.
2. It needs Lean 4 and handwritten Lean file reading code.
3. The compiler was built and tested on Linux x64 only.
4. The wrapper `compileSurfaceToLean` is not separately verified.
5. One old regression expectation is stale: `widen_uint32_untyped` was expected to be refused, but it is now accepted with exactly the official LexLean output.

The command line tool, the build steps, the proof evidence and the results are described in `frontend-slice/README.md`.

## Licence

The code in this repository is dual licensed under Apache 2.0 (`LICENSE-APACHE`) or MIT (`LICENSE-MIT`), at your choice. `FILES_AND_LICENCES.md` lists the origin and licence of every file.

This is independent open source work, maintained by a founding member of the UOR Foundation. It is not an official release of the UOR Foundation, and it is not endorsed by the Lean FRO, the Metamath project, Red Hat, MIT or any other organization.
