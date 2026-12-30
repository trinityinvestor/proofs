# Proofs Preview: One Small Content Addressed Checker

This is an independent preview maintained in a personal repository. It is not an official LexLean release.

## Why

Proof assistants, compilers and automated agents produce claims that someone else needs to trust. Rechecking everything after every edit is slow. Trusting a saved result by file name is unsafe, because a file name does not show that the bytes or the checker stayed the same.

This preview uses one small core. Every piece of content, such as a claim, a proof, a file, a rule or a checker, is addressed by its κ, the plain BLAKE3 hash of its exact bytes. Anyone can check an object by recomputing its κ. A small record `{ rule, inputs, output }` names every input by its κ. Because the address depends on the exact content and the exact code of the checker, unchanged work can be reused and any altered byte is refused.

## What It Does

1. **One address rule.** `kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x))`. The string `abc` hashes to `blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85`, the same value as in LexLean and PrismPM.
2. **Strict kind separation.** Every read says whether it expects plain content or a record. Content is never read as a record just because it parses as one.
3. **Pluggable rules.** A language joins by registering a rule, without changing the core. This preview ships a propositional CNF rule (resolution proofs and counterexamples, no variable limit), a Metamath rule that runs with Node.js only, and an empty slot for a propositional proof tool.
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

### What Needs Lean 4

1. **Node.js only:** the core, the command line tool, the CNF rule, the Metamath rule, all tests and attack suites, and the safety checks.
2. **Lean 4 (v4.32.2):** rechecking the Lean proofs in `core/lean-proofs/UniversalObject.lean` and `rules/metamath/lean-host/MmSoundness.lean`, and producing the proof record with `node scripts/proof-record.mjs produce`. Without Lean, `node scripts/proof-record.mjs check` still checks the record fields and the Lean source κ, and says the Lean rerun was not run.
3. **LexLean compiler:** rebuilding the models `core/model/App.lex.tex` and `rules/metamath/mm-lexlean/src/MmKernel.lex.tex`, or regenerating `rules/metamath/js/mm-kernel.generated.js`.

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

Metamath, `node bin/proofs.mjs examples/demo-id.mm`:

<!-- EXAMPLE mm_demo START -->
```text
Verdict:  PROVEN
Label:    tested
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
5. **Metamath:** `checkDatabase_sound` in `rules/metamath/lean-host/MmSoundness.lean` covers a whole file as a list of statements, against an independent statement of Metamath's rules from the Metamath book. It uses only the axioms `propext` and `Quot.sound`. Also `checkTheorem_sound`, `question_mark_normal_never_ok` and `question_mark_compressed_never_ok`.

### Tested, Not Proved

1. The JavaScript core and command line tool, including the attack suites.
2. That the JavaScript checkers give the same answers as the Lean functions the proofs are about.
3. How a Metamath text file becomes the list of statements that `checkDatabase_sound` is about. This includes tokenizing, comments, includes and turning names into numbers.
4. The JavaScript Metamath checker printed by the LexLean compiler from the LexLean model (js std target, which the compiler marks uncertified).
5. The Metamath source rules checked by `rules/metamath/js/mm-loader.mjs`. The files in `tests/metamath-rules/` cover every rule listed below, and `tests/metamath-rules.mjs` runs all 21 files through the command line tool, including three valid files that must answer PROVEN. The loader refuses a file when:
   1. A label contains any character other than an ASCII letter, an ASCII digit, an underscore, a hyphen or a period.
   2. A math symbol contains `$`.
   3. A label equals a constant or a variable declared anywhere in the database, before or after the label.
   4. A `$e`, `$a` or `$p` statement uses a variable that has no active `$f` statement.
   5. Two `$f` statements give the same variable different types, even in separate scopes.

   Such a file answers UNDECIDED.

### Assumed

1. BLAKE3 collision resistance.
2. The Lean 4 kernel.
3. That the formal statements in the Lean files say what they are meant to say.
4. Node.js, the Lean compiler, the C toolchain and the operating system.
5. A κ shows that bytes have not changed. It does not by itself show that a claim is true.

### Limits

1. The propositional proof tool slot in `rules/propositional-prism/` is empty and answers UNDECIDED.
2. Saved results are local to one machine. They are switched off if the secret file can be read by other users. Someone who can read the secret can forge saved results.
3. Checking the large Metamath library `set.mm` with Node.js works but is slow and uses a lot of memory. See `examples/FETCH_SET_MM.md`.
4. A Metamath file with no theorems, which includes a file cut off before its first theorem, answers UNDECIDED.
5. `set.mm` and Mathlib are not included.
6. The command line tool checks a Metamath file as a single file. A file that uses the include command `$[` answers UNDECIDED. The loader called directly can read includes, but it does not check every rule about where an include may appear or whether an included file ends with a complete statement.
7. This checker follows the Metamath book and refuses a variable whose `$f` type changes between scopes. It is stricter than the official Metamath program, which accepts such a change between separate scopes. It also follows the book and refuses a `$e` hypothesis that uses a variable without an active `$f`, even when no theorem uses that hypothesis; the official program accepted one such regression file.
8. The extra Metamath source rules under Tested, Not Proved are enforced by the JavaScript loader, which the command line tool uses by default. The Lean files and the generated JavaScript checker in this release do not themselves enforce these source rules. The optional native Lean runner built from this release bypasses the JavaScript loader. These extra checks are absent from that runner; it was not run for this change.
9. This release was tested on Linux x64 only. Linux ARM, macOS and Windows have not been run. The workflow in `.github/workflows/ci.yml` is configured to run the tests on all four.

## Licence

The code in this repository is dual licensed under Apache 2.0 (`LICENSE-APACHE`) or MIT (`LICENSE-MIT`), at your choice. `FILES_AND_LICENCES.md` lists the origin and licence of every file.

This is independent open source work, maintained by a founding member of the UOR Foundation. It is not an official release of the UOR Foundation, and it is not endorsed by the Lean FRO, the Metamath project, Red Hat, MIT or any other organization.
