# Metamath Rule Provenance (Dated Copy: 30 Dec 2026)

This folder contains a dated copy of the Metamath proof rule: the LexLean 1.2 checker, the Lean 4 module emitted from it, the Lean 4 soundness proof, the Lean 4 native host, and a JavaScript checker printed by the LexLean compiler.

1. **Copy date**: 30 Dec 2026
2. **Licence**: Apache 2.0 OR MIT (our own code).
3. **Running it**: `node bin/proofs.mjs <file.mm>` needs only Node.js. It uses `js/mm-loader.mjs` to turn the text into statements and `js/mm-kernel.generated.js` to check them. The generated file was printed by the LexLean compiler (js std target, which the compiler marks uncertified) from `mm-lexlean/src/MmKernel.lex.tex`. A production declaration was added to a copy of that model only so the compiler would print it; the shipped model is unchanged. If `UOR_MM_RUNNER` names a native Lean runner, that binary is used instead.
4. **Status**:
   * `lean-host/MmSoundness.lean` proves `checkDatabase_sound` for a whole file as a list of statements, against an independent statement of Metamath's rules from the Metamath book, using only `propext` and `Quot.sound`. It also proves `checkTheorem_sound`, `question_mark_normal_never_ok` and `question_mark_compressed_never_ok`.
   * Turning the text file into that list of statements (reading, tokenizing, comments, includes, label syntax and turning names into numbers) is tested, not proved. The generated JavaScript is a tested equivalent of the Lean function.
   * Because of that, the Metamath rule is labelled `tested`.
   * A file with no theorems, including a file cut off before its first theorem, answers UNDECIDED.
5. **Release changes (30 Dec 2026)**: After the initial copy, `js/mm-loader.mjs` gained additional checks from section 4.1.3 of the Metamath book. It refuses math symbols containing `$`, labels equal to any math symbol declared anywhere in the database, uses of variables in `$e`, `$a` or `$p` without an active `$f`, and a variable given different types by different `$f` statements. These checks are tested, not proved; regression files are in `tests/metamath-rules/`.
6. **Unchanged checker and proofs**: `js/mm-kernel.generated.js`, the LexLean model and every file in `lean-host/` were not changed by this edit. `checkDatabase_sound` is therefore still about the same Lean function over a list of statements. The shipped Lean host and generated checker do not themselves enforce all of the additional source rules. The default command line path applies them through the JavaScript loader; an optional native runner selected with `UOR_MM_RUNNER` bypasses that loader.
