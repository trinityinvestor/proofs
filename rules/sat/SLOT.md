# SAT: DIMACS, LRAT and Models

Check whether a propositional formula in DIMACS form is unsatisfiable by supplying an LRAT proof, or show that it is satisfiable by supplying a model. This extends the existing CNF rule, named uor/rule/cnf_cert/1. There is only one registered CNF rule. The existing JSON and inline resolution formats keep their previous behaviour and labels.

Every DIMACS answer has the label **tested**.

## Build and Run

You need Node.js 22 or newer and Lean v4.32.2 with its C compiler driver leanc.

```bash
node rules/sat/build.mjs
bash rules/sat/build.sh
```

In place of the shell script on Windows, use the Node.js command. UOR_LEAN may name the Lean executable if it is not on PATH. The build writes a native runner into rules/sat/.lake/build. No compiled runner is distributed.

```bash
node bin/proofs.mjs rules/sat/examples/pigeonhole.cnf --proof rules/sat/examples/pigeonhole.lrat
node bin/proofs.mjs rules/sat/examples/pigeonhole.cnf --proof rules/sat/examples/pigeonhole.blrat
node bin/proofs.mjs rules/sat/examples/satisfiable.cnf --model rules/sat/examples/satisfiable.model
```

The same inputs work with node rules/sat/check.mjs, which runs this extension on its own.

By default, evidence whose first character is s, v or the minus sign, after optional whitespace, is read as a model. Other evidence is read as LRAT. Lean reads a proof as binary LRAT if its first byte is a or d, and as text otherwise. Use the --model option to supply a model that starts with a positive number, or to resolve ambiguity. The integrated command also accepts the model file through its --proof option when the model starts with s, v or the minus sign.

A model has lines beginning with v, followed by signed variables and optionally 0. Lines beginning with s are ignored, as are comment lines beginning with c. Every variable used by the formula needs a value, and conflicting values are refused.

If Lean v4.32.2 is absent, or the native runner has not been built, the answer is UNDECIDED with a reason. This also applies when a saved answer exists.

## Meaning of the Answers

1. **PROVEN** means the claim is unsatisfiable. It does not mean that the file is a well formed LRAT file.
2. **REFUTED** means the supplied model satisfies every clause of the claim.
3. **UNDECIDED** means neither result was established. A bad proof or bad model does not establish the opposite claim.

## What Is Proved and What Is Tested

Lean's theorem Std.Tactic.BVDecide.LRAT.check_sound covers the step checker: if Std.Tactic.BVDecide.LRAT.check returns true for parsed LRAT actions and a CNF formula, that formula is unsatisfiable. Its axioms are propext, Classical.choice and Quot.sound. You can inspect it with:

```bash
cd rules/sat/lean
lean -M 5000 Axioms.lean
```

File reading, DIMACS parsing, LRAT text and binary parsing, input limits, the model checker and the JavaScript wrapper are tested, not proved. The Lean compiler and runtime are trusted. For this reason the DIMACS rule is labelled tested.

## Permissive Cases

1. **Clause identifiers.** Lean ignores the identifiers written on added clauses and stores each added clause at the next position. Hints refer to those positions.
2. **Extra or late hints.** If negating the new clause already gives a contradiction, Lean does not read the hints. Once propagation reaches a contradiction, later hints are ignored. Such hints may be redundant, wrong or missing at that late point.
3. **Lines after the empty clause.** After checking an empty clause successfully, Lean stops checking later steps. The whole file is still parsed and must still obey the input limits.

## Stricter Cases

The following inputs can receive UNDECIDED even when another LRAT checker verifies them:

1. A text proof without a final newline.
2. Tabs or other separators instead of the required spaces in a text proof, or line endings other than LF or CRLF.
3. Negative zero used as a terminator.
4. Leading junk or inserted bytes.
5. Some duplicated or deleted lines, and RAT steps with malformed hints.
6. A proof whose first character sends it to the model checker. The explicit mode in the programming interface can force it to be read as a proof.
7. Inputs that exceed the limits below.
8. DIMACS files with inconsistent header counts, leading zeros in literals, non ASCII bytes or negative zero. Header counts and literals must not exceed 2147483647.

## Input Limits

Each claim, proof and model is limited to 16 MiB. Every decimal number in a text input is limited to 20 digits, including leading zeros and digits in comments. Lean's binary LRAT parser limits each binary number to five bytes, and the runner also checks this. A model variable may be at most 1000000. The whole input is checked before Lean converts its numbers. Exceeding a limit answers UNDECIDED.

Lean converts decimal numbers one digit at a time into arbitrary precision integers. A very long number therefore costs roughly quadratic time, even when it follows an already complete proof. The digit limit stops this before conversion.

The wrapper stops a check after 60 seconds and answers UNDECIDED. On Linux, when prlimit is installed, it checks the resident memory of the native runner and stops it if that memory exceeds 1500000000 bytes. The answer is then UNDECIDED.

## Addresses and Saved Answers

kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x)). There is no envelope around the claim or the proof.

The checker address is the BLAKE3 address of a combination of the exact JavaScript modules and the exact native runner bytes. The wrapper runs a private copy of those runner bytes. If the source, wrapper or runner changes, rebuild or rerun as requested by the answer. Different platforms and rebuilds can produce different runner bytes and therefore different checker addresses.

Before using a saved answer, the wrapper reads the input files again and hashes the claim and proof, and the core checks the stored bytes. Saved answers are local to this machine.

## Tests and Examples

```bash
node rules/sat/generate.mjs --check
node tests/sat.mjs
node tests/sat-mutations.mjs --seed 947321086 --count 600
```

All examples are generated by rules/sat/generate.mjs: small pigeonhole formulas and tiny written formulas. The mutation test generates its own altered proofs. To compare every PROVEN result with an independent solver, add the solver option shown below.

```bash
node tests/sat-mutations.mjs --seed 947321086 --count 600 --cadical /path/to/cadical
```

If Lean or the runner is absent, the basic tests check that the rule answers UNDECIDED and mark the native test group NOT RUN. Add the required Lean option to fail in that case. This command requires Lean:

```bash
node tests/sat.mjs --require-lean
```

## External Tools

These tools are not distributed with this plug in:

1. cake_lpr, an independent LRAT checker: https://github.com/tanyongkiam/cake_lpr
2. drat-trim, which includes checking and conversion tools: https://github.com/marijnheule/drat-trim
3. CaDiCaL, a SAT solver that produces LRAT proofs: https://github.com/arminbiere/cadical
4. Lean, which supplies the LRAT checker: https://github.com/leanprover/lean4/tree/v4.32.2
