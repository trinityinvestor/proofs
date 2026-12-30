# Core Plug In Interface (One Address Rule)

Every piece of content (claim, proof, file, chunk, rule source, checker binary) is addressed by plain BLAKE3 of its exact bytes:

```
kappa(x) = "blake3:" + lowercase_hex(BLAKE3(exact bytes of x))
```

Records `{ rule, inputs, output }` describe what was checked or derived. A record names its inputs by their 32 byte BLAKE3 digests, and the record's own kappa is BLAKE3 of its canonical wire bytes (`UOR\x01` || u32be ruleLen || rule || u32be inputsLen || 32 byte digests || u32be outputLen || output).

## Strict Kind Separation

Every read from `ObjectStore` requires an explicit expected kind: `KIND.CONTENT` or `KIND.RECORD`.

1. `store.putContent(bytes)` stores plain bytes. It is never returned for `KIND.RECORD`, even if those bytes start with `UOR\x01` and parse as a valid record.
2. `store.putRecord(obj)` / `store.putRecordBytes(bytes)` validates and stores a canonical record. It is never returned for `KIND.CONTENT`.
3. `store.getVerified(kappa, expect)` recomputes BLAKE3 on every read and verifies canonical decode/reencode for records.

## Adding a Rule

Register a rule on `RuleRegistry` without modifying any file in `core/lib/`:

```js
registry.register({
  name: "uor/rule/my_rule/1",
  relationBytes,          // plain content bytes of the relation statement
  checkerBytes,           // plain content bytes of the checker
  soundnessTheoremBytes,  // plain content bytes of the Lean soundness proof, or null
  runnerKind,             // RUNNER_KIND.JS_TESTED | NATIVE_TESTED | PROVED_ARTIFACT
  inputKinds: [KIND.CONTENT],
  evidenceKind: KIND.RECORD,
  checkFn(resolvedInputs, outputBytes, evResolved, meta) {
    return { accepted: true, reason: "OK" };
  },
});
```

Honesty rule: plain `proved` is returned only when both a Lean checked soundness theorem and a proved executing runner are bound. A Lean checked rule running on a JS or native host is labelled `rule proved, runner tested`. A rule without a soundness theorem is labelled `tested` or `assumed`.
