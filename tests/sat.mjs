import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath, pathToFileURL } from "node:url";
import { KIND, contentKappa, makeObject, setHasher, getHasher } from "../core/lib/object.mjs";
import { ObjectStore, RuleRegistry, ReuseStore, check } from "../core/lib/core.mjs";
import { combineCodeBytes } from "../core/lib/checker-id.mjs";
import { registerSatRule, checkSat, SAT_RULE, MAX_FILE_BYTES } from "../rules/sat/adapter.mjs";
import { checkDimacsFile, satPublic } from "../rules/sat/cli.mjs";
import { generateExamples, EXAMPLES, pigeonhole, dimacs, enumerateProof, textProof } from "../rules/sat/generate.mjs";
import { RUNNER, BUILD_DIR, leanStatus, runLimited } from "../rules/sat/toolchain.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "sat-tests-"));
let passed = 0, failed = 0, notRun = 0;
const B = x => new Uint8Array(typeof x === "string" ? Buffer.from(x) : x);
const ex = name => B(fs.readFileSync(path.join(EXAMPLES, name)));
const verdict = r => r.verdict === "ACCEPTED" ? "PROVEN" : r.verdict === "REFUTED" ? "REFUTED" : "UNDECIDED";
const write = (name, data) => { const f = path.join(tmp, name); fs.writeFileSync(f, data); return f; };
const cat = (a, b) => B(Buffer.concat([Buffer.from(a), Buffer.from(b)]));

function test(name, fn) {
  const t = performance.now();
  try {
    fn();
    passed++;
    console.log("PASS " + name + " (" + ((performance.now() - t) / 1000).toFixed(3) + " s)");
  } catch (e) {
    failed++;
    console.error("FAIL " + name + ": " + (e.stack || e));
  }
}
function expect(r, want, pattern = null) {
  assert.equal(verdict(r), want, JSON.stringify(r));
  assert.equal(r.label, "tested", JSON.stringify(r));
  if (pattern) assert.match(satPublic(r).reason, pattern);
  assert.doesNotMatch(satPublic(r).reason, /[-\u2010-\u2015\u2212]/);
}
function environment(changes, fn) {
  const old = new Map();
  for (const [k, v] of Object.entries(changes)) {
    old.set(k, process.env[k]);
    if (v === undefined) delete process.env[k]; else process.env[k] = v;
  }
  try { return fn(); }
  finally {
    for (const [k, v] of old) {
      if (v === undefined) delete process.env[k]; else process.env[k] = v;
    }
  }
}
const withoutLean = fn => environment({ PATH: path.join(tmp, "no-tools"), UOR_LEAN: undefined }, fn);

try {
  const tiny = ex("tiny.cnf"), proof = ex("tiny.lrat");
  const registry = new RuleRegistry(), store = new ObjectStore(), reuseStore = new ReuseStore();

  test("shipped examples equal generated examples and addresses use plain BLAKE3", () => {
    const generated = generateExamples();
    assert.deepEqual(fs.readdirSync(EXAMPLES).sort(), [...generated.keys()].sort());
    for (const [name, bytes] of generated) assert.deepEqual(Buffer.from(ex(name)), bytes, name);
    assert.equal(contentKappa(B("abc")), "blake3:6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85");
  });

  test("missing Lean answers UNDECIDED", () => withoutLean(() => {
    const reg = new RuleRegistry(), st = new ObjectStore();
    registerSatRule(reg);
    expect(checkSat({ registry: reg, store: st, claimBytes: tiny, evidenceBytes: proof }), "UNDECIDED", /Lean is not available/);
    expect(checkSat({ registry: reg, store: st, claimBytes: ex("satisfiable.cnf"), evidenceBytes: ex("satisfiable.model") }), "UNDECIDED", /Lean is not available/);
  }));

  test("unreadable input files answer UNDECIDED", () => {
    expect(checkDimacsFile({ target: path.join(tmp, "absent.cnf"), proof: path.join(EXAMPLES, "tiny.lrat") }), "UNDECIDED");
    expect(checkDimacsFile({ target: tmp, proof: path.join(EXAMPLES, "tiny.lrat") }), "UNDECIDED");
    expect(checkDimacsFile({ target: path.join(EXAMPLES, "tiny.cnf"), proof: tmp }), "UNDECIDED");
  });

  const lean = leanStatus();
  if (!lean.ok || !fs.existsSync(RUNNER)) {
    test("unavailable native checker answers UNDECIDED", () => {
      registerSatRule(registry);
      expect(checkSat({ registry, store, claimBytes: tiny, evidenceBytes: proof }), "UNDECIDED");
    });
    notRun++;
    console.log("NOT RUN: native SAT test group, because " + (lean.ok ? "the native runner is not built" : lean.reason));
    if (process.argv.includes("--require-lean")) failed++;
  } else {
    const entry = registerSatRule(registry);
    const run = (c, e) => checkSat({ registry, store, claimBytes: B(c), evidenceBytes: e == null ? null : B(e) });
    const cached = (c, e, extra = {}) => checkSat({ registry, store, reuseStore, claimBytes: B(c), evidenceBytes: B(e), ...extra });

    test("the existing CNF rule remains the only CNF rule", () => {
      assert.equal(SAT_RULE, "uor/rule/cnf_cert/1");
      assert.deepEqual([...registry.rules.keys()], ["uor/rule/cnf_cert/1"]);
    });
    test("text and binary LRAT proofs", () => {
      for (const [c, e] of [
        ["tiny.cnf", "tiny.lrat"], ["tiny.cnf", "tiny.blrat"],
        ["pigeonhole.cnf", "pigeonhole.lrat"], ["pigeonhole.cnf", "pigeonhole.blrat"],
        ["pigeonhole1.cnf", "pigeonhole1.lrat"],
      ]) {
        const r = run(ex(c), ex(e));
        expect(r, "PROVEN");
        assert.equal(r.claimKappa, contentKappa(ex(c)));
        assert.equal(r.evidenceKappa, contentKappa(ex(e)));
      }
      const p = pigeonhole(3);
      expect(run(dimacs(p.vars, p.clauses), textProof(enumerateProof(p.vars, p.clauses))), "PROVEN");
    });
    test("satisfying models", () => {
      expect(run(ex("satisfiable.cnf"), ex("satisfiable.model")), "REFUTED");
      expect(checkDimacsFile({ target: path.join(EXAMPLES, "satisfiable.cnf"), model: write("positive.model", "1 2 0\n") }), "REFUTED");
    });
    test("invalid or missing evidence is UNDECIDED", () => {
      expect(run(tiny, ex("wrong.lrat")), "UNDECIDED");
      expect(run(ex("satisfiable.cnf"), ex("wrong.model")), "UNDECIDED");
      expect(run(ex("satisfiable.cnf"), proof), "UNDECIDED");
      expect(run(tiny, null), "UNDECIDED");
      expect(run("", proof), "UNDECIDED");
      expect(run(tiny, ""), "UNDECIDED");
      expect(run("p cnf 1 3\n1 0\n-1 0\n", proof), "UNDECIDED");
      expect(run(new Uint8Array([255, 254]), proof), "UNDECIDED");
      expect(run(tiny, new Uint8Array([118, 32, 255])), "UNDECIDED");
    });
    test("documented permissive and stricter cases", () => {
      expect(run(tiny, "99 0 1 2 0\n"), "PROVEN");
      expect(run(tiny, "3 0 1 2 999 0\n"), "PROVEN");
      expect(run(tiny, cat(proof, "8 1 0 0\n")), "PROVEN");
      expect(run(tiny, "3 0 0\n"), "UNDECIDED");
      expect(run(tiny, "3 0 1 2 0"), "UNDECIDED");
      expect(run(tiny, "3\t0 1 2 0\n"), "UNDECIDED");
      expect(run(tiny, "3 -0 1 2 0\n"), "UNDECIDED");
      expect(run(tiny, "v 1 0\n"), "UNDECIDED");
    });
    test("one million digit number after a valid proof answers UNDECIDED promptly", () => {
      const huge = cat(proof, "9".repeat(1000000) + " 0 1 0\n");
      const t = performance.now();
      expect(cached(tiny, huge), "UNDECIDED", /input limit.*20 digits/);
      assert.ok(performance.now() - t < 10000, "the limit check took 10 seconds or more");
      const c = write("limit.cnf", tiny), e = write("limit.lrat", "3 0 1 2 0\n" + "1".repeat(21) + " 0 1 0\n");
      const native = runLimited(RUNNER, ["unsat", c, e]);
      assert.equal(native.status, 0);
      assert.match(native.stdout, /^UNDECIDED proof: input limit:/);
      if (process.platform === 'linux' && (fs.existsSync('/usr/bin/prlimit') || fs.existsSync('/bin/prlimit'))) {
        environment({ LEAN_STACK_SIZE_KB: undefined, LEAN_NUM_THREADS: undefined, MIMALLOC_DISALLOW_ARENA_ALLOC: undefined }, () => {
          const fresh = new RuleRegistry(), st = new ObjectStore();
          registerSatRule(fresh);
          expect(checkSat({ registry: fresh, store: st, claimBytes: tiny, evidenceBytes: proof }), 'PROVEN');
          const limitedMemory = runLimited(process.execPath, ['-e', 'const a=[]; setInterval(() => { a.push(Buffer.alloc(16 * 1024 * 1024, 1)); }, 5);'], { memoryLimit: 120 * 1024 * 1024, timeout: 10000 });
          assert.equal(limitedMemory.error && limitedMemory.error.code, 'EMEMLIMIT', JSON.stringify(limitedMemory));
          assert.notEqual(limitedMemory.status, 0);
        });
      }
    });
    test("digit and file size boundaries", () => {
      expect(run(tiny, "00000000000000000003 0 1 2 0\n"), "PROVEN");
      expect(run(tiny, "000000000000000000003 0 1 2 0\n"), "UNDECIDED", /input limit/);
      expect(run(cat("c " + "1".repeat(21) + "\n", tiny), proof), "UNDECIDED", /input limit/);
      expect(run(ex("satisfiable.cnf"), "v " + "1".repeat(21) + " 2 0\n"), "UNDECIDED", /input limit/);
      expect(run(ex("satisfiable.cnf"), "v 1000001 0\n"), "UNDECIDED", /input limit/);
      const longBinary = cat(ex("tiny.blrat"), Buffer.from([97, 255, 255, 255, 255, 255, 0]));
      expect(run(tiny, longBinary), "UNDECIDED", /input limit/);
      const large = path.join(tmp, "large.cnf");
      const fd = fs.openSync(large, "w");
      fs.ftruncateSync(fd, MAX_FILE_BYTES + 1);
      fs.closeSync(fd);
      expect(checkDimacsFile({ target: large, proof: path.join(EXAMPLES, "tiny.lrat") }), "UNDECIDED", /input limit/);
      expect(run(tiny, new Uint8Array(MAX_FILE_BYTES + 1)), "UNDECIDED", /input limit/);
    });
    test("saved answers rehash claim and proof bytes", () => {
      const first = cached(tiny, proof);
      expect(first, "PROVEN");
      assert.equal(first.reused, false);
      const original = getHasher();
      let claimHashes = 0, proofHashes = 0;
      const hashesAtGet = [];
      const get = reuseStore.get.bind(reuseStore);
      setHasher(bytes => {
        const b = Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength);
        if (b.equals(Buffer.from(tiny))) claimHashes++;
        if (b.equals(Buffer.from(proof))) proofHashes++;
        return original(bytes);
      });
      reuseStore.get = key => { hashesAtGet.push([claimHashes, proofHashes]); return get(key); };
      try {
        const second = cached(tiny, proof);
        expect(second, "PROVEN");
        assert.equal(second.reused, true);
        assert.ok(hashesAtGet.length > 0 && hashesAtGet[0][0] > 0 && hashesAtGet[0][1] > 0);
        assert.ok(claimHashes >= 2 && proofHashes >= 2);
      } finally {
        setHasher(original);
        reuseStore.get = get;
      }
      const changedClaim = cached(cat("c changed\n", tiny), proof);
      expect(changedClaim, "PROVEN");
      assert.equal(changedClaim.reused, false);
      const changedProof = cached(tiny, "3 0 1 0\n3 0 0\n");
      assert.equal(changedProof.reused, false);
      const race = cached(tiny, proof, { reread: () => ({ claim: tiny, evidence: B("3 0 0\n") }) });
      expect(race, "UNDECIDED", /changed/);
      assert.equal(race.reused, false);
    });
    test("altered stored bytes cannot reuse a saved answer", () => {
      for (const target of ["claim", "proof"]) {
        const st = new ObjectStore(), rs = reuseStore;
        const ck = st.putContent(tiny), ek = st.putContent(proof);
        const key = target === "claim" ? ck : ek;
        st.contentByKappa.get(key)[0] ^= 1;
        const direct = check({
          registry, store: st, reuseStore: rs,
          record: makeObject(SAT_RULE, [ck], "UNSAT"),
          evidence: { kind: KIND.CONTENT, kappa: ek },
        });
        assert.equal(verdict(direct), "UNDECIDED", JSON.stringify(direct));
        assert.equal(!!direct.reused, false);
        const wrapped = checkSat({ registry, store: st, reuseStore: rs, claimBytes: tiny, evidenceBytes: proof });
        assert.equal(verdict(wrapped), "UNDECIDED", JSON.stringify(wrapped));
        assert.equal(!!wrapped.reused, false);
      }
    });
    test("saved answer is not used when Lean becomes unavailable", () => withoutLean(() => {
      const r = cached(tiny, proof);
      expect(r, "UNDECIDED", /Lean is not available/);
      assert.equal(r.reused, false);
      const ck = store.putContent(tiny), ek = store.putContent(proof);
      const direct = check({ registry, store, reuseStore, record: makeObject(SAT_RULE, [ck], "UNSAT"), evidence: { kind: KIND.CONTENT, kappa: ek } });
      assert.equal(verdict(direct), "UNDECIDED");
      assert.equal(!!direct.reused, false);
    }));
    if (process.platform !== "win32") {
      test("unsupported Lean version answers UNDECIDED", () => {
        const fake = write("other-lean", "#!/bin/sh\necho 'Lean (version 4.0.0)'\n");
        fs.chmodSync(fake, 0o700);
        environment({ UOR_LEAN: fake }, () => expect(cached(tiny, proof), "UNDECIDED", /different version/));
      });
    } else {
      notRun++;
      console.log("NOT RUN: unsupported Lean version test, because its test executable is a POSIX script.");
    }

    // Isolated copy for checker identity and build integrity tests.
    const copy = path.join(tmp, "copy");
    for (const dir of ["core/lib", "rules/sat"]) fs.cpSync(path.join(root, dir), path.join(copy, dir), { recursive: true });
    const modules = {
      adapter: await import(pathToFileURL(path.join(copy, "rules/sat/adapter.mjs")).href),
      core: await import(pathToFileURL(path.join(copy, "core/lib/core.mjs")).href),
      id: await import(pathToFileURL(path.join(copy, "core/lib/checker-id.mjs")).href),
    };

    test("checker address covers the wrapper and the exact runner bytes", () => {
      const id = modules.id;
      const entryUrl = pathToFileURL(path.join(copy, "rules/sat/adapter.mjs")).href;
      const parts = id.moduleClosureList(entryUrl).map(rel => ({
        name: "javascript/" + rel, bytes: B(fs.readFileSync(path.resolve(copy, "rules/sat", rel))),
      }));
      parts.push({ name: "native-runner-binary", bytes: B(fs.readFileSync(RUNNER)) });
      assert.equal(entry.checkerKappa, contentKappa(combineCodeBytes(parts)));
    });
    test("changed checker code prevents reuse and changes the checker address", () => {
      const a = modules.adapter, c = modules.core, rs = new c.ReuseStore(), st = new c.ObjectStore();
      let reg = new c.RuleRegistry();
      const old = a.registerSatRule(reg);
      const args = () => ({ registry: reg, store: st, reuseStore: rs, claimBytes: tiny, evidenceBytes: proof });
      expect(a.checkSat(args()), "PROVEN");
      const runner = path.join(copy, "rules/sat", path.relative(path.join(root, "rules/sat"), RUNNER));
      const recordPath = path.join(copy, "rules/sat", path.relative(path.join(root, "rules/sat"), path.join(BUILD_DIR, "build.json")));
      const originalBinary = fs.readFileSync(runner), originalRecord = fs.readFileSync(recordPath);
      try {
        fs.appendFileSync(runner, Buffer.from([0]));
        expect(a.checkSat(args()), "UNDECIDED", /changed/);
        reg = new c.RuleRegistry();
        a.registerSatRule(reg);
        expect(a.checkSat(args()), "UNDECIDED", /does not match/);

        // A rebuilt or deliberately re recorded runner receives a different checker address.
        const record = JSON.parse(originalRecord.toString());
        record.binary = contentKappa(B(fs.readFileSync(runner)));
        fs.writeFileSync(recordPath, JSON.stringify(record));
        reg = new c.RuleRegistry();
        const changed = a.registerSatRule(reg);
        assert.notEqual(changed.checkerKappa, old.checkerKappa);
        const fresh = a.checkSat(args());
        expect(fresh, "PROVEN");
        assert.equal(fresh.reused, false);
      } finally {
        fs.writeFileSync(runner, originalBinary);
        fs.writeFileSync(recordPath, originalRecord);
      }
      const adapterPath = path.join(copy, "rules/sat/adapter.mjs");
      const adapterBytes = fs.readFileSync(adapterPath);
      try {
        reg = new c.RuleRegistry();
        const before = a.registerSatRule(reg).checkerKappa;
        fs.appendFileSync(adapterPath, "\n// changed\n");
        expect(a.checkSat(args()), "UNDECIDED", /changed/);
        reg = new c.RuleRegistry();
        assert.notEqual(a.registerSatRule(reg).checkerKappa, before);
      } finally { fs.writeFileSync(adapterPath, adapterBytes); }

      const sourcePath = path.join(copy, "rules/sat/lean/LratRunner.lean");
      const sourceBytes = fs.readFileSync(sourcePath);
      try {
        fs.appendFileSync(sourcePath, "\n-- changed\n");
        reg = new c.RuleRegistry();
        a.registerSatRule(reg);
        expect(a.checkSat(args()), "UNDECIDED", /does not match/);
      } finally { fs.writeFileSync(sourcePath, sourceBytes); }

      fs.unlinkSync(runner);
      try {
        reg = new c.RuleRegistry();
        a.registerSatRule(reg);
        expect(a.checkSat(args()), "UNDECIDED", /not built/);
      } finally { fs.writeFileSync(runner, originalBinary, { mode: 0o700 }); }
    });

    test("command line returns the three verdicts", () => {
      // Use the integrated command after merging; the standalone command also works alone.
      const integrated = fs.existsSync(path.join(root, "rules/metamath/adapter.mjs"));
      const script = integrated ? path.join(root, "bin/proofs.mjs") : path.join(root, "rules/sat/check.mjs");
      const env = { ...process.env, HOME: tmp, UOR_PROOFS_CACHE_DIR: path.join(tmp, "cache"), CI: "" };
      function cli(args, extra = {}) {
        const r = spawnSync(process.execPath, [script, ...args, "--json"], { cwd: root, encoding: "utf8", env: { ...env, ...extra }, timeout: 60000 });
        assert.equal(r.status, 0, r.stdout + r.stderr);
        return JSON.parse(r.stdout);
      }
      const p = [path.join(EXAMPLES, "tiny.cnf"), "--proof", path.join(EXAMPLES, "tiny.blrat")];
      const first = cli(p);
      assert.equal(first.verdict, "PROVEN", JSON.stringify(first));
      assert.equal(first.label, "tested");
      assert.equal(first.checker_kappa, entry.checkerKappa);
      if (integrated) assert.equal(cli(p).reused, true);
      else assert.equal(cli(p).verdict, "PROVEN");
      const missing = cli(p, { PATH: path.join(tmp, "no-tools"), UOR_LEAN: "" });
      assert.equal(missing.verdict, "UNDECIDED", JSON.stringify(missing));
      assert.match(missing.reason, /Lean is not available/);
      if (integrated) assert.ok(fs.readFileSync(path.join(tmp, "cache", "reuse-v1.json")).length > 0);
      assert.equal(cli([path.join(EXAMPLES, "satisfiable.cnf"), "--model", path.join(EXAMPLES, "satisfiable.model")]).verdict, "REFUTED");
      assert.equal(cli([path.join(EXAMPLES, "tiny.cnf"), "--proof", path.join(EXAMPLES, "wrong.lrat")]).verdict, "UNDECIDED");
      assert.equal(cli([path.join(EXAMPLES, "tiny.cnf"), "--proof"]).verdict, "UNDECIDED");
    });
  }
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
console.log("SAT tests: " + passed + " passed, " + failed + " failed, " + notRun + " groups or tests NOT RUN.");
if (failed) process.exitCode = 1;
