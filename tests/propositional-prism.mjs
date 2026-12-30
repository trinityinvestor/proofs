import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { contentKappa } from "../core/lib/object.mjs";
import { readHolo, checkerObject } from "../rules/propositional-prism/holo-reader.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "prism-plugin-"));
const holoPath = path.join(root, "rules/propositional-prism/proof-tool-prism.holo");
let count = 0;
function cli(args, expected, env = {}, input) {
  const r = spawnSync(process.execPath, [path.join(root, "bin/proofs.mjs"), ...args, "--json", "--no-cache"], {
    cwd: root, encoding: "utf8", env: { ...process.env, HOME: tmp, UOR_PRISM_HOLO: "", ...env },
  });
  assert.equal(r.status, 0, r.stderr + r.stdout);
  const out = JSON.parse(r.stdout);
  assert.equal(out.verdict, expected, JSON.stringify({ args, input, out }));
  count++;
  console.log("ok " + expected + " " + JSON.stringify(args) + " : " + out.reason);
  return out;
}
function bundle(b, expected, env = {}) {
  const f = path.join(tmp, "bundle.uor.json");
  fs.writeFileSync(f, JSON.stringify({ kind: "propositional", ...b }));
  return cli([f], expected, env, b);
}
try {
  cli(["rules/propositional-prism/examples/proven.uor.json"], "PROVEN");
  cli(["rules/propositional-prism/examples/refuted.uor.json"], "REFUTED");
  cli(["rules/propositional-prism/examples/undecided.uor.json"], "UNDECIDED");
  cli(["p -> p"], "PROVEN");
  cli(["p -> q"], "REFUTED");
  cli(["Nat.avg_comm"], "UNDECIDED");
  cli(["p -> q", "--proof", "(ax1 p q)"], "UNDECIDED");
  cli(["p -> q", "--proof", "(ax1 p p) --claim p -> p"], "UNDECIDED");
  cli(["( w3a ph ps ch ) -> ph"], "PROVEN");
  cli(["( w3o ph ps ch ) -> ph"], "REFUTED");

  const h = readHolo(fs.readFileSync(holoPath), contentKappa);
  const checker = checkerObject(h.sources, h.guest, contentKappa).kappa;
  const claim = "(imp p (imp q p))", proof = "(ax1 p q)";
  const c = contentKappa(claim), p = contentKappa(proof);
  const rules = contentKappa(fs.readFileSync(path.join(root, "rules/propositional-prism/rules-prop-classical.txt")));
  const wrap = (x = {}) => JSON.stringify({ kind: "uor/node/1/verifiable", parts: [
    ["checker", x.checker ?? checker], ["claim", x.claim ?? c], ["proof", x.proof ?? p], ["rules", rules],
  ] });
  const good = { claim, proof, wrapper: wrap(), claimKappa: c, proofKappa: p };
  bundle(good, "PROVEN");
  const z = "blake3:" + "0".repeat(64);
  bundle({ ...good, wrapper: wrap({ claim: z }), claimKappa: z }, "UNDECIDED");
  bundle({ ...good, wrapper: wrap({ proof: z }), proofKappa: z }, "UNDECIDED");
  bundle({ ...good, claimKappa: z }, "UNDECIDED");
  bundle({ ...good, proofKappa: z }, "UNDECIDED");
  bundle({ ...good, wrapper: wrap({ checker: z }) }, "UNDECIDED");
  bundle({ ...good, proof: "(ax1 p r)" }, "UNDECIDED");
  bundle({ claim, wrapper: wrap() }, "UNDECIDED");

  const bad = path.join(tmp, "bad.holo");
  const bytes = fs.readFileSync(holoPath);
  bytes[bytes.length - 40] ^= 1;
  fs.writeFileSync(bad, bytes);
  bundle({ claim }, "UNDECIDED", { UOR_PRISM_HOLO: bad });
  cli(["1;-1,2;-2", "--proof", "RES|0,1,1;3,2,2"], "PROVEN", { UOR_PRISM_HOLO: bad });
  // Regression for the intermittent hang on exit: run the propositional CLI 50 times,
  // each with a 20 second limit, and require every run to exit 0 with identical output.
  {
    const cases = [
      ["p -> p"], ["p -> q"], ["Nat.avg_comm"], ["(imp p (imp q p))", "--no-cache"],
      ["rules/propositional-prism/examples/proven.uor.json", "--json", "--no-cache"],
    ];
    for (const args of cases) {
      let first = null;
      for (let i = 0; i < 50; i++) {
        const home = fs.mkdtempSync(path.join(os.tmpdir(), "prism-repeat-"));
        const r = spawnSync(process.execPath, [path.join(root, "bin/proofs.mjs"), ...args], {
          cwd: root, encoding: "utf8", timeout: 20000, killSignal: "SIGKILL", input: "",
          env: { ...process.env, HOME: home, USERPROFILE: home },
        });
        fs.rmSync(home, { recursive: true, force: true });
        assert.equal(r.signal, null, "CLI did not finish within 20 seconds: " + JSON.stringify(args) + " run " + (i + 1));
        assert.equal(r.status, 0, r.stderr + r.stdout);
        if (first === null) first = r.stdout;
        assert.equal(r.stdout, first, "CLI output changed between runs: " + JSON.stringify(args));
      }
      count++;
      console.log("ok 50 runs finished with identical output " + JSON.stringify(args));
    }
    // The watchdog ends a check that does not finish and answers UNDECIDED.
    const r = spawnSync(process.execPath, [path.join(root, "bin/proofs.mjs"), "p -> p", "--no-cache"], {
      cwd: root, encoding: "utf8", timeout: 20000, killSignal: "SIGKILL", input: "",
      env: { ...process.env, HOME: tmp, UOR_PROOFS_TIMEOUT_MS: "1" },
    });
    assert.equal(r.signal, null, "watchdog ended the process with a signal");
    assert.equal(r.status, 3, "watchdog exit code is not 3: " + r.status);
    assert.match(r.stdout, /Verdict:  UNDECIDED\n/);
    assert.match(r.stdout, /did not finish within the time limit/);
    count++;
    console.log("ok watchdog answers UNDECIDED when the time limit is reached");
  }
  console.log("PROPOSITIONAL PLUGIN PASSED " + count);
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
