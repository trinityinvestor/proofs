// Build the native SAT runner with Lean v4.32.2.
import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { contentKappa } from "../../core/lib/object.mjs";
import { LEAN_DIR, BUILD_DIR, RUNNER, BUILD_RECORD, EXE, leanStatus } from "./toolchain.mjs";

const status = leanStatus();
if (!status.ok) {
  console.error(status.reason);
  process.exit(1);
}
const sourcePath = path.join(LEAN_DIR, "LratRunner.lean");
const source = fs.readFileSync(sourcePath);
fs.mkdirSync(BUILD_DIR, { recursive: true });
const work = fs.mkdtempSync(path.join(BUILD_DIR, "build-"));

function run(command, args) {
  const r = spawnSync(command, args, {
    cwd: LEAN_DIR, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"],
    env: { ...process.env, LEAN_NUM_THREADS: "1" }, maxBuffer: 16 * 1024 * 1024,
  });
  if (r.stdout && command !== "prefix") process.stderr.write(r.stdout);
  if (r.stderr) process.stderr.write(r.stderr);
  if (r.error || r.status !== 0) throw new Error("Build command failed: " + path.basename(command) + " (" + (r.error ? r.error.message : "exit " + r.status) + ")");
  return r.stdout.trim();
}

try {
  const prefixRun = spawnSync(status.lean, ["--print-prefix"], { cwd: LEAN_DIR, encoding: "utf8" });
  if (prefixRun.error || prefixRun.status !== 0) throw new Error("Could not locate the Lean installation.");
  const leanc = path.join(prefixRun.stdout.trim(), "bin", "leanc" + EXE);
  if (!fs.existsSync(leanc)) throw new Error("The Lean C compiler driver leanc was not found.");
  const c = path.join(work, "LratRunner.c");
  const exe = path.join(work, "lrat-runner" + EXE);
  run(status.lean, ["-M", "5000", "-j", "1", "LratRunner.lean", "-c", c]);
  if (contentKappa(fs.readFileSync(sourcePath)) !== contentKappa(source)) throw new Error("The Lean source changed during the build.");
  run(leanc, ["-O2", c, "-o", exe]);
  const binary = fs.readFileSync(exe);
  fs.rmSync(BUILD_RECORD, { force: true });
  fs.renameSync(exe, RUNNER);
  fs.writeFileSync(BUILD_RECORD, JSON.stringify({
    lean: "4.32.2",
    source: contentKappa(source),
    binary: contentKappa(binary),
  }, null, 2));
  console.log("Built rules/sat/.lake/build/lrat-runner" + EXE);
  console.log("Runner k: " + contentKappa(binary));
} catch (e) {
  console.error(e.message);
  process.exitCode = 1;
} finally {
  fs.rmSync(work, { recursive: true, force: true });
}
