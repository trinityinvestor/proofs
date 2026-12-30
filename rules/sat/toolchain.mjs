import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { Worker } from "node:worker_threads";

export const HERE = path.dirname(fileURLToPath(import.meta.url));
export const LEAN_DIR = path.join(HERE, "lean");
export const BUILD_DIR = path.join(HERE, ".lake", "build");
export const EXE = process.platform === "win32" ? ".exe" : "";
export const RUNNER = path.join(BUILD_DIR, "lrat-runner" + EXE);
export const BUILD_RECORD = path.join(BUILD_DIR, "build.json");
export const MEMORY_LIMIT = 1500000000;

function executable(p) {
  try {
    if (!fs.statSync(p).isFile()) return false;
    fs.accessSync(p, process.platform === "win32" ? fs.constants.F_OK : fs.constants.X_OK);
    return true;
  } catch { return false; }
}

export function findLean() {
  const override = process.env.UOR_LEAN;
  if (override) {
    const p = path.resolve(override);
    return executable(p) ? p : null;
  }
  for (const dir of (process.env.PATH || "").split(path.delimiter)) {
    if (!dir) continue;
    const p = path.resolve(dir, "lean" + EXE);
    if (executable(p)) return p;
  }
  return null;
}

function runnerEnv() {
  return { ...process.env, LEAN_NUM_THREADS: "1", MIMALLOC_DISALLOW_ARENA_ALLOC: "1" };
}

function linuxLimitsAvailable() {
  return process.platform === "linux" && ["/usr/bin/prlimit", "/bin/prlimit"].some(executable);
}

// Lean reserves large amounts of virtual address space for threads.
// Measure resident memory instead. The worker runs the checker while the caller
// waits, preserving the synchronous rule interface without another supervisor process.
function monitor() {
  const { parentPort, workerData } = require("node:worker_threads");
  const fs = require("node:fs");
  const { spawn } = require("node:child_process");
  const control = new Int32Array(workerData.control);
  const data = new Uint8Array(workerData.data);

  function tree(root) {
    const result = [];
    const queue = [root];
    const seen = new Set();
    while (queue.length) {
      const pid = queue.shift();
      if (seen.has(pid)) continue;
      seen.add(pid);
      result.push(pid);
      let tasks = [];
      try { tasks = fs.readdirSync("/proc/" + pid + "/task"); } catch { continue; }
      for (const task of tasks) {
        try {
          const children = fs.readFileSync("/proc/" + pid + "/task/" + task + "/children", "utf8").trim();
          if (children) for (const c of children.split(/\s+/)) queue.push(Number(c));
        } catch { /* The thread or process ended. */ }
      }
    }
    return result;
  }

  parentPort.on("message", job => {
    const out = [], err = [];
    let outSize = 0, errSize = 0, peak = 0;
    let failure = null, child, timer, poll, finished = false;

    function stop(code, message) {
      if (!failure) failure = { code, message };
      if (child && child.pid) {
        const pids = tree(child.pid);
        for (const pid of pids.reverse()) {
          try { process.kill(pid, "SIGKILL"); } catch { /* Already ended. */ }
        }
        try { child.kill("SIGKILL"); } catch { /* Already ended. */ }
      }
    }

    function sample() {
      if (!child || !child.pid || finished) return;
      let total = 0;
      for (const pid of tree(child.pid)) {
        try {
          const status = fs.readFileSync("/proc/" + pid + "/status", "utf8");
          const rss = status.match(/^VmRSS:\s+(\d+)\s+kB$/m);
          const high = status.match(/^VmHWM:\s+(\d+)\s+kB$/m);
          const current = rss ? Number(rss[1]) * 1024 : 0;
          // Use the high water mark for a single process to catch peaks between samples.
          const value = high ? Number(high[1]) * 1024 : current;
          total += Math.max(current, value);
        } catch (e) {
          if (e.code !== "ENOENT" && e.code !== "ESRCH") {
            stop("EMEMMONITOR", "Could not measure the checker resident memory.");
            return;
          }
        }
      }
      if (total > peak) peak = total;
      if (total > job.memoryLimit) stop("EMEMLIMIT", "The SAT checker exceeded its resident memory limit.");
    }

    function finish(status, signal, error = null) {
      if (finished) return;
      finished = true;
      clearInterval(poll);
      clearTimeout(timer);
      if (error && !failure) failure = { code: error.code || "ESPAWN", message: error.message };
      let payload = Buffer.from(JSON.stringify({
        status, signal, error: failure, peak,
        stdout: Buffer.concat(out).toString("base64"),
        stderr: Buffer.concat(err).toString("base64"),
      }));
      if (payload.length > data.length) {
        payload = Buffer.from(JSON.stringify({
          status: null, signal: "SIGKILL",
          error: { code: "ENOBUFS", message: "Checker output exceeded its limit." },
          peak, stdout: "", stderr: "",
        }));
      }
      data.set(payload);
      Atomics.store(control, 1, payload.length);
      Atomics.store(control, 0, 1);
      Atomics.notify(control, 0);
    }

    try {
      if (!fs.existsSync("/proc/self/status")) throw Object.assign(new Error("Could not measure the checker resident memory."), { code: "EMEMMONITOR" });
      child = spawn(job.command, job.args, {
        cwd: job.cwd, env: job.env, stdio: ["ignore", "pipe", "pipe"],
      });
      child.stdout.on("data", chunk => {
        outSize += chunk.length;
        if (outSize > job.maxBuffer) stop("ENOBUFS", "Checker output exceeded its limit.");
        else out.push(chunk);
      });
      child.stderr.on("data", chunk => {
        errSize += chunk.length;
        if (errSize > job.maxBuffer) stop("ENOBUFS", "Checker output exceeded its limit.");
        else err.push(chunk);
      });
      child.on("error", e => finish(null, null, e));
      child.on("close", (status, signal) => finish(status, signal));
      sample();
      poll = setInterval(sample, 10);
      if (job.timeout > 0) timer = setTimeout(() => stop("ETIMEDOUT", "The SAT checker exceeded its time limit."), job.timeout);
    } catch (e) {
      finish(null, null, e);
    }
  });
}

let worker = null;
const MAX_OUTPUT = 4 * 1024 * 1024;

function monitored(command, args, options) {
  const controlBuffer = monitored.control ??= new SharedArrayBuffer(8);
  const dataBuffer = monitored.data ??= new SharedArrayBuffer(12 * 1024 * 1024);
  const control = new Int32Array(controlBuffer);
  try {
    if (!worker) {
      worker = new Worker("(" + monitor.toString() + ")()", {
        eval: true, execArgv: [], workerData: { control: controlBuffer, data: dataBuffer },
      });
      worker.unref();
      worker.on("error", () => { worker = null; });
    }
    Atomics.store(control, 0, 0);
    Atomics.store(control, 1, 0);
    const timeout = options.timeout ?? 60000;
    worker.postMessage({
      command, args, cwd: options.cwd, env: runnerEnv(), timeout,
      maxBuffer: Math.min(options.maxBuffer ?? MAX_OUTPUT, MAX_OUTPUT),
      memoryLimit: options.memoryLimit ?? MEMORY_LIMIT,
    });
    const deadline = performance.now() + (timeout > 0 ? timeout : 60000) + 5000;
    while (Atomics.load(control, 0) === 0) {
      const left = deadline - performance.now();
      if (left <= 0) throw new Error("Checker monitor did not finish.");
      Atomics.wait(control, 0, 0, left);
    }
    const bytes = Buffer.from(new Uint8Array(dataBuffer, 0, Atomics.load(control, 1)));
    const r = JSON.parse(bytes.toString("utf8"));
    const result = {
      status: r.status, signal: r.signal,
      stdout: Buffer.from(r.stdout, "base64").toString("utf8"),
      stderr: Buffer.from(r.stderr, "base64").toString("utf8"),
      peakRSS: r.peak,
    };
    if (r.error) {
      result.error = Object.assign(new Error(r.error.message), { code: r.error.code });
      // Never accept output from a checker that was stopped.
      result.status = null;
    }
    return result;
  } catch (error) {
    if (worker) {
      try { worker.terminate(); } catch { /* Already stopped. */ }
      worker = null;
    }
    return { status: null, signal: null, stdout: "", stderr: "", error };
  }
}

export function runLimited(command, args, options = {}) {
  if (linuxLimitsAvailable()) return monitored(command, args, options);
  return spawnSync(command, args, {
    encoding: "utf8", timeout: 60000, killSignal: "SIGKILL", maxBuffer: MAX_OUTPUT,
    ...options, env: runnerEnv(),
  });
}

export function leanStatus() {
  const lean = findLean();
  if (!lean) return { ok: false, reason: "Lean is not available. Install Lean v4.32.2 and put lean on PATH, then run node rules/sat/build.mjs." };
  const r = runLimited(lean, ["--version"], { cwd: LEAN_DIR, timeout: 15000 });
  if (r.error || r.status !== 0) {
    return { ok: false, reason: "Lean could not be started. Install Lean v4.32.2, then run node rules/sat/build.mjs." };
  }
  if (!/^Lean \(version 4\.32\.2[,)]/.test((r.stdout || "").trim())) {
    return { ok: false, reason: "This SAT checker requires Lean v4.32.2, but the installed lean reports a different version." };
  }
  return { ok: true, lean };
}
