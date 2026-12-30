#!/usr/bin/env python3
import argparse, concurrent.futures, json, os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
SLICE = os.path.dirname(os.path.dirname(HERE))
BUILD = os.path.join(SLICE, ".lake", "build")
KAPPA_BATCH = os.path.join(HERE, "kappa_batch.mjs")
KAPPA_CHECK = os.path.join(HERE, "kappa_check.py")
DEFAULT_EMIT = os.path.join(BUILD, "emit_one")
DEFAULT_RUNNER = os.path.join(BUILD, "corpus_runner")
DEFAULT_CACHE = os.path.join(BUILD, "kappa-cache")
PROOF_FILE = os.path.join(SLICE, "proofs", "HexLitEquiv.lean")
DEFAULT_OLEANS = os.path.join(BUILD, "verified")

def batch_hash(items):
    p = subprocess.run(["node", KAPPA_BATCH], input=json.dumps(items), text=True, capture_output=True, check=True)
    return json.loads(p.stdout)

def kappa_file(path):
    return batch_hash([{"id": "x", "file": path}])["x"]

def parse_tsv(tsv_path):
    rows = []
    with open(tsv_path) as f:
        for ln in f:
            ln = ln.rstrip("\n")
            if not ln: continue
            cols = ln.split("\t")
            if len(cols) >= 7:
                rows.append({
                    "grp": cols[0], "proj": cols[1], "pfx": cols[2],
                    "rel": cols[3], "src": cols[4], "exp_name": cols[5], "exp_lean": cols[6]
                })
    return rows

def cmd_translate(args):
    t0 = time.monotonic()
    rows = parse_tsv(args.tsv)
    runner = args.runner
    jobs = args.jobs
    compiler_k = kappa_file(runner)

    if jobs <= 1:
        pr = subprocess.Popen([runner, args.tsv], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        _, st, ru = os.wait4(pr.pid, 0)
        out = pr.stdout.read().decode("utf-8", errors="replace")
        pr.stdout.close(); pr.stderr.close()
        rc = os.waitstatus_to_exitcode(st)
        wall = time.monotonic() - t0
        first = out.splitlines()[0] if out else ""
        print(json.dumps({
            "command": "translate", "jobs": 1, "compiler_kappa": compiler_k,
            "files": len(rows), "wall_s": round(wall, 3),
            "user_s": round(ru.ru_utime, 3), "cpu_s": round(ru.ru_utime + ru.ru_stime, 3),
            "summary": first, "exit_code": rc, "reused": False,
        }, indent=2))
        return rc

    # LPT (longest processing time / largest byte size first) sharding across jobs
    shards = [[] for _ in range(jobs)]
    shard_bytes = [0] * jobs
    sized = sorted(rows, key=lambda r: os.path.getsize(r["src"]) if os.path.exists(r["src"]) else 0, reverse=True)
    for r in sized:
        sz = os.path.getsize(r["src"]) if os.path.exists(r["src"]) else 0
        bi = min(range(jobs), key=lambda i: shard_bytes[i])
        shards[bi].append(r)
        shard_bytes[bi] += sz

    shard_paths = []
    shard_dir = tempfile.mkdtemp(prefix="lexlean-shards-")
    for i, sh in enumerate(shards):
        if not sh: continue
        sp = os.path.join(shard_dir, f"shard_{i}.tsv")
        with open(sp, "w") as f:
            for r in sh:
                f.write("\t".join([r["grp"], r["proj"], r["pfx"], r["rel"], r["src"], r["exp_name"], r["exp_lean"]]) + "\n")
        shard_paths.append(sp)

    def run_shard(sp):
        pr = subprocess.Popen([runner, sp], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        _, st, ru = os.wait4(pr.pid, 0)
        out = pr.stdout.read().decode("utf-8", errors="replace")
        pr.stdout.close(); pr.stderr.close()
        return os.waitstatus_to_exitcode(st), out.splitlines()[0] if out else "", ru.ru_utime, ru.ru_stime

    tot_m = tot_r = tot_w = tot_n = 0
    tot_user = tot_sys = 0.0
    rc_all = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(shard_paths)) as ex:
        for rc, line, u, sy in ex.map(run_shard, shard_paths):
            if rc != 0: rc_all = rc
            tot_user += u; tot_sys += sy
            for tok in line.split():
                if tok.startswith("TOTAL="): tot_n += int(tok.split("=")[1])
                elif tok.startswith("MATCHED="): tot_m += int(tok.split("=")[1])
                elif tok.startswith("REFUSED="): tot_r += int(tok.split("=")[1])
                elif tok.startswith("WRONG="): tot_w += int(tok.split("=")[1])
    shutil.rmtree(shard_dir, ignore_errors=True)

    wall = time.monotonic() - t0
    rc_final = rc_all if tot_w == 0 else 1
    print(json.dumps({
        "command": "translate", "jobs": jobs, "compiler_kappa": compiler_k,
        "files": tot_n, "matched": tot_m, "refused": tot_r, "wrong": tot_w,
        "wall_s": round(wall, 3), "sum_user_s": round(tot_user, 3),
        "sum_cpu_s": round(tot_user + tot_sys, 3),
        "exit_code": rc_final, "reused": False,
    }, indent=2))
    return rc_final

def cmd_populate(args):
    t0 = time.monotonic()
    os.makedirs(args.cache_dir, exist_ok=True)
    emit = args.emit
    rows = parse_tsv(args.tsv)
    emitted = []
    for idx, r in enumerate(rows):
        out_p = os.path.join(args.cache_dir, f"{idx:04d}_{r['exp_name'].replace('.', '_')}.lean")
        p = subprocess.run([emit, r["rel"], r["src"], r["exp_name"], r["pfx"], out_p], capture_output=True, text=True)
        if p.returncode == 0 and os.path.exists(out_p):
            emitted.append((idx, r, out_p))

    hash_req = [{"id": "compiler", "file": emit}, {"id": "empty", "utf8": ""}]
    for idx, r, out_p in emitted:
        hash_req.append({"id": f"src:{idx}", "file": r["src"]})
        hash_req.append({"id": f"out:{idx}", "file": out_p})
        settings_val = {"pfx": r["pfx"], "exp_name": r["exp_name"], "maxAtoms": 2000000, "maxDepth": 1024}
        hash_req.append({"id": f"set:{idx}", "utf8": json.dumps(settings_val, sort_keys=True)})
    h = batch_hash(hash_req)

    rule = "lexlean-selfhost-surface-lower/1"
    key_req = []
    for idx, r, out_p in emitted:
        key_payload = json.dumps({
            "rule": rule, "compiler": h["compiler"], "source": h[f"src:{idx}"],
            "imports": h["empty"], "glossaries": h["empty"], "settings": h[f"set:{idx}"],
        }, sort_keys=True)
        key_req.append({"id": f"key:{idx}", "utf8": key_payload})
    kh = batch_hash(key_req) if key_req else {}

    for idx, r, out_p in emitted:
        settings_val = {"pfx": r["pfx"], "exp_name": r["exp_name"], "maxAtoms": 2000000, "maxDepth": 1024}
        rec = {
            "rule": rule,
            "key": kh[f"key:{idx}"],
            "inputs": {
                "compiler": {"path": emit, "kappa": h["compiler"]},
                "source": {"path": r["src"], "kappa": h[f"src:{idx}"]},
                "imports": {"path": None, "kappa": h["empty"]},
                "glossaries": {"path": None, "kappa": h["empty"]},
                "settings": {"value": settings_val, "kappa": h[f"set:{idx}"]},
            },
            "output": {"path": out_p, "kappa": h[f"out:{idx}"], "bytes": os.path.getsize(out_p)},
            "note": "Shows origin and byte integrity only; does not prove semantic meaning preservation.",
        }
        rec_p = os.path.join(args.cache_dir, f"{idx:04d}_{r['exp_name'].replace('.', '_')}.kappa.json")
        with open(rec_p, "w") as f:
            json.dump(rec, f, indent=2)

    wall = time.monotonic() - t0
    print(json.dumps({
        "command": "populate", "compiler_kappa": h["compiler"],
        "records": len(emitted), "wall_s": round(wall, 3), "exit_code": 0,
    }, indent=2))
    return 0

def cmd_lookup(args):
    cmd = ["python3", KAPPA_CHECK, "--cache-dir", args.cache_dir]
    if args.emit:
        cmd.extend(["--compiler", args.emit])
    p = subprocess.run(cmd, capture_output=True, text=True)
    res = json.loads(p.stdout)
    out = {
        "command": "lookup",
        "reused": res["exit_code"] == 0 and res["valid"] > 0,
        "hits": res["valid"],
        "refused": res["invalid"],
        "failures": res["errors"],
        "wall_s": res["wall_s"],
        "note": "Saved results are hints only; every input, key, and saved output byte was rehashed via the separate kappa checker before reuse. Shows origin and integrity, not meaning preservation.",
        "exit_code": res["exit_code"],
    }
    print(json.dumps(out, indent=2))
    return res["exit_code"]

def cmd_check(args):
    cmd = ["python3", KAPPA_CHECK, "--cache-dir", args.cache_dir]
    if args.compiler:
        cmd.extend(["--compiler", args.compiler])
    p = subprocess.run(cmd, capture_output=True, text=True)
    print(p.stdout.strip())
    return p.returncode

def cmd_prove(args):
    t0 = time.monotonic()
    lean = os.environ.get("LEAN") or shutil.which("lean")
    if not lean:
        print(json.dumps({"command": "prove", "exit_code": None, "result": "NOT RUN: Lean 4 (v4.32.2) not found on PATH; set LEAN to it"}, indent=2))
        return 0
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([args.oleans, os.path.join(BUILD, "runtime")])
    p = subprocess.run([lean, "-M", "5000", args.proof], env=env, capture_output=True, text=True)
    wall = time.monotonic() - t0
    olean_k = kappa_file(os.path.join(args.oleans, "LexLeanSlice/SurfaceLower.olean"))
    print(json.dumps({
        "command": "prove", "proof_file": args.proof,
        "surface_lower_olean_kappa": olean_k, "wall_s": round(wall, 3),
        "exit_code": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip(),
    }, indent=2))
    return p.returncode

def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p_tr = sub.add_parser("translate")
    p_tr.add_argument("tsv")
    p_tr.add_argument("--jobs", type=int, default=1)
    p_tr.add_argument("--runner", default=DEFAULT_RUNNER)
    p_pop = sub.add_parser("populate")
    p_pop.add_argument("tsv")
    p_pop.add_argument("--emit", default=DEFAULT_EMIT)
    p_pop.add_argument("--cache-dir", default=DEFAULT_CACHE)
    p_lk = sub.add_parser("lookup")
    p_lk.add_argument("--cache-dir", default=DEFAULT_CACHE)
    p_lk.add_argument("--emit", default=None)
    p_ck = sub.add_parser("check")
    p_ck.add_argument("--cache-dir", default=DEFAULT_CACHE)
    p_ck.add_argument("--compiler", default=None)
    p_pr = sub.add_parser("prove")
    p_pr.add_argument("--proof", default=PROOF_FILE)
    p_pr.add_argument("--oleans", default=DEFAULT_OLEANS)
    args = ap.parse_args()
    if args.cmd == "translate": sys.exit(cmd_translate(args))
    elif args.cmd == "populate": sys.exit(cmd_populate(args))
    elif args.cmd == "lookup": sys.exit(cmd_lookup(args))
    elif args.cmd == "check": sys.exit(cmd_check(args))
    elif args.cmd == "prove": sys.exit(cmd_prove(args))

if __name__ == "__main__":
    main()
