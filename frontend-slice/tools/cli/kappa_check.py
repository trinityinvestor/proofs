#!/usr/bin/env python3
"""Separate standalone kappa checker for LexLean speed records.
Recomputes every kappa (compiler, source, imports, glossaries, settings, key, output)
directly from real bytes and refuses any mismatch.
Shows origin and byte integrity only; does not prove semantic meaning preservation.
"""
import argparse, json, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
KAPPA_BATCH = os.path.join(HERE, "kappa_batch.mjs")

def batch_hash(items):
    p = subprocess.run(["node", KAPPA_BATCH], input=json.dumps(items), text=True, capture_output=True, check=True)
    return json.loads(p.stdout)

def check_records(record_paths, compiler_override=None):
    t0 = time.monotonic()
    recs = []
    errors = []
    hash_req = []
    seen_files = set()

    def add_file(path):
        if path not in seen_files:
            seen_files.add(path)
            hash_req.append({"id": f"file:{path}", "file": path})

    for rp in record_paths:
        try:
            with open(rp) as f:
                rec = json.load(f)
        except Exception as e:
            errors.append({"record": os.path.basename(rp), "reason": f"invalid json: {e}"})
            continue
        inp = rec.get("inputs", {})
        comp_p = compiler_override or inp.get("compiler", {}).get("path", "")
        src_p = inp.get("source", {}).get("path", "")
        out_p = rec.get("output", {}).get("path", "")
        missing = [lbl for lbl, p in [("compiler", comp_p), ("source", src_p), ("output", out_p)] if not p or not os.path.exists(p)]
        if missing:
            errors.append({"record": os.path.basename(rp), "reason": f"missing files: {', '.join(missing)}"})
            continue
        add_file(comp_p)
        add_file(src_p)
        add_file(out_p)
        for fld in ("imports", "glossaries"):
            entry = inp.get(fld, {})
            if entry.get("path"):
                if not os.path.exists(entry["path"]):
                    errors.append({"record": os.path.basename(rp), "reason": f"missing {fld} file: {entry['path']}"})
                    missing.append(fld)
                else:
                    add_file(entry["path"])
        if missing:
            continue
        recs.append((rp, rec, comp_p, src_p, out_p))

    # Hash empty bytes once for absent imports/glossaries, plus each record's canonical settings JSON
    hash_req.append({"id": "utf8:", "utf8": ""})
    for idx, (_, rec, _, _, _) in enumerate(recs):
        settings_json = json.dumps(rec["inputs"]["settings"]["value"], sort_keys=True)
        hash_req.append({"id": f"settings:{idx}", "utf8": settings_json})

    hashes = batch_hash(hash_req) if hash_req else {}

    # Second batch: compute canonical key kappas from recomputed component kappas
    key_req = []
    comp_data = []
    for idx, (rp, rec, comp_p, src_p, out_p) in enumerate(recs):
        inp = rec["inputs"]
        c_k = hashes[f"file:{comp_p}"]
        s_k = hashes[f"file:{src_p}"]
        o_k = hashes[f"file:{out_p}"]
        imp_k = hashes[f"file:{inp['imports']['path']}"] if inp["imports"].get("path") else hashes["utf8:"]
        glo_k = hashes[f"file:{inp['glossaries']['path']}"] if inp["glossaries"].get("path") else hashes["utf8:"]
        set_k = hashes[f"settings:{idx}"]
        key_payload = json.dumps({
            "rule": rec.get("rule", ""),
            "compiler": c_k, "source": s_k, "imports": imp_k,
            "glossaries": glo_k, "settings": set_k,
        }, sort_keys=True)
        key_req.append({"id": f"key:{idx}", "utf8": key_payload})
        comp_data.append((rp, rec, c_k, s_k, imp_k, glo_k, set_k, o_k))

    key_hashes = batch_hash(key_req) if key_req else {}

    valid = 0
    for idx, (rp, rec, c_k, s_k, imp_k, glo_k, set_k, o_k) in enumerate(comp_data):
        inp = rec["inputs"]
        k_k = key_hashes[f"key:{idx}"]
        mismatches = []
        if c_k != inp["compiler"]["kappa"]:
            mismatches.append(f"compiler kappa mismatch: expected {inp['compiler']['kappa']}, got {c_k}")
        if s_k != inp["source"]["kappa"]:
            mismatches.append(f"source kappa mismatch: expected {inp['source']['kappa']}, got {s_k}")
        if imp_k != inp["imports"]["kappa"]:
            mismatches.append(f"imports kappa mismatch: expected {inp['imports']['kappa']}, got {imp_k}")
        if glo_k != inp["glossaries"]["kappa"]:
            mismatches.append(f"glossaries kappa mismatch: expected {inp['glossaries']['kappa']}, got {glo_k}")
        if set_k != inp["settings"]["kappa"]:
            mismatches.append(f"settings kappa mismatch: expected {inp['settings']['kappa']}, got {set_k}")
        if k_k != rec["key"]:
            mismatches.append(f"key kappa mismatch: expected {rec['key']}, got {k_k}")
        if o_k != rec["output"]["kappa"]:
            mismatches.append(f"output kappa mismatch: expected {rec['output']['kappa']}, got {o_k}")
        if mismatches:
            errors.append({"record": os.path.basename(rp), "reason": "; ".join(mismatches)})
        else:
            valid += 1

    wall = time.monotonic() - t0
    return {
        "checked": len(record_paths),
        "valid": valid,
        "invalid": len(errors),
        "errors": errors,
        "wall_s": round(wall, 3),
        "note": "Recomputed every kappa (compiler, source, imports, glossaries, settings, key, output) from real bytes. Shows origin and byte integrity only, not semantic meaning preservation.",
        "exit_code": 0 if not errors and len(record_paths) > 0 else 1,
    }

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache-dir", required=True)
    ap.add_argument("--compiler", default=None)
    args = ap.parse_args()
    recs = sorted(os.path.join(args.cache_dir, f) for f in os.listdir(args.cache_dir) if f.endswith(".kappa.json"))
    res = check_records(recs, compiler_override=args.compiler)
    res["command"] = "check"
    print(json.dumps(res, indent=2))
    sys.exit(res["exit_code"])

if __name__ == "__main__":
    main()
