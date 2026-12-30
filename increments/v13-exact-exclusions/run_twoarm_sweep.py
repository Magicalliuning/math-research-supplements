#!/usr/bin/env python3
"""Orchestrator for Family-3 Two-Arm 13-vertex trees: propose with `propose_twoarm_v7` (exact i128 cert)
and IMMEDIATELY verify every closed cert with zero-float `wave1_twoarm_exact_verify.py --tamper-test`!
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wave1_before_exact_verify as bv
import wave1_twoarm_exact_verify as tv


def load_tsv(tsv_path):
    trees = {}
    with open(tsv_path) as f:
        for line in f:
            parts = line.strip().split("\t")
            if len(parts) >= 5:
                word, h, d, sig, tid = parts[0], int(parts[1]), int(parts[2]), parts[3], int(parts[4])
                trees[tid] = {"tid": tid, "word": word, "h": h, "d": d, "sig": sig}
    return trees


def parse_twoarm_cfg(word):
    """Decode a 13-vertex Family-3 two-arm tree word into (kE, kF, sym, ex_arm, ex_dep)."""
    depths, parents = bv.decode_preorder_word(word)
    n = len(depths)
    assert n == 13
    children = [[] for _ in range(n)]
    for v in range(1, n):
        children[parents[v]].append(v)
    r_ch = children[0]
    if len(r_ch) not in (2, 3):
        return None

    def sub_info(u):
        stack = [u]
        nodes = []
        while stack:
            c = stack.pop()
            nodes.append(c)
            stack.extend(children[c])
        deep = max(nodes, key=lambda x: depths[x])
        main = set()
        cur = deep
        while cur != 0:
            main.add(cur)
            cur = parents[cur]
        others = [x for x in nodes if x not in main]
        if len(others) > 1:
            return None
        if others and parents[others[0]] not in main:
            return None
        return (len(main), depths[others[0]] if others else 0)

    subs = [sub_info(c) for c in r_ch]
    if any(s is None for s in subs):
        return None
    # Sort descending by main arm length (longest arm = E, second = F, optional len-1 at R = extra)
    subs.sort(key=lambda x: (-x[0], -x[1]))
    if len(subs) == 3:
        if subs[2] != (1, 0) or subs[0][1] != 0 or subs[1][1] != 0:
            return None
        kE, kF = subs[0][0] - 2, subs[1][0] - 2
        ex_arm, ex_dep = 3, 1
    else:
        (lE, eE), (lF, eF) = subs
        if eE > 0 and eF > 0:
            return None
        kE, kF = lE - 2, lF - 2
        if eE > 0:
            ex_arm, ex_dep = 1, eE
        elif eF > 0:
            ex_arm, ex_dep = 2, eF
        else:
            ex_arm, ex_dep = 0, 0
    if kE < 2 or kF < 2:
        return None
    sym = 1 if (kE == kF and ex_arm == 0) else 0
    tv.verify_twoarm_topology_exact(word, kE, kF, sym, ex_arm, ex_dep)
    return {"kE": kE, "kF": kF, "sym": sym, "ex_arm": ex_arm, "ex_dep": ex_dep}


def verify_and_record(cert_path, ver_path, tag):
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    res = tv.verify_twoarm_cert_exact(cert)
    res["file"] = os.path.basename(cert_path)
    res["sha256"] = sha
    res["tamper_rejected"] = tv.run_tamper_tests(cert)
    tmp = ver_path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(res, f, indent=2)
    os.replace(tmp, ver_path)
    print(f"[{tag}] *** ZERO-FLOAT VERIFIED TWO-ARM tid={res['tid']} leaves={res['total_leaves']} rects={res['total_rect_leaves']} dt={res['elapsed_s']}s tamper={len(res['tamper_rejected'])} ***", flush=True)
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--tsv", default="remainingPd_copy.tsv")
    ap.add_argument("--bin", default="./propose_twoarm_v7")
    ap.add_argument("--cert-dir", default="certs_twoarm")
    ap.add_argument("--ver-dir", default="verified_exact")
    ap.add_argument("--tids", required=True)
    ap.add_argument("--maxd", type=int, default=46)
    ap.add_argument("--maxl", type=int, default=500000)
    ap.add_argument("--margins", default="100,40")
    ap.add_argument("--x2cap", type=int, default=0)
    ap.add_argument("--timeout", type=int, default=1200)
    args = ap.parse_args()

    os.makedirs(args.cert_dir, exist_ok=True)
    os.makedirs(args.ver_dir, exist_ok=True)
    trees = load_tsv(args.tsv)
    tids = [int(x) for x in args.tids.split(",") if x.strip()]
    margins = [int(x) for x in args.margins.split(",") if x.strip()]

    n_ok = 0
    for tid in tids:
        ver_path = os.path.join(args.ver_dir, f"tid{tid}.verified.json")
        cert_path = os.path.join(args.cert_dir, f"tid{tid}.json")
        if os.path.exists(ver_path):
            print(f"[{args.tag}] SKIP_ALREADY_VERIFIED tid={tid}", flush=True)
            n_ok += 1
            continue
        info = trees[tid]
        cfg = parse_twoarm_cfg(info["word"])
        if cfg is None:
            print(f"[{args.tag}] INCOMPAT tid={tid} word={info['word']}", flush=True)
            continue

        closed = False
        for margin in margins:
            if closed:
                break
            tmp_cert = cert_path + ".tmp"
            cmd = [
                args.bin, f"t{tid}", str(cfg["kE"]), str(cfg["kF"]),
                f"sym={cfg['sym']}",
                f"x2cap={args.x2cap}",
                "rEmin=0.0",
                f"maxd={args.maxd}",
                f"maxl={args.maxl}",
                f"margin={margin}",
                "failfast=8",
                f"tid={tid}",
                f"word={info['word']}",
                f"cert={tmp_cert}",
            ]
            if cfg["ex_arm"] > 0:
                cmd.append(f"ex={cfg['ex_arm']}:{cfg['ex_dep']}")
            t0 = time.time()
            try:
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
                dt = time.time() - t0
                out_lines = [ln.strip() for ln in p.stdout.splitlines() if ln.strip()]
                last_line = out_lines[-1] if out_lines else ""
                print(f"[{args.tag}] tid={tid} m={margin} rc={p.returncode} dt={dt:.1f}s: {last_line}", flush=True)
                if p.returncode == 0 and os.path.exists(tmp_cert):
                    os.replace(tmp_cert, cert_path)
                    if args.x2cap == 0:
                        try:
                            verify_and_record(cert_path, ver_path, args.tag)
                            closed = True
                            n_ok += 1
                        except Exception as ex:
                            print(f"[{args.tag}] VERIFY_FAIL tid={tid} m={margin}: {ex}", flush=True)
                    else:
                        print(f"[{args.tag}] CLOSED x2cap=1 half tid={tid} (needs x2cap_comp merge before full verify)", flush=True)
                        closed = True
            except subprocess.TimeoutExpired:
                print(f"[{args.tag}] TIMEOUT tid={tid} m={margin} ({args.timeout}s)", flush=True)
            finally:
                if os.path.exists(tmp_cert):
                    try:
                        os.remove(tmp_cert)
                    except OSError:
                        pass
        if not closed:
            print(f"[{args.tag}] --- STILL_OPEN tid={tid} word={info['word']} ---", flush=True)

    print(f"[{args.tag}] === FINISHED: {n_ok}/{len(tids)} ZERO-FLOAT VERIFIED ===", flush=True)


if __name__ == "__main__":
    main()
