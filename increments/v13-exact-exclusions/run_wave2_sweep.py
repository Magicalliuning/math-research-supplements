#!/usr/bin/env python3
"""Wave-2 orchestrator for Topic 23: propose with `propose_near_v6` (margin=300/100, short_extra, ej, near)
and IMMEDIATELY verify every closed cert with zero-float `wave1_before_exact_verify.py --tamper-test`!
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wave1_exact_verify import S, PI_LO, fl_div, cos_reach_hi_exact
import wave1_before_exact_verify as ver


def load_tsv(tsv_path):
    trees = {}
    with open(tsv_path) as f:
        for line in f:
            parts = line.strip().split("\t")
            if len(parts) >= 5:
                word, h, d, sig, tid = parts[0], int(parts[1]), int(parts[2]), parts[3], int(parts[4])
                trees[tid] = {"tid": tid, "word": word, "h": h, "d": d, "sig": sig}
    return trees


def parse_tree_cfg(word):
    """Decode a 13-char preorder tree word into (shifted, al, ash, short_extra, extra1_pos, extra1_len, extra2_pos)."""
    depths, parents = ver.decode_preorder_word(word)
    h = max(depths)
    rchildren = [i for i in range(1, len(depths)) if parents[i] == 0]
    if rchildren == [1] and all(parents[i] == i - 1 for i in range(2, h + 1)):
        shifted = 1
        root_idx = 1
        al = h - 1
    else:
        assert all(parents[i] == i - 1 for i in range(1, h + 1))
        shifted = 0
        root_idx = 0
        al = h

    children = {i: [] for i in range(len(depths))}
    for i in range(h + 1, len(depths)):
        children[parents[i]].append(i)

    ash = 0
    short_extra = 0
    short_extra2 = 0
    extras = []
    for u in range(root_idx, h + 1):
        for c in children[u]:
            attach = u - root_idx
            stack = [c]
            nodes = []
            while stack:
                v = stack.pop()
                nodes.append(v)
                stack.extend(children[v])
            splits = [v for v in nodes if len(children[v]) > 1]
            if not splits:
                blen = len(nodes)
                if attach == 0 and ash == 0:
                    ash = blen
                else:
                    extras.append((attach, blen))
            else:
                if attach != 0 or ash != 0:
                    return None
                rel_depths = sorted(depths[v] - depths[root_idx] for v in nodes)
                main_len = max(rel_depths)
                rem = list(rel_depths)
                for d_need in range(1, main_len + 1):
                    if d_need not in rem:
                        return None
                    rem.remove(d_need)
                if not (1 <= len(rem) <= 2) or not all(2 <= d <= main_len for d in rem):
                    return None
                ash = main_len
                short_extra = rem[0]
                short_extra2 = rem[1] if len(rem) == 2 else 0

    # Order extras: if two branches at attach==0 (e.g. ash + another short branch), put longest in ash
    extras.sort(key=lambda x: (-x[1], -x[0]))
    extra1_pos, extra1_len, extra2_pos = -1, 0, -1
    if len(extras) >= 1:
        extra1_pos, extra1_len = extras[0]
    if len(extras) >= 2:
        if extras[1][1] != 1:
            return None
        extra2_pos = extras[1][0]
    if len(extras) > 2:
        return None
    # Verify round-trip against exact topology checker!
    ver.verify_tree_topology_exact(word, shifted, al, ash, extra1_pos, extra1_len, extra2_pos,
                                   short_extra=short_extra, short_extra2=short_extra2)
    return {
        "shifted": shifted, "al": al, "ash": ash, "short_extra": short_extra, "short_extra2": short_extra2,
        "extra1_pos": extra1_pos, "extra1_len": extra1_len, "extra2_pos": extra2_pos,
    }


def max_sound_treq_10k(n_pos, cfg, x_lbs):
    lo, hi = 1, 3332
    best = 1
    while lo <= hi:
        mid = (lo + hi) // 2
        t_req = fl_div(mid * S, 10000)
        if ver.verify_t_req_exact(n_pos, cfg["al"], cfg["ash"], cfg["extra1_pos"], cfg["extra1_len"],
                                  cfg["extra2_pos"], x_lbs, t_req,
                                  short_extra=cfg["short_extra"], short_extra2=cfg["short_extra2"]):
            best = mid
            lo = mid + 1
        else:
            hi = mid - 1
    return best


def build_schedules(cfg):
    al = cfg["al"]
    ash = cfg["ash"]
    sh = cfg["shifted"]
    c2_hi = cos_reach_hi_exact(2, PI_LO)

    def make_stage_args(pairs):
        x_lbs = {1: 0, 2: -c2_hi}
        args = []
        for n_pos, thr in pairs:
            if n_pos >= al:
                return None
            treq = max_sound_treq_10k(n_pos, cfg, x_lbs)
            args.append(f"{n_pos}:{thr}:{treq}")
            x_lbs[n_pos] = max(x_lbs.get(n_pos, -2 * S), fl_div(thr * S, 100))
        return args

    raw_lists = []
    if al == 11:
        raw_lists = [
            [(2, 14), (3, 24), (4, 34), (5, 46), (6, 56), (7, 68), (8, 101)],
            [(3, 20), (4, 30), (5, 42), (6, 52), (7, 64), (8, 101)],
            [(3, 28), (4, 35), (5, 48), (6, 58), (7, 70), (8, 101)],
        ]
    elif al == 10:
        if ash >= 2:
            raw_lists = [
                [(2, 16), (3, 32), (4, 40), (5, 52), (6, 64), (7, 101)],
                [(2, 14), (3, 28), (4, 36), (5, 48), (6, 60), (7, 101)],
                [(3, 28), (4, 36), (5, 48), (6, 60), (7, 101)],
            ]
        else:
            raw_lists = [
                [(3, 28), (4, 35), (5, 48), (6, 58), (7, 101)],
                [(3, 24), (4, 32), (5, 44), (6, 54), (7, 101)],
                [(3, 30), (4, 38), (5, 50), (6, 62), (7, 101)],
            ]
    elif al == 9:
        if ash >= 3:
            raw_lists = [
                [(2, 14), (3, 26), (4, 38), (5, 54), (6, 101)],
                [(2, 12), (3, 23), (4, 36), (5, 50), (6, 101)],
            ]
        elif ash == 2:
            raw_lists = [
                [(2, 16), (3, 34), (4, 41), (5, 55), (6, 101)],
                [(2, 14), (3, 30), (4, 38), (5, 50), (6, 101)],
                [(3, 30), (4, 38), (5, 52), (6, 101)],
            ]
        else:
            raw_lists = [
                [(3, 28), (4, 36), (5, 48), (6, 101)],
                [(3, 44), (4, 54), (5, 64), (6, 74), (7, 101)],
                [(3, 24), (4, 32), (5, 44), (6, 101)],
            ]
    elif al == 8:
        if ash >= 3:
            raw_lists = [
                [(2, 12), (3, 23), (4, 36), (5, 101)],
                [(2, 10), (3, 21), (4, 33), (5, 48), (6, 101)],
                [(2, 14), (3, 26), (4, 38), (5, 52), (6, 101)],
            ]
        elif ash == 2:
            raw_lists = [
                [(2, 14), (3, 28), (4, 40), (5, 55), (6, 101)],
                [(2, 12), (3, 24), (4, 36), (5, 101)],
            ]
        else:
            raw_lists = [
                [(2, 14), (3, 26), (4, 38), (5, 101)],
            ]
    elif al == 7:
        if ash >= 3:
            raw_lists = [
                [(2, 12), (3, 24), (4, 38), (5, 101)],
                [(2, 10), (3, 21), (4, 34), (5, 101)],
                [(2, 14), (3, 26), (4, 40), (5, 101)],
            ]
        else:
            raw_lists = [
                [(2, 14), (3, 26), (4, 40), (5, 101)],
            ]
    out = []
    for pairs in raw_lists:
        sa = make_stage_args(pairs)
        if sa:
            out.append(sa)
    return out


def verify_and_record(cert_path, out_ver_path, tag):
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    res = ver.verify_before_cert_exact(cert)
    res["file"] = os.path.basename(cert_path)
    res["sha256"] = sha
    res["tamper_rejected"] = ver.run_tamper_tests(cert)
    with open(out_ver_path, "w") as f:
        json.dump(res, f, indent=2)
    print(f"[{tag}] *** ZERO-FLOAT VERIFIED tid={res['tid']} leaves={res['total_leaves']} tau={res['total_tau_leaves']} dt={res['elapsed_s']}s tamper={len(res['tamper_rejected'])} ***", flush=True)
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--tsv", default="remainingPd_copy.tsv")
    ap.add_argument("--bin", default="./propose_near_v6")
    ap.add_argument("--cert-dir", default="certs_v6")
    ap.add_argument("--ver-dir", default="verified_v6")
    ap.add_argument("--tids", required=True, help="Comma-separated list of tids")
    ap.add_argument("--margins", default="300,100", help="Comma-separated margins in 1e-6")
    ap.add_argument("--maxd", type=int, default=30)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--verify-only", action="store_true")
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

        if args.verify_only:
            if not os.path.exists(cert_path):
                print(f"[{args.tag}] MISSING_CERT tid={tid}", flush=True)
                continue
            try:
                if verify_and_record(cert_path, ver_path, args.tag):
                    n_ok += 1
            except Exception as ex:
                print(f"[{args.tag}] VERIFY_FAIL tid={tid}: {ex}", flush=True)
            continue

        info = trees.get(tid)
        if not info:
            print(f"[{args.tag}] UNKNOWN tid={tid}", flush=True)
            continue
        cfg = parse_tree_cfg(info["word"])
        if cfg is None:
            print(f"[{args.tag}] INCOMPAT tid={tid} word={info['word']}", flush=True)
            continue

        use_before = cfg["shifted"] == 1
        use_near = (cfg["ash"] >= 2) or (cfg["al"] == 11 and cfg["ash"] >= 1)
        want_ej = (cfg["extra1_pos"] >= 0 and cfg["extra1_len"] == 1 and 1 <= cfg["al"] - cfg["extra1_pos"] <= 3) or \
                  (cfg["extra2_pos"] >= 0 and 1 <= cfg["al"] - cfg["extra2_pos"] <= 3)
        ej_modes = [False, True] if want_ej else [False]
        schedules = build_schedules(cfg)
        closed = False

        # If a cert already exists from an earlier run, try verifying it first!
        if os.path.exists(cert_path) and os.path.getsize(cert_path) > 100:
            try:
                if verify_and_record(cert_path, ver_path, args.tag):
                    n_ok += 1
                    continue
            except Exception as ex:
                print(f"[{args.tag}] EXISTING_CERT_VERIFY_FAIL tid={tid}: {ex} (will re-propose)", flush=True)

        for use_ej in ej_modes:
            if closed:
                break
            for margin in margins:
                if closed:
                    break
                for si, sched in enumerate(schedules):
                    cmd = [args.bin, f"t{tid}", str(cfg["al"]), str(cfg["ash"])]
                    if use_before:
                        cmd.append("before")
                    if use_near:
                        cmd.append("near")
                    if use_ej:
                        cmd.append("ej")
                    if cfg["extra1_pos"] >= 0 and cfg["extra1_len"] > 0:
                        cmd.append(f"extra={cfg['extra1_pos']}:{cfg['extra1_len']}")
                    if cfg["extra2_pos"] >= 0:
                        cmd.append(f"extra2={cfg['extra2_pos']}")
                    if cfg["short_extra"] >= 2:
                        cmd.append(f"short_extra={cfg['short_extra']}")
                    if cfg["short_extra2"] >= 2:
                        cmd.append(f"short_extra2={cfg['short_extra2']}")
                    tmp_cert = cert_path + ".tmp"
                    eff_maxd = max(args.maxd, 40) if use_near else args.maxd
                    cmd.extend([
                        f"maxd={eff_maxd}",
                        f"margin={margin}",
                        f"tid={tid}",
                        f"word={info['word']}",
                        f"shifted={cfg['shifted']}",
                        f"cert={tmp_cert}",
                    ])
                    cmd.extend(sched)
                    t0 = time.time()
                    try:
                        p = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
                        dt = time.time() - t0
                        last_line = [ln.strip() for ln in p.stdout.splitlines() if ln.strip()][-1] if p.stdout.strip() else ""
                        print(f"[{args.tag}] tid={tid} ej={int(use_ej)} m={margin} s{si} rc={p.returncode} dt={dt:.1f}s: {last_line}", flush=True)
                        if p.returncode == 0 and os.path.exists(tmp_cert):
                            os.replace(tmp_cert, cert_path)
                            try:
                                verify_and_record(cert_path, ver_path, args.tag)
                                closed = True
                                n_ok += 1
                                break
                            except Exception as ex:
                                print(f"[{args.tag}] VERIFY_FAIL tid={tid} ej={int(use_ej)} m={margin} s{si}: {ex}", flush=True)
                    except subprocess.TimeoutExpired:
                        print(f"[{args.tag}] TIMEOUT tid={tid} ej={int(use_ej)} m={margin} s{si} ({args.timeout}s)", flush=True)
                    finally:
                        if os.path.exists(tmp_cert):
                            try:
                                os.remove(tmp_cert)
                            except OSError:
                                pass
        if not closed:
            print(f"[{args.tag}] --- STILL_OPEN tid={tid} word={info['word']} h={info['h']} d={info['d']} ---", flush=True)

    print(f"[{args.tag}] === FINISHED: {n_ok}/{len(tids)} ZERO-FLOAT VERIFIED ===", flush=True)


if __name__ == "__main__":
    main()
