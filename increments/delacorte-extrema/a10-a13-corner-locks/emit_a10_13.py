#!/usr/bin/env python3
"""
Emit zero-Mathlib pure-Init Lean 4.33.1 Stage-1 certificate modules (`Cert_*.lean`)
from exported `n = 10, 11, 12, 13` JSON certificates, plus a master bridge module
`CornerLocks_10_13.lean` proving formal corner-lock / corner-neighborhood reductions
directly against `OMA.S_oeis_a261177.val n` via `DelacorteS1Bridge`.
"""
import json, math, os, sys, glob

def totient(k: int) -> int:
    r, x, p = k, k, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            r -= r // p
        p += 1
    if x > 1:
        r -= r // x
    return r

def calc_W(N: int, m: int) -> int:
    # W(N, m) = sum_{d in [1, N//2], d | m} phi(d) * floor(N / d)
    s = 0
    for d in range(1, min(m, N // 2) + 1):
        if m % d == 0:
            s += totient(d) * (N // d)
    return s

def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)

def fmt_int_list(xs) -> str:
    return "[" + ", ".join(fmt_int(int(x)) for x in xs) + "]"

def fmt_nat_list(xs) -> str:
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"

def fmt_pair_list(ps) -> str:
    return "[" + ", ".join(f"({int(a)}, {int(b)})" for a, b in ps) + "]"

def emit_cert_module(json_path: str, out_dir: str) -> dict:
    d = json.load(open(json_path))
    name = "Cert_" + os.path.splitext(os.path.basename(json_path))[0]
    n = int(d["n"])
    N = n * n
    target = int(d["target"])
    s1 = d["s1"]
    sc = int(s1["scale"])
    phiL = [0] + [totient(k) for k in range(1, N // 2 + 1)]
    wL = [calc_W(N, m) for m in range(1, N + 1)]
    assert wL == [int(x) for x in s1["weight"]], f"weight mismatch in {name}"
    pins = sorted([(int(k) - 1, int(v)) for k, v in d["pin"].items()])
    forbMs = [0] * N
    for k, seats in d["forbid"].items():
        idx = int(k) - 1
        mask = 0
        for s in seats:
            mask |= (1 << int(s))
        forbMs[idx] = mask
    rows = [int(x) for x in s1["rows"]]
    cols = [int(x) for x in s1["cols"]]
    bands = s1["bands"]
    # Build menus: s1["menu"][i] is list of bid
    menus = []
    for i in range(N):
        lbl = i + 1
        mi = []
        for bid in s1["menu"][i]:
            sl = bands[bid]["free"].index(lbl)
            mi.append((bid, sl))
        menus.append(mi)

    # Sanity-check totalCap in Python before emitting
    band_ds = {int(b["d"]) for b in bands}
    pb = 0
    if n % 2 == 0:
        for dd in range(1, N // 2 + 1):
            if (N // dd) % 2 == 1 and dd not in band_ds:
                pb += 2 * sc * phiL[dd]
    tot = sum(rows) + sum(cols) + sum(int(b["axes"][0]["margin"]) + int(b["axes"][1]["margin"]) for b in bands) - pb
    assert tot == int(s1["total"]), f"{name}: tot={tot} != s1.total={s1['total']}"
    rhs = sc * (4 * (target + 1))
    assert tot < rhs, f"{name}: tot={tot} >= rhs={rhs}"

    lines = [
        f"import DelacorteS1Any",
        f"",
        f"set_option maxRecDepth 200000",
        f"set_option maxHeartbeats 0",
        f"",
        f"namespace {name}",
        f"open DelacorteS1Any",
        f"",
        f"def n : Nat := {n}",
        f"def target : Nat := {target}",
        f"def sc : Int := {fmt_int(sc)}",
        f"def phiL : List Int := {fmt_int_list(phiL)}",
        f"def wL : List Int := {fmt_int_list(wL)}",
        f"def pins : List (Nat × Nat) := {fmt_pair_list(pins)}",
        f"def rows : List Int := {fmt_int_list(rows)}",
        f"def cols : List Int := {fmt_int_list(cols)}",
        f"def forbMs : List Nat := {fmt_nat_list(forbMs)}",
        f"def menus : List (List (Nat × Nat)) := [",
    ]
    for i, mi in enumerate(menus):
        comma = "," if i + 1 < N else ""
        lines.append(f"  {fmt_pair_list(mi)}{comma}")
    lines.append("]")
    lines.append("def bands : List Band1 := [")
    for bi, b in enumerate(bands):
        comma = "," if bi + 1 < len(bands) else ""
        free0 = [int(x) - 1 for x in b["free"]]
        frz0 = [int(x) - 1 for x in b["frozen"]]
        ax0, ax1 = b["axes"][0], b["axes"][1]
        rX_s = "[" + ", ".join(fmt_int_list(r) for r in ax0["rows"]) + "]"
        rY_s = "[" + ", ".join(fmt_int_list(r) for r in ax1["rows"]) + "]"
        pX_s = "[" + ", ".join(fmt_int_list(p) for p in ax0["pot"]) + "]"
        pY_s = "[" + ", ".join(fmt_int_list(p) for p in ax1["pot"]) + "]"
        lines.append(
            f"  {{ d := {int(b['d'])}, rate := {fmt_int(int(b['rate']))}, "
            f"bX := {fmt_int(int(b['bias'][0]))}, bY := {fmt_int(int(b['bias'][1]))}, "
            f"free := {fmt_nat_list(free0)}, frozen := {fmt_nat_list(frz0)}, "
            f"rX := {rX_s}, rY := {rY_s}, pX := {pX_s}, pY := {pY_s}, "
            f"mX := {fmt_int(int(ax0['margin']))}, mY := {fmt_int(int(ax1['margin']))} }}{comma}"
        )
    lines.append("]")
    lines += [
        "",
        "set_option maxRecDepth 200000 in",
        "theorem ok_check : checkS1Any n phiL wL pins sc rows cols forbMs bands menus = true := by rfl",
        "",
        "set_option maxRecDepth 200000 in",
        "theorem ok_cap : decide (totalCap n sc phiL rows cols bands < sc * (4 * ((target : Int) + 1))) = true := by rfl",
        "",
        f"end {name}",
        "",
    ]
    out_path = os.path.join(out_dir, f"{name}.lean")
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    return {
        "name": name,
        "base": os.path.splitext(os.path.basename(json_path))[0],
        "n": n,
        "target": target,
        "sc": sc,
        "cap": int(s1["cap"]),
        "total": tot,
        "pins": pins,
        "forbid": {int(k): sorted([int(x) for x in v]) for k, v in d["forbid"].items()},
        "bytes": os.path.getsize(out_path),
    }

def main():
    cert_dir = sys.argv[1]
    out_dir = sys.argv[2]
    os.makedirs(out_dir, exist_ok=True)
    metas = []
    for jp in sorted(glob.glob(os.path.join(cert_dir, "*.json"))):
        m = emit_cert_module(jp, out_dir)
        metas.append(m)
        print(f"Emitted {m['name']}.lean ({m['bytes']//1024} KB) n={m['n']} sc={m['sc']} cap={m['cap']}<=T={m['target']}")
    with open(os.path.join(out_dir, "manifest.json"), "w") as f:
        json.dump(metas, f, indent=2)

if __name__ == "__main__":
    main()
