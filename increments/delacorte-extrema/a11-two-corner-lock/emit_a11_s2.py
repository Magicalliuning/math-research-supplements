#!/usr/bin/env python3
"""Export & emit exact integer Stage-1 + Stage-2 pure-Init Lean 4.33.1 certificate
for arbitrary n using DelacorteS2Core / DelacorteS2Check.
"""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, "/home/jizuo/agy-topic08/a9_certs/lp")
from solve import board, solve as solve1d
from export import exact as exact1d
from solve2d import stage1_cert, solve_stage2, round_stage2


def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def fmt_list_int(xs) -> str:
    return "[" + ",".join(fmt_int(int(x)) for x in xs) + "]"


def fmt_list_nat(xs) -> str:
    return "[" + ",".join(str(int(x)) for x in xs) + "]"


def fmt_list_list_int(xss) -> str:
    return "[" + ",".join(fmt_list_int(xs) for xs in xss) + "]"


def fmt_pairs_nat(ps) -> str:
    return "[" + ",".join(f"({int(a)},{int(b)})" for a, b in ps) + "]"


def fmt_pairs_nat_int(ps) -> str:
    return "[" + ",".join(f"({int(a)},{fmt_int(int(b))})" for a, b in ps) + "]"


def verify_s1s2_any(n, s1, dom, s2, pin, forbid, target):
    N = n * n
    X, R, phi, w = board(n)
    sc1 = s1["scale"]
    gap1 = s1["total"] - 4 * sc1 * (target + 1)
    assert gap1 >= 0, f"S1 already killed! gap1={gap1}"
    g1 = [{} for _ in range(N)]
    for j, b in enumerate(s1["bands"]):
        for idx, i1 in enumerate(b["free"]):
            g1[i1 - 1][j] = (b["axes"][0]["rows"][idx], b["axes"][1]["rows"][idx])
    pin_vals = set(pin.values())
    forb = forbid or {}
    for i1 in range(1, N + 1):
        allowed = [pin[i1]] if i1 in pin else [s for s in range(N) if s not in pin_vals and s not in forb.get(i1, ())]
        for s in allowed:
            sx, sy = divmod(s, n)
            fee = sum(g1[i1 - 1][j][0][sx] + g1[i1 - 1][j][1][sy] for j in s1["menu"][i1 - 1])
            sl = s1["rows"][i1 - 1] + s1["cols"][s] + fee - sc1 * int(w[i1]) * int(R[s])
            assert sl >= 0, f"S1 infeasible i={i1} s={s} sl={sl}"
            if i1 not in pin:
                assert (s in dom[i1]) or sl > gap1, f"S1 dom miss i={i1} s={s} sl={sl} gap1={gap1}"
    sc2 = s2["scale"]
    assert s2["total"] < 4 * sc2 * (target + 1), f"S2 not killed: {s2['total']} >= {4*sc2*(target+1)}"
    return gap1


def emit_s1s2_lean(mod_name: str, n: int, target: int, pin: dict, forbid: dict, s1: dict, dom: dict, s2: dict, gap1: int, out_path: Path):
    N = n * n
    X, R, phi, w = board(n)
    phiL = [int(phi[d]) for d in range(N // 2 + 1)]
    wL = [int(w[i]) for i in range(1, N + 1)]
    pins0 = sorted((int(k) - 1, int(v)) for k, v in pin.items())
    forbMs = [0] * N
    for k, seats in (forb_dict := (forbid or {})).items():
        m = 0
        for s in seats:
            m |= (1 << int(s))
        forbMs[int(k) - 1] = m

    pin0 = {int(k) - 1: int(v) for k, v in pin.items()}
    domL = []
    domMs = []
    for i0 in range(N):
        i1 = i0 + 1
        ds = [pin0[i0]] if i0 in pin0 else sorted(int(s) for s in dom[i1])
        domL.append(ds)
        m = 0
        for s in ds:
            m |= (1 << s)
        domMs.append(m)

    # S1 bands and menus
    b1_defs = []
    b1_names = []
    slot_lookup = {}
    for bid, b in enumerate(s1["bands"]):
        d = int(b["d"])
        rate = int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(i) - 1 for i in b["free"]]
        frozen0 = [int(i) - 1 for i in b["frozen"]]
        for sl, i0 in enumerate(free0):
            slot_lookup[(bid, i0)] = sl
        rX, pX, mX = b["axes"][0]["rows"], b["axes"][0]["pot"], int(b["axes"][0]["margin"])
        rY, pY, mY = b["axes"][1]["rows"], b["axes"][1]["pot"], int(b["axes"][1]["margin"])
        nm = f"b1_{bid}"
        b1_names.append(nm)
        b1_defs.append(
            f"private def {nm} : Band1 :=\n"
            f"  ⟨{d},{fmt_int(rate)},{fmt_int(bX)},{fmt_int(bY)},{fmt_list_nat(free0)},{fmt_list_nat(frozen0)},\n"
            f"   {fmt_list_list_int(rX)},{fmt_list_list_int(rY)},\n"
            f"   {fmt_list_list_int(pX)},{fmt_list_list_int(pY)},{fmt_int(mX)},{fmt_int(mY)}⟩"
        )
    menus1 = [[(int(bid), slot_lookup[(int(bid), i0)]) for bid in s1["menu"][i0]] for i0 in range(N)]

    # S2 bands (b0 + b1 + b2 + b3) and menus
    b2_defs = []
    b2_names = []
    d_to_bid = {}
    bid2 = 0
    for d in range(1, N // 2 + 1):
        mults = [i1 for i1 in range(1, N + 1) if i1 % d == 0]
        if len(mults) >= 2 and all(i1 in pin for i1 in mults):
            Z0 = sum(int(X[pin[i1], 0]) for i1 in mults)
            Z1 = sum(int(X[pin[i1], 1]) for i1 in mults)
            rate = int(s2["scale"]) * int(phi[d])
            frozen0 = [i1 - 1 for i1 in mults]
            nm = f"b2_{bid2}"
            b2_names.append(nm)
            d_to_bid[d] = bid2
            b2_defs.append(f"private def {nm} : BandAny := .b0 {d} {fmt_int(rate)} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_list_nat(frozen0)}")
            bid2 += 1
    for b in s2["bands1"]:
        d = int(b["d"])
        rate = int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(i) - 1 for i in b["free"]]
        frozen0 = [int(i) - 1 for i in b["frozen"]]
        rX, pX, mX = b["axes"][0]["rows"], b["axes"][0]["pot"], int(b["axes"][0]["margin"])
        rY, pY, mY = b["axes"][1]["rows"], b["axes"][1]["pot"], int(b["axes"][1]["margin"])
        nm = f"b2_{bid2}"
        b2_names.append(nm)
        d_to_bid[d] = bid2
        b2_defs.append(
            f"private def {nm} : BandAny :=\n"
            f"  .b1 {d} {fmt_int(rate)} {fmt_int(bX)} {fmt_int(bY)} {fmt_list_nat(free0)} {fmt_list_nat(frozen0)}\n"
            f"    {fmt_list_list_int(rX)} {fmt_list_list_int(rY)}\n"
            f"    {fmt_list_list_int(pX)} {fmt_list_list_int(pY)} {fmt_int(mX)} {fmt_int(mY)}"
        )
        bid2 += 1
    for b in s2["bands2"]:
        d = int(b["d"])
        rate = int(b["rate"])
        Z0, Z1 = int(b["Z"][0]), int(b["Z"][1])
        mg = int(b["margin"])
        a0, b0_ = int(b["free"][0]) - 1, int(b["free"][1]) - 1
        frozen0 = [int(i) - 1 for i in b["frozen"]]
        rA = sorted((int(k), int(v)) for k, v in b["rA"].items())
        rB = sorted((int(k), int(v)) for k, v in b["rB"].items())
        nm = f"b2_{bid2}"
        b2_names.append(nm)
        d_to_bid[d] = bid2
        b2_defs.append(
            f"private def {nm} : BandAny :=\n"
            f"  .b2 {d} {fmt_int(rate)} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_int(mg)} {a0} {b0_} {fmt_list_nat(frozen0)}\n"
            f"    {fmt_pairs_nat_int(rA)}\n"
            f"    {fmt_pairs_nat_int(rB)}"
        )
        bid2 += 1
    P = 2 * n - 1
    for b in s2["bands3"]:
        d = int(b["d"])
        rate = int(b["rate"])
        Z0, Z1 = int(b["Z"][0]), int(b["Z"][1])
        mg = int(b["margin"])
        a0, b0_, c0 = int(b["free"][0]) - 1, int(b["free"][1]) - 1, int(b["free"][2]) - 1
        frozen0 = [int(i) - 1 for i in b["frozen"]]
        rA = sorted((int(k), int(v)) for k, v in b["rA"].items())
        rB = sorted((int(k), int(v)) for k, v in b["rB"].items())
        rC = sorted((int(k), int(v)) for k, v in b["rC"].items())
        grid = [[-1] * P for _ in range(P)]
        for px, py, pv in b["pot_ab"]:
            ix = (int(px) + 2 * (n - 1)) // 2
            iy = (int(py) + 2 * (n - 1)) // 2
            assert 0 <= ix < P and 0 <= iy < P and (int(px) + 2 * (n - 1)) % 2 == 0 and (int(py) + 2 * (n - 1)) % 2 == 0
            grid[ix][iy] = int(pv)
        nm = f"b2_{bid2}"
        b2_names.append(nm)
        d_to_bid[d] = bid2
        b2_defs.append(
            f"private def {nm} : BandAny :=\n"
            f"  .b3 {d} {fmt_int(rate)} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_int(mg)} {a0} {b0_} {c0} {fmt_list_nat(frozen0)}\n"
            f"    {fmt_pairs_nat_int(rA)}\n"
            f"    {fmt_pairs_nat_int(rB)}\n"
            f"    {fmt_pairs_nat_int(rC)}\n"
            f"    {fmt_list_list_int(grid)}"
        )
        bid2 += 1

    # S2 menu for each label i0: list of bid2 where i0 is free
    menus2 = [[] for _ in range(N)]
    for b in s2["bands1"]:
        bid = d_to_bid[int(b["d"])]
        for i1 in b["free"]:
            menus2[int(i1) - 1].append(bid)
    for b in s2["bands2"]:
        bid = d_to_bid[int(b["d"])]
        for i1 in b["free"]:
            menus2[int(i1) - 1].append(bid)
    for b in s2["bands3"]:
        bid = d_to_bid[int(b["d"])]
        for i1 in b["free"]:
            menus2[int(i1) - 1].append(bid)
    menus2 = [sorted(set(ms)) for ms in menus2]

    # S2 rows/cols arrays from s2["U"] / s2["V"] (matching round_stage2)
    sc2 = int(s2["scale"])
    r2 = [sc2 * int(w[i0 + 1]) * int(R[pin[i0 + 1]]) if (i0 + 1) in pin else int(s2["U"][i0 + 1]) for i0 in range(N)]
    pin_vals = set(pin.values())
    c2 = [0 if s in pin_vals else int(s2["V"][s]) for s in range(N)]

    # Dynamically chunk bands2 for low-RAM kernel rfl (all b0+b1 in 1 chunk, b2 in chunks of 10, b3 in chunks of 2)
    n_b01 = bid2 - len(s2["bands2"]) - len(s2["bands3"])
    n_b2 = len(s2["bands2"])
    n_b3 = len(s2["bands3"])
    chunks = []
    if n_b01 > 0:
        chunks.append(n_b01)
    rem = n_b2
    while rem > 0:
        chunks.append(min(10, rem))
        rem -= min(10, rem)
    rem = n_b3
    while rem > 0:
        chunks.append(min(2, rem))
        rem -= min(2, rem)
    # Emit take/drop chunk theorems
    s2_chunk_lines = [
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        "private theorem ok_s2_nb : checkS2NoBands nVal phiL wL pins sc2 r2 c2 domL bands2 menus2 = true := by rfl",
        "",
    ]
    cur_expr = "bands2"
    for ci, csz in enumerate(chunks[:-1]):
        s2_chunk_lines += [
            "set_option maxRecDepth 200000 in",
            "set_option maxHeartbeats 40000000 in",
            f"private theorem ok_s2_b{ci} : ({cur_expr}.take {csz}).all (fun b => b.verify nVal phiL pins domL sc2) = true := by rfl",
            "",
        ]
        cur_expr = f"({cur_expr}.drop {csz})"
    last_ci = len(chunks) - 1
    s2_chunk_lines += [
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        f"private theorem ok_s2_b{last_ci} : {cur_expr}.all (fun b => b.verify nVal phiL pins domL sc2) = true := by rfl",
        "",
    ]
    comb = f"ok_s2_b{last_ci}"
    for ci in range(last_ci - 1, -1, -1):
        comb = f"(list_all_of_take_drop {chunks[ci]} _ ok_s2_b{ci} {comb})"
    s2_chunk_lines += [
        "private theorem ok_s2 : checkS2 nVal phiL wL pins sc2 r2 c2 domL bands2 menus2 = true :=",
        f"  checkS2_of_parts ok_s2_nb {comb}",
    ]

    lines = [
        "import DelacorteS2Check",
        "",
        f"namespace {mod_name}",
        "open DelacorteS2Any",
        "",
        f"def nVal : Nat := {n}",
        f"def targetVal : Int := {target}",
        f"def phiL : List Int := {fmt_list_int(phiL)}",
        f"def wL : List Int := {fmt_list_int(wL)}",
        f"def pins : List (Nat × Nat) := {fmt_pairs_nat(pins0)}",
        f"def forbMs : List Nat := {fmt_list_nat(forbMs)}",
        f"private def domL : List (List Nat) := [" + ",".join(fmt_list_nat(d) for d in domL) + "]",
        f"private def domMs : List Nat := {fmt_list_nat(domMs)}",
        "",
        f"private def sc1 : Int := {int(s1['scale'])}",
        f"private def gap1 : Int := {int(gap1)}",
        f"private def r1 : List Int := {fmt_list_int(s1['rows'])}",
        f"private def c1 : List Int := {fmt_list_int(s1['cols'])}",
        *b1_defs,
        f"private def bands1 : List Band1 := [{','.join(b1_names)}]",
        "private def menus1 : List (List (Nat × Nat)) := [" + ",".join(fmt_pairs_nat(m) for m in menus1) + "]",
        "",
        f"private def sc2 : Int := {sc2}",
        f"private def r2 : List Int := {fmt_list_int(r2)}",
        f"private def c2 : List Int := {fmt_list_int(c2)}",
        *b2_defs,
        f"private def bands2 : List BandAny := [{','.join(b2_names)}]",
        "private def menus2 : List (List Nat) := [" + ",".join(fmt_list_nat(m) for m in menus2) + "]",
        "",
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        "private theorem ok_s1 : checkS1 nVal phiL wL pins sc1 gap1 r1 c1 forbMs domMs bands1 menus1 = true := by rfl",
        "",
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        "private theorem ok_dm : checkDomMasks domL domMs = true := by rfl",
        "",
        "private theorem ok_domL : domL.length = nVal * nVal := by rfl",
        "",
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        "private theorem ok_gap : sumI r1 + sumI c1 + sumElem (fun b => b.mX + b.mY) bands1 - gap1 ≤ sc1 * (4 * (targetVal + 1)) := by decide",
        "",
        *s2_chunk_lines,
        "",
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        "private theorem ok_tot : sumI r2 + sumI c2 + sumElem BandAny.margin bands2 < sc2 * (4 * (targetVal + 1)) := by decide",
        "",
        "theorem kill (q : BijN nVal) (ob : ObeysPins pins q.f) (hforb : AvoidsForb forbMs q.f) :",
        "    scoreLHS nVal phiL wL q.f < 4 * (targetVal + 1) :=",
        "  checkS1S2_kill ok_s1 ok_dm ok_domL ok_gap ok_s2 ok_tot (by decide) (by decide) q ob hforb",
        "",
        f"end {mod_name}",
        "",
    ]
    out_path.write_text("\n".join(lines))
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)", flush=True)


def emit_s1_kill_lean(mod_name: str, n: int, target: int, pin: dict, forbid: dict, s1: dict, out_path: Path):
    N = n * n
    _, _, phi, w = board(n)
    phiL = [int(phi[d]) for d in range(N // 2 + 1)]
    wL = [int(w[i]) for i in range(1, N + 1)]
    pins0 = sorted((int(k) - 1, int(v)) for k, v in pin.items())
    forbMs = [0] * N
    for k, seats in (forbid or {}).items():
        m = 0
        for s in seats:
            m |= (1 << int(s))
        forbMs[int(k) - 1] = m
    domMs = [0] * N
    b1_defs, b1_names, slot_lookup = [], [], {}
    for bid, b in enumerate(s1["bands"]):
        d, rate = int(b["d"]), int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(i) - 1 for i in b["free"]]
        frozen0 = [int(i) - 1 for i in b["frozen"]]
        for sl, i0 in enumerate(free0):
            slot_lookup[(bid, i0)] = sl
        rX, pX, mX = b["axes"][0]["rows"], b["axes"][0]["pot"], int(b["axes"][0]["margin"])
        rY, pY, mY = b["axes"][1]["rows"], b["axes"][1]["pot"], int(b["axes"][1]["margin"])
        nm = f"b1_{bid}"
        b1_names.append(nm)
        b1_defs.append(
            f"private def {nm} : Band1 :=\n"
            f"  ⟨{d},{fmt_int(rate)},{fmt_int(bX)},{fmt_int(bY)},{fmt_list_nat(free0)},{fmt_list_nat(frozen0)},\n"
            f"   {fmt_list_list_int(rX)},{fmt_list_list_int(rY)},\n"
            f"   {fmt_list_list_int(pX)},{fmt_list_list_int(pY)},{fmt_int(mX)},{fmt_int(mY)}⟩"
        )
    menus1 = [[(int(bid), slot_lookup[(int(bid), i0)]) for bid in s1["menu"][i0]] for i0 in range(N)]
    lines = [
        "import DelacorteS2Check",
        "",
        f"namespace {mod_name}",
        "open DelacorteS2Any",
        "",
        f"def nVal : Nat := {n}",
        f"def targetVal : Int := {target}",
        f"def phiL : List Int := {fmt_list_int(phiL)}",
        f"def wL : List Int := {fmt_list_int(wL)}",
        f"def pins : List (Nat × Nat) := {fmt_pairs_nat(pins0)}",
        f"def forbMs : List Nat := {fmt_list_nat(forbMs)}",
        f"private def domMs : List Nat := {fmt_list_nat(domMs)}",
        f"private def sc1 : Int := {int(s1['scale'])}",
        f"private def r1 : List Int := {fmt_list_int(s1['rows'])}",
        f"private def c1 : List Int := {fmt_list_int(s1['cols'])}",
        *b1_defs,
        f"private def bands1 : List Band1 := [{','.join(b1_names)}]",
        "private def menus1 : List (List (Nat × Nat)) := [" + ",".join(fmt_pairs_nat(m) for m in menus1) + "]",
        "",
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        "private theorem ok_s1 : checkS1 nVal phiL wL pins sc1 (-1) r1 c1 forbMs domMs bands1 menus1 = true := by rfl",
        "",
        "set_option maxRecDepth 200000 in",
        "set_option maxHeartbeats 40000000 in",
        "private theorem ok_tot : sumI r1 + sumI c1 + sumElem (fun b => b.mX + b.mY) bands1 < sc1 * (4 * (targetVal + 1)) := by decide",
        "",
        "theorem kill (q : BijN nVal) (ob : ObeysPins pins q.f) (hforb : AvoidsForb forbMs q.f) :",
        "    scoreLHS nVal phiL wL q.f < 4 * (targetVal + 1) := by",
        "  by_cases hres : scoreLHS nVal phiL wL q.f < 4 * (targetVal + 1)",
        "  · exact hres",
        "  · exfalso",
        "    have h1 := (checkS1_sound ok_s1 q ob hforb).1",
        "    have h2 := ok_tot",
        "    have hsc : (0 : Int) < sc1 := by decide",
        "    have hmul : sc1 * (4 * (targetVal + 1)) ≤ sc1 * scoreLHS nVal phiL wL q.f :=",
        "      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)",
        "    omega",
        "",
        f"end {mod_name}",
        "",
    ]
    out_path.write_text("\n".join(lines))
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    n, T = 11, 1101739
    out_dir = Path("/nas/CodexData/agy-math/topic-08/a11_s2/src")
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Stage-2 kill of 60 non-corner under 120@0
    pin = {120: 0}
    forb = {60: [10, 110, 120]}
    s1, dom, gap_int = stage1_cert(n, pin, target=T, start=6, forbid=forb)
    assert dom is not None
    m2 = solve_stage2(n, pin, dom, target=T, start=6, lim2d=3)
    print(f"n11_L60_corners S2 float bound = {m2['bound']:.4f} (T={T}) [{time.time()-t0:.1f}s]", flush=True)
    for sc in (4, 8, 16, 32, 64):
        s2 = round_stage2(m2, scale=sc)
        if s2["total"] < 4 * sc * (T + 1):
            gap1 = verify_s1s2_any(n, s1, dom, s2, pin, forb, T)
            print(f"n11_L60_corners S2 EXACT INT KILL sc={sc} cap={(s2['total']-1)//(4*sc)} < {T+1}!", flush=True)
            emit_s1s2_lean("Cert_n11_L60_corners_S2", n, T, pin, forb, s1, dom, s2, gap1, out_dir / "Cert_n11_L60_corners_S2.lean")
            break
    else:
        raise RuntimeError("Failed to round S2 kill for n11_L60_corners")

    # 2. Pure Stage-1 kill of adjacent corners (120@0, 60@10)
    pin_adj = {120: 0, 60: 10}
    m_adj = solve1d(n, pin_adj, lim=8, pair=False, method="highs-ipm", start=6)
    for sc in (1, 2, 4, 8, 16):
        c_adj = exact1d(m_adj, 6, sc)
        if c_adj["total"] < 4 * sc * (T + 1):
            print(f"n11_L60_adj S1 EXACT INT KILL sc={sc} cap={(c_adj['total']-1)//(4*sc)} < {T+1}!", flush=True)
            emit_s1_kill_lean("Cert_n11_L60_adj_S1", n, T, pin_adj, {}, c_adj, out_dir / "Cert_n11_L60_adj_S1.lean")
            break
    else:
        raise RuntimeError("Failed to round S1 kill for n11_L60_adj")
