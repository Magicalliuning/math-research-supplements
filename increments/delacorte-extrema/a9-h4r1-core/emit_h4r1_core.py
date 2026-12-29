#!/usr/bin/env python3
"""Emit pure-Init DelacorteCore Lean 4.33.1 modules for all 16 H4.R1 certificates
plus the master H4R1_Core.lean theorem.
"""
import json
from pathlib import Path

CERTS_DIR = Path("/home/jizuo/agy-topic08/a9_certs/lp/certs_h4r1")
OUT_SRC = Path("/home/jizuo/agy-topic08/h4r1/src")

S1_ONLY = ["c36", "c30", "c40a", "c40b_1", "k_1_78_63"]
S1S2_ALL = [
    "c40b_9",
    "k_1_62_63", "k_1_62_72", "k_1_62_73",
    "k_1_78_72", "k_1_78_73",
    "k_9_62_63", "k_9_62_72", "k_9_62_73",
    "k_9_78_63", "k_9_78_72", "k_9_78_73",
]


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


def build_pins_0(pin_dict):
    # pin_dict keys are 1-indexed labels (str or int), values are 0-indexed seats
    return sorted((int(k) - 1, int(v)) for k, v in pin_dict.items())


def build_forb_masks(forb_dict):
    masks = [0] * 81
    for k, seats in (forb_dict or {}).items():
        i0 = int(k) - 1
        m = 0
        for s in seats:
            m |= (1 << int(s))
        masks[i0] = m
    return masks


def build_dom_lists_and_masks(dom_dict, pin_dict):
    domL = []
    domMs = []
    pin0 = {int(k) - 1: int(v) for k, v in pin_dict.items()}
    for i0 in range(81):
        i1_str = str(i0 + 1)
        if i0 in pin0:
            ds = [pin0[i0]]
        else:
            ds = sorted(int(s) for s in dom_dict[i1_str])
        domL.append(ds)
        m = 0
        for s in ds:
            m |= (1 << s)
        domMs.append(m)
    return domL, domMs


def emit_s1_bands_and_menus(s1):
    # Convert s1["bands"] (1-indexed free/frozen) -> separate defs b1_k : Band1 + list
    band_defs = []
    band_names = []
    slot_lookup = {}  # (band_idx, label_0idx) -> slot_idx
    for bid, b in enumerate(s1["bands"]):
        d = int(b["d"])
        rate = int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(x) - 1 for x in b["free"]]
        frozen0 = [int(x) - 1 for x in b["frozen"]]
        for sl, i0 in enumerate(free0):
            slot_lookup[(bid, i0)] = sl
        ax0, ax1 = b["axes"][0], b["axes"][1]
        rX = fmt_list_list_int(ax0["rows"])
        rY = fmt_list_list_int(ax1["rows"])
        pX = fmt_list_list_int(ax0["pot"])
        pY = fmt_list_list_int(ax1["pot"])
        mX = fmt_int(int(ax0["margin"]))
        mY = fmt_int(int(ax1["margin"]))
        nm = f"b1_{bid}"
        band_names.append(nm)
        band_defs.append(
            f"def {nm} : Band1 := {{ d := {d}, rate := {fmt_int(rate)}, bX := {fmt_int(bX)}, bY := {fmt_int(bY)}, "
            f"free := {fmt_list_nat(free0)}, frozen := {fmt_list_nat(frozen0)}, "
            f"rX := {rX}, rY := {rY}, pX := {pX}, pY := {pY}, mX := {mX}, mY := {mY} }}"
        )
    menus = []
    for i0 in range(81):
        m = [(int(bid), slot_lookup[(int(bid), i0)]) for bid in s1["menu"][i0]]
        menus.append(fmt_pairs_nat(m))
    return "\n".join(band_defs), "[" + ",".join(band_names) + "]", "[" + ",".join(menus) + "]"


PHI9 = [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
W9 = [81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]


def coord9(x: int) -> int:
    return 2 * x - 8


def rad9(s: int) -> int:
    return coord9(s // 9) ** 2 + coord9(s % 9) ** 2


def emit_s2_bands_and_menus(s2, pin_dict):
    band_defs = []
    band_names = []
    menus_raw = [[] for _ in range(81)]
    sc2 = int(s2["scale"])

    def add_band(b_str, free0):
        bid = len(band_names)
        nm = f"b2_{bid}"
        band_names.append(nm)
        band_defs.append(f"def {nm} : BandAny := {b_str}")
        for i0 in free0:
            menus_raw[i0].append(bid)

    # Emit BandAny.b0 for every divisor d in 1..40 whose multiples are ALL pinned
    pin_map = {int(k): int(v) for k, v in pin_dict.items()}
    seen_d = set()
    for b in s2["bands1"] + s2["bands2"] + s2["bands3"]:
        seen_d.add(int(b["d"]))
    for d in range(1, 41):
        if d in seen_d:
            continue
        mults = list(range(d, 82, d))
        if all(i in pin_map for i in mults):
            rate = sc2 * PHI9[d]
            Z0 = sum(coord9(pin_map[i] // 9) for i in mults)
            Z1 = sum(coord9(pin_map[i] % 9) for i in mults)
            frozen0 = [i - 1 for i in mults]
            add_band(
                f"BandAny.b0 {d} {fmt_int(rate)} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_list_nat(frozen0)}",
                [],
            )

    for b in s2["bands1"]:
        d = int(b["d"])
        rate = int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(x) - 1 for x in b["free"]]
        frozen0 = [int(x) - 1 for x in b["frozen"]]
        ax0, ax1 = b["axes"][0], b["axes"][1]
        rX = fmt_list_list_int(ax0["rows"])
        rY = fmt_list_list_int(ax1["rows"])
        pX = fmt_list_list_int(ax0["pot"])
        pY = fmt_list_list_int(ax1["pot"])
        mX = fmt_int(int(ax0["margin"]))
        mY = fmt_int(int(ax1["margin"]))
        add_band(
            f"BandAny.b1 {d} {fmt_int(rate)} {fmt_int(bX)} {fmt_int(bY)} "
            f"{fmt_list_nat(free0)} {fmt_list_nat(frozen0)} {rX} {rY} {pX} {pY} {mX} {mY}",
            free0,
        )

    for b in s2["bands2"]:
        d = int(b["d"])
        rate = int(b["rate"])
        Z0, Z1 = int(b["Z"][0]), int(b["Z"][1])
        margin = int(b["margin"])
        a0, b0 = int(b["free"][0]) - 1, int(b["free"][1]) - 1
        frozen0 = [int(x) - 1 for x in b["frozen"]]
        rA = sorted((int(k), int(v)) for k, v in b["rA"].items())
        rB = sorted((int(k), int(v)) for k, v in b["rB"].items())
        add_band(
            f"BandAny.b2 {d} {fmt_int(rate)} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_int(margin)} "
            f"{a0} {b0} {fmt_list_nat(frozen0)} {fmt_pairs_nat_int(rA)} {fmt_pairs_nat_int(rB)}",
            [a0, b0],
        )

    for b in s2["bands3"]:
        d = int(b["d"])
        rate = int(b["rate"])
        Z0, Z1 = int(b["Z"][0]), int(b["Z"][1])
        margin = int(b["margin"])
        a0, b0, c0 = int(b["free"][0]) - 1, int(b["free"][1]) - 1, int(b["free"][2]) - 1
        frozen0 = [int(x) - 1 for x in b["frozen"]]
        rA = sorted((int(k), int(v)) for k, v in b["rA"].items())
        rB = sorted((int(k), int(v)) for k, v in b["rB"].items())
        rC = sorted((int(k), int(v)) for k, v in b["rC"].items())
        grid = [[-1] * 17 for _ in range(17)]
        for px_c, py_c, pv in b["pot_ab"]:
            px_i = (int(px_c) + 16) // 2
            py_i = (int(py_c) + 16) // 2
            assert 2 * px_i - 16 == int(px_c) and 2 * py_i - 16 == int(py_c)
            grid[px_i][py_i] = int(pv)
        add_band(
            f"BandAny.b3 {d} {fmt_int(rate)} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_int(margin)} "
            f"{a0} {b0} {c0} {fmt_list_nat(frozen0)} {fmt_pairs_nat_int(rA)} {fmt_pairs_nat_int(rB)} "
            f"{fmt_pairs_nat_int(rC)} {fmt_list_list_int(grid)}",
            [a0, b0, c0],
        )

    menus_str = "[" + ",".join(fmt_list_nat(m) for m in menus_raw) + "]"
    return "\n".join(band_defs), "[" + ",".join(band_names) + "]", menus_str


def emit_cert_module(name: str):
    data = json.loads((CERTS_DIR / f"{name}.json").read_text())
    mod_name = f"H4R1_{name}"
    kind = data["kind"]
    target = int(data["target"])
    pins0 = build_pins_0(data["pin"])
    forbMs = build_forb_masks(data.get("forbid", {}))
    s1 = data["s1"]
    sc1 = int(s1["scale"])
    rows1 = [int(x) for x in s1["rows"]]
    cols1 = [int(x) for x in s1["cols"]]
    b1_defs, bands1_str, menus1_str = emit_s1_bands_and_menus(s1)

    lines = [
        "import DelacorteCoreCheck",
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
        f"namespace {mod_name}",
        "open DelacorteCore",
        "",
        f"def pins : List (Nat × Nat) := {fmt_pairs_nat(pins0)}",
        f"def forbMs : List Nat := {fmt_list_nat(forbMs)}",
        f"def rows1 : List Int := {fmt_list_int(rows1)}",
        f"def cols1 : List Int := {fmt_list_int(cols1)}",
        b1_defs,
        f"def bands1 : List Band1 := {bands1_str}",
        f"def menus1 : List (List (Nat × Nat)) := {menus1_str}",
    ]

    if kind == "s1":
        domMs = [0] * 81
        lines += [
            f"def domMs : List Nat := {fmt_list_nat(domMs)}",
            "",
            f"theorem ok_s1 : checkS1 pins {sc1} (-1) rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl",
            f"theorem ok_tot : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 < {sc1} * (4 * ({target} + 1)))) = true := by rfl",
            "",
            "theorem kill (q : Bij81) (ob : ObeysPins pins q.f)",
            "    (hforb : ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false) :",
            f"    scoreLHS q.f < 4 * ({target} + 1) :=",
            f"  kill_by_S1 ok_s1 (of_decide_eq_true ok_tot) (by decide) q ob hforb",
        ]
    else:
        assert kind == "s1s2"
        domL, domMs = build_dom_lists_and_masks(data["dom"], data["pin"])
        s2 = data["s2"]
        sc2 = int(s2["scale"])
        gap1 = int(s1["total"]) - 4 * sc1 * (target + 1)
        assert gap1 >= 0
        pin_map = {int(k) - 1: int(v) for k, v in data["pin"].items()}
        rows2 = [
            sc2 * W9[i0] * rad9(pin_map[i0]) if i0 in pin_map else int(s2["U"][str(i0 + 1)])
            for i0 in range(81)
        ]
        cols2 = [0 if s in pin_map.values() else int(s2["V"][str(s)]) for s in range(81)]
        b2_defs, bands2_str, menus2_str = emit_s2_bands_and_menus(s2, data["pin"])
        domL_str = "[" + ",".join(fmt_list_nat(d) for d in domL) + "]"
        lines += [
            f"def domMs : List Nat := {fmt_list_nat(domMs)}",
            f"def domL : List (List Nat) := {domL_str}",
            f"def rows2 : List Int := {fmt_list_int(rows2)}",
            f"def cols2 : List Int := {fmt_list_int(cols2)}",
            b2_defs,
            f"def bands2 : List BandAny := {bands2_str}",
            f"def menus2 : List (List Nat) := {menus2_str}",
            "",
            f"theorem ok_s1 : checkS1 pins {sc1} {gap1} rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl",
            f"theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - {sc1} * (4 * ({target} + 1)) ≤ {gap1})) = true := by rfl",
            "theorem ok_dm : checkDomMasks domL domMs = true := by rfl",
            "theorem ok_domL : domL.length = 81 := rfl",
            f"theorem ok_s2 : checkS2 pins {sc2} rows2 cols2 domL bands2 menus2 = true := by rfl",
            f"theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < {sc2} * (4 * ({target} + 1)))) = true := by rfl",
            "",
            "theorem kill (q : Bij81) (ob : ObeysPins pins q.f)",
            "    (hforb : ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false) :",
            f"    scoreLHS q.f < 4 * ({target} + 1) :=",
            "  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2",
            "    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb",
        ]

    lines += ["", f"end {mod_name}", ""]
    out = OUT_SRC / f"{mod_name}.lean"
    out.write_text("\n".join(lines))
    print(f"Wrote {out.name} ({len(out.read_text())} bytes)")


if __name__ == "__main__":
    for n in S1_ONLY + S1S2_ALL:
        emit_cert_module(n)
