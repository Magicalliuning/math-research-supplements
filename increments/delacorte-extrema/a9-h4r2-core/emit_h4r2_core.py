#!/usr/bin/env python3
"""Emit pure-Init DelacorteCore Lean 4.33.1 modules for all H4.R2 certificates,
plus master theorem H4R2_Core.lean (H4 -> 24 7-pin core frames) and
DelacorteBridge9_R2.lean (exact upstream OMA.S_oeis_a261177.val 9 bridge).
"""
import json
from pathlib import Path

CERTS_DIR = Path("/nas/CodexData/agy-math/topic-08/h4_r2/certs")
OUT_SRC = Path("/nas/CodexData/agy-math/topic-08/h4_r2/src")
OUT_SRC.mkdir(parents=True, exist_ok=True)

PHI9 = [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
W9 = [81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]

SPECS = [
    (1, 79, 63, [72, 73, 9, 54]),
    (1, 71, 63, [72, 73, 9, 54]),
    (9, 71, 63, [72, 73, 1, 79]),
    (9, 79, 63, [72, 73, 1]),
    (1, 79, 73, [72, 63, 9, 54]),
    (1, 79, 72, [63, 73, 9, 54, 71, 7]),
    (9, 71, 73, [72, 63, 1, 79, 54]),
    (1, 71, 73, [72, 63, 9, 79, 54]),
    (1, 71, 72, [63, 73, 9, 54, 79, 7]),
    (9, 71, 72, [63, 73, 1, 79, 54, 7]),
    (9, 79, 73, [72, 63, 1, 54, 71]),
    (9, 79, 72, [63, 73, 1, 54, 71, 7]),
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

def coord9(x: int) -> int:
    return 2 * x - 8

def rad9(s: int) -> int:
    return coord9(s // 9) ** 2 + coord9(s % 9) ** 2

def build_pins_0(pin_dict):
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
    domL, domMs = [], []
    pin0 = {int(k) - 1: int(v) for k, v in pin_dict.items()}
    for i0 in range(81):
        ds = [pin0[i0]] if i0 in pin0 else sorted(int(s) for s in dom_dict[str(i0 + 1)])
        domL.append(ds)
        m = 0
        for s in ds:
            m |= (1 << s)
        domMs.append(m)
    return domL, domMs

def emit_s1_bands_and_menus(s1):
    band_defs, band_names, slot_lookup = [], [], {}
    for bid, b in enumerate(s1["bands"]):
        d, rate = int(b["d"]), int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(x) - 1 for x in b["free"]]
        frozen0 = [int(x) - 1 for x in b["frozen"]]
        for sl, i0 in enumerate(free0):
            slot_lookup[(bid, i0)] = sl
        ax0, ax1 = b["axes"][0], b["axes"][1]
        nm = f"b1_{bid}"
        band_names.append(nm)
        band_defs.append(
            f"def {nm} : Band1 := {{ d := {d}, rate := {fmt_int(rate)}, bX := {fmt_int(bX)}, bY := {fmt_int(bY)}, "
            f"free := {fmt_list_nat(free0)}, frozen := {fmt_list_nat(frozen0)}, "
            f"rX := {fmt_list_list_int(ax0['rows'])}, rY := {fmt_list_list_int(ax1['rows'])}, "
            f"pX := {fmt_list_list_int(ax0['pot'])}, pY := {fmt_list_list_int(ax1['pot'])}, "
            f"mX := {fmt_int(int(ax0['margin']))}, mY := {fmt_int(int(ax1['margin']))} }}"
        )
    menus = [fmt_pairs_nat([(int(bid), slot_lookup[(int(bid), i0)]) for bid in s1["menu"][i0]]) for i0 in range(81)]
    return "\n".join(band_defs), "[" + ",".join(band_names) + "]", "[" + ",".join(menus) + "]"

def emit_s2_bands_and_menus(s2, pin_dict):
    band_defs, band_names = [], []
    menus_raw = [[] for _ in range(81)]
    sc2 = int(s2["scale"])

    def add_band(b_str, free0):
        bid = len(band_names)
        nm = f"b2_{bid}"
        band_names.append(nm)
        band_defs.append(f"def {nm} : BandAny := {b_str}")
        for i0 in free0:
            menus_raw[i0].append(bid)

    pin_map = {int(k): int(v) for k, v in pin_dict.items()}
    seen_d = {int(b["d"]) for b in s2["bands1"] + s2["bands2"] + s2["bands3"]}
    for d in range(1, 41):
        if d in seen_d:
            continue
        mults = list(range(d, 82, d))
        if all(i in pin_map for i in mults):
            Z0 = sum(coord9(pin_map[i] // 9) for i in mults)
            Z1 = sum(coord9(pin_map[i] % 9) for i in mults)
            add_band(
                f"BandAny.b0 {d} {fmt_int(sc2*PHI9[d])} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_list_nat([i-1 for i in mults])}",
                [],
            )

    for b in s2["bands1"]:
        d, rate = int(b["d"]), int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(x) - 1 for x in b["free"]]
        frozen0 = [int(x) - 1 for x in b["frozen"]]
        ax0, ax1 = b["axes"][0], b["axes"][1]
        add_band(
            f"BandAny.b1 {d} {fmt_int(rate)} {fmt_int(bX)} {fmt_int(bY)} "
            f"{fmt_list_nat(free0)} {fmt_list_nat(frozen0)} "
            f"{fmt_list_list_int(ax0['rows'])} {fmt_list_list_int(ax1['rows'])} "
            f"{fmt_list_list_int(ax0['pot'])} {fmt_list_list_int(ax1['pot'])} "
            f"{fmt_int(int(ax0['margin']))} {fmt_int(int(ax1['margin']))}",
            free0,
        )

    for b in s2["bands2"]:
        d, rate = int(b["d"]), int(b["rate"])
        Z0, Z1, margin = int(b["Z"][0]), int(b["Z"][1]), int(b["margin"])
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
        d, rate = int(b["d"]), int(b["rate"])
        Z0, Z1, margin = int(b["Z"][0]), int(b["Z"][1]), int(b["margin"])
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

    return "\n".join(band_defs), "[" + ",".join(band_names) + "]", "[" + ",".join(fmt_list_nat(m) for m in menus_raw) + "]"

def emit_cert_module(name: str):
    data = json.loads((CERTS_DIR / f"{name}.json").read_text())
    mod_name = f"H4R2_{name}"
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
        f"namespace {mod_name}",
        "open DelacorteCore",
        "",
        f"abbrev pins : List (Nat × Nat) := {fmt_pairs_nat(pins0)}",
        f"def forbMs : List Nat := {fmt_list_nat(forbMs)}",
        f"def rows1 : List Int := {fmt_list_int(rows1)}",
        f"def cols1 : List Int := {fmt_list_int(cols1)}",
        b1_defs,
        f"def bands1 : List Band1 := {bands1_str}",
        f"def menus1 : List (List (Nat × Nat)) := {menus1_str}",
    ]

    if kind == "s1":
        lines += [
            f"def domMs : List Nat := {fmt_list_nat([0]*81)}",
            "",
            "set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in",
            f"theorem ok_s1 : checkS1 pins {sc1} (-1) rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl",
            "set_option maxRecDepth 200000 in",
            f"theorem ok_tot : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 < {sc1} * (4 * ({target} + 1)))) = true := by rfl",
            "",
            "theorem kill (q : Bij81) (ob : ObeysPins pins q.f)",
            "    (hforb : ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false) :",
            f"    scoreLHS q.f < 4 * ({target} + 1) :=",
            f"  kill_by_S1 ok_s1 (of_decide_eq_true ok_tot) (by decide) q ob hforb",
        ]
    else:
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
        lines += [
            f"def domMs : List Nat := {fmt_list_nat(domMs)}",
            f"def domL : List (List Nat) := [{','.join(fmt_list_nat(d) for d in domL)}]",
            f"def rows2 : List Int := {fmt_list_int(rows2)}",
            f"def cols2 : List Int := {fmt_list_int(cols2)}",
            b2_defs,
            f"def bands2 : List BandAny := {bands2_str}",
            f"def menus2 : List (List Nat) := {menus2_str}",
            "",
            "set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in",
            f"theorem ok_s1 : checkS1 pins {sc1} {gap1} rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl",
            "set_option maxRecDepth 200000 in",
            f"theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - {sc1} * (4 * ({target} + 1)) ≤ {gap1})) = true := by rfl",
            "set_option maxRecDepth 200000 in",
            "theorem ok_dm : checkDomMasks domL domMs = true := by rfl",
            "theorem ok_domL : domL.length = 81 := rfl",
            "set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in",
            f"theorem ok_s2 : checkS2 pins {sc2} rows2 cols2 domL bands2 menus2 = true := by rfl",
            "set_option maxRecDepth 200000 in",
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
    return mod_name, kind

def emit_master(manifest):
    imports = "\n".join(["import H4R1_Core"] + [f"import H4R2_{m}" for m in manifest])
    # Helper to emit obeys proof of length k
    def ob_proof(k):
        rfls = " | ".join(["rfl"] * k)
        return f"(by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with {rfls} <;> assumption)"

    def mask_expr(seats):
        return " ||| ".join(f"(1 <<< {s})" for s in sorted(seats))

    def list_expr(seats):
        return "[" + ", ".join(str(s) for s in sorted(seats)) + "]"

    def disj_expr(var, seats):
        return " ∨ ".join(f"{var} = {s}" for s in sorted(seats))

    # Build per-core elimination lemma for each of the 12 cores!
    core_lemmas = []
    for s36, s30, s40, keep48 in SPECS:
        k_sorted = sorted(keep48)
        m_expr = mask_expr(k_sorted)
        l_expr = list_expr(k_sorted)
        d_expr = disj_expr("q.f 47", k_sorted)
        nm_r = f"H4R2_r48_{s36}_{s30}_{s40}"
        lines = [
            f"private theorem core_{s36}_{s30}_{s40} (q : Bij81)",
            f"    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)",
            f"    (h35 : q.f 35 = {s36}) (h29 : q.f 29 = {s30}) (h39 : q.f 39 = {s40})",
            f"    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :",
            f"    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by",
            f"  have h47k : {d_expr} := Classical.byContradiction fun hnot => by",
            f"    have hmem : q.f 47 ∉ ({l_expr} : List Nat) := by",
            f"      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot",
            f"    have hlt := {nm_r}.kill q {ob_proof(6)}",
            f"      (single_forb 47 ({m_expr}) {nm_r}.forbMs (by decide) q",
            f"        (testBit_eq_false_of_ne _ {l_expr} (by decide) (q.flt 47 (by decide)) hmem))",
            f"    omega",
            f"  rcases h47k with " + " | ".join(f"h47_{s}" for s in k_sorted),
        ]
        for s48 in k_sorted:
            if s48 == 63:
                lines.append(f"  · exact Or.inl h47_63")
            elif s48 == 72:
                lines.append(f"  · exact Or.inr (Or.inl h47_72)")
            elif s48 == 73:
                lines.append(f"  · exact Or.inr (Or.inr h47_73)")
            elif (s36, s30, s40, s48) == (1, 79, 72, 9):
                lines.append(f"  · exfalso; exact kill_A q h59 h71 h79 h35 h29 h39 h47_9 hgt")
            elif (s36, s30, s40, s48) == (1, 71, 72, 9):
                lines.append(f"  · exfalso; exact kill_B q h59 h71 h79 h35 h29 h39 h47_9 hgt")
            else:
                nm_k = f"H4R2_k48_{s36}_{s30}_{s40}_{s48}"
                lines.append(f"  · exfalso; have := {nm_k}.kill q {ob_proof(7)} (forb_zero _ rfl q); omega")
        core_lemmas.append("\n".join(lines))

    master = f"""{imports}

/-!
# Complete Pure-Init `H4.R2` Reduction for Side-9 Delacorte Squares

Extends `H4R1_Core.H4_to_12core` to lock label 48 (0-indexed `47`) into the same 3-seat
bottom-left corner cluster `{{63, 72, 73}}` (`{{(7,0), (8,0), (8,1)}}`) as label 40 (`39`),
reducing all of `H4` (`34,234,200` placements of `(36, 30, 40, 48)`) to **24 exact 7-pin frames**:
  `q.f 35 ∈ {{1, 9}} ∧ q.f 29 ∈ {{71, 79}} ∧ q.f 39 ∈ {{63, 72, 73}} ∧ q.f 47 ∈ {{63, 72, 73}} ∧ q.f 39 ≠ q.f 47`.

Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace H4R2_Core
open DelacorteCore

private theorem empty_forb (q : Bij81) :
    ∀ i, i < 81 → (nthD (List.replicate 81 0) i 0).testBit (q.f i) = false := by
  intro i _
  have h0 : ∀ (n k : Nat), nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

private theorem forb_zero (ms : List Nat) (h : ms = List.replicate 81 0) (q : Bij81) :
    ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
  rw [h]; exact empty_forb q

private theorem single_forb (k0 : Nat) (mask : Nat) (ms : List Nat)
    (hspec : ∀ i, i < 81 → nthD ms i 0 = if i == k0 then mask else 0)
    (q : Bij81) (h : mask.testBit (q.f k0) = false) :
    ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
  intro i hi
  rw [hspec i hi]
  by_cases heq : i = k0
  · subst heq; simp [h]
  · simp [beq_false_of_ne heq]

private theorem testBit_eq_false_of_ne (m : Nat) (bs : List Nat)
    (hmask : ∀ s, s < 81 → m.testBit s = true → s ∈ bs)
    {{s : Nat}} (hs : s < 81) (hnot : s ∉ bs) : m.testBit s = false := by
  cases h : m.testBit s with
  | false => rfl
  | true => exact absurd (hmask s hs h) hnot

private theorem kill_A (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 79) (h39 : q.f 39 = 72) (h47 : q.f 47 = 9)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) : False := by
  have h23 : q.f 23 = 26 ∨ q.f 23 = 62 ∨ q.f 23 = 71 ∨ q.f 23 = 78 := Classical.byContradiction fun hnot => by
    have hmem : q.f 23 ∉ ([26, 62, 71, 78] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_A_r24.kill q {ob_proof(7)}
      (single_forb 23 ({mask_expr([26, 62, 71, 78])}) H4R2_A_r24.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [26, 62, 71, 78] (by decide) (q.flt 23 (by decide)) hmem))
    omega
  rcases h23 with h23_26 | h23_62 | h23_71 | h23_78
  · have h53 : q.f 53 = 17 ∨ q.f 53 = 63 ∨ q.f 53 = 71 ∨ q.f 53 = 73 := Classical.byContradiction fun hnot => by
      have hmem : q.f 53 ∉ ([17, 63, 71, 73] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
      have hlt := H4R2_A_26_r54.kill q {ob_proof(8)}
        (single_forb 53 ({mask_expr([17, 63, 71, 73])}) H4R2_A_26_r54.forbMs (by decide) q
          (testBit_eq_false_of_ne _ [17, 63, 71, 73] (by decide) (q.flt 53 (by decide)) hmem))
      omega
    rcases h53 with h53_17 | h53_63 | h53_71 | h53_73
    · have := H4R2_A_26_54_17.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
    · have := H4R2_A_26_54_63.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
    · have := H4R2_A_26_54_71.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
    · have := H4R2_A_26_54_73.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
  · have h19 : q.f 19 = 70 ∨ q.f 19 = 78 := Classical.byContradiction fun hnot => by
      have hmem : q.f 19 ∉ ([70, 78] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
      have hlt := H4R2_A_62_r20.kill q {ob_proof(8)}
        (single_forb 19 ({mask_expr([70, 78])}) H4R2_A_62_r20.forbMs (by decide) q
          (testBit_eq_false_of_ne _ [70, 78] (by decide) (q.flt 19 (by decide)) hmem))
      omega
    rcases h19 with h19_70 | h19_78
    · have := H4R2_A_62_20_70.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
    · have := H4R2_A_62_20_78.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
  · have := H4R2_A_24_71.kill q {ob_proof(8)} (forb_zero _ rfl q); omega
  · have := H4R2_A_24_78.kill q {ob_proof(8)} (forb_zero _ rfl q); omega

private theorem kill_B (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 71) (h39 : q.f 39 = 72) (h47 : q.f 47 = 9)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) : False := by
  have h23 : q.f 23 = 26 ∨ q.f 23 = 62 ∨ q.f 23 = 78 := Classical.byContradiction fun hnot => by
    have hmem : q.f 23 ∉ ([26, 62, 78] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_B_r24.kill q {ob_proof(7)}
      (single_forb 23 ({mask_expr([26, 62, 78])}) H4R2_B_r24.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [26, 62, 78] (by decide) (q.flt 23 (by decide)) hmem))
    omega
  rcases h23 with h23_26 | h23_62 | h23_78
  · have h53 : q.f 53 = 17 ∨ q.f 53 = 63 ∨ q.f 53 = 73 ∨ q.f 53 = 79 := Classical.byContradiction fun hnot => by
      have hmem : q.f 53 ∉ ([17, 63, 73, 79] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
      have hlt := H4R2_B_26_r54.kill q {ob_proof(8)}
        (single_forb 53 ({mask_expr([17, 63, 73, 79])}) H4R2_B_26_r54.forbMs (by decide) q
          (testBit_eq_false_of_ne _ [17, 63, 73, 79] (by decide) (q.flt 53 (by decide)) hmem))
      omega
    rcases h53 with h53_17 | h53_63 | h53_73 | h53_79
    · have := H4R2_B_26_54_17.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
    · have := H4R2_B_26_54_63.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
    · have := H4R2_B_26_54_73.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
    · have := H4R2_B_26_54_79.kill q {ob_proof(9)} (forb_zero _ rfl q); omega
  · have := H4R2_B_24_62.kill q {ob_proof(8)} (forb_zero _ rfl q); omega
  · have := H4R2_B_24_78.kill q {ob_proof(8)} (forb_zero _ rfl q); omega

{chr(10).join(core_lemmas)}

theorem H4_to_24core (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    (q.f 35 = 1 ∨ q.f 35 = 9) ∧
    (q.f 29 = 71 ∨ q.f 29 = 79) ∧
    (q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73) ∧
    (q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73) ∧
    q.f 39 ≠ q.f 47 := by
  obtain ⟨h35, h29, h39⟩ := H4R1_Core.H4_to_12core q h59 h71 h79 hgt
  have h47 : q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
    rcases h35 with h1 | h9
    · rcases h29 with h71' | h79'
      · rcases h39 with h63 | h72 | h73
        · exact core_1_71_63 q h59 h71 h79 h1 h71' h63 hgt
        · exact core_1_71_72 q h59 h71 h79 h1 h71' h72 hgt
        · exact core_1_71_73 q h59 h71 h79 h1 h71' h73 hgt
      · rcases h39 with h63 | h72 | h73
        · exact core_1_79_63 q h59 h71 h79 h1 h79' h63 hgt
        · exact core_1_79_72 q h59 h71 h79 h1 h79' h72 hgt
        · exact core_1_79_73 q h59 h71 h79 h1 h79' h73 hgt
    · rcases h29 with h71' | h79'
      · rcases h39 with h63 | h72 | h73
        · exact core_9_71_63 q h59 h71 h79 h9 h71' h63 hgt
        · exact core_9_71_72 q h59 h71 h79 h9 h71' h72 hgt
        · exact core_9_71_73 q h59 h71 h79 h9 h71' h73 hgt
      · rcases h39 with h63 | h72 | h73
        · exact core_9_79_63 q h59 h71 h79 h9 h79' h63 hgt
        · exact core_9_79_72 q h59 h71 h79 h9 h79' h72 hgt
        · exact core_9_79_73 q h59 h71 h79 h9 h79' h73 hgt
  have hne : q.f 39 ≠ q.f 47 := by
    intro heq
    have h1 := q.li 39 (by decide)
    have h2 := q.li 47 (by decide)
    rw [heq] at h1
    omega
  exact ⟨h35, h29, h39, h47, hne⟩

end H4R2_Core
"""
    (OUT_SRC / "H4R2_Core.lean").write_text(master)
    print(f"Wrote H4R2_Core.lean ({len(master)} bytes)")

    bridge = """import DelacorteBridge9
import H4R2_Core

/-!
# Exact Upstream-Signature `H4.R2` Reduction (24 7-Pin Core Frames) for Side-9 Delacorte Squares

Bridges `H4R2_Core.H4_to_24core` directly to `OMA.S_oeis_a261177.val 9`.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace DelacorteBridge9

theorem H4R2_to_24core (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0, 0)) (h71 : q 71 = (8, 8)) (h79 : q 79 = (0, 8))
    (hcore : (q 35 = (0, 1) ∨ q 35 = (1, 0)) →
             (q 29 = (7, 8) ∨ q 29 = (8, 7)) →
             (q 39 = (7, 0) ∨ q 39 = (8, 0) ∨ q 39 = (8, 1)) →
             (q 47 = (7, 0) ∨ q 47 = (8, 0) ∨ q 47 = (8, 1)) →
             q 39 ≠ q 47 →
             OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298864) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298864 := by
  by_contra hlt
  push Not at hlt
  have hscore := four_val_eq_scoreLHS q
  have hgt : 4 * (298864 + 1) ≤ DelacorteCore.scoreLHS (toBij81 q).f := by omega
  have hb59 : (toBij81 q).f 59 = 0 := by simpa [h59] using toBij81_apply q 59
  have hb71 : (toBij81 q).f 71 = 80 := by simpa [h71] using toBij81_apply q 71
  have hb79 : (toBij81 q).f 79 = 8 := by simpa [h79] using toBij81_apply q 79
  obtain ⟨h35, h29, h39, h47, hne⟩ := H4R2_Core.H4_to_24core (toBij81 q) hb59 hb71 hb79 hgt
  have decode : ∀ (i : Fin 81) (r c : Fin 9), (toBij81 q).f i.val = 9 * r.val + c.val → q i = (r, c) := by
    intro i r c heq
    have h1 := toBij81_apply q i; rw [heq] at h1
    have hlt1 := (q i).2.isLt; have hlt2 := c.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have q35 : q 35 = (0, 1) ∨ q 35 = (1, 0) :=
    h35.imp (decode 35 (0 : Fin 9) (1 : Fin 9)) (decode 35 (1 : Fin 9) (0 : Fin 9))
  have q29 : q 29 = (7, 8) ∨ q 29 = (8, 7) :=
    h29.imp (decode 29 (7 : Fin 9) (8 : Fin 9)) (decode 29 (8 : Fin 9) (7 : Fin 9))
  have q39 : q 39 = (7, 0) ∨ q 39 = (8, 0) ∨ q 39 = (8, 1) := by
    rcases h39 with h | h | h
    · exact Or.inl (decode 39 7 0 h)
    · exact Or.inr (Or.inl (decode 39 8 0 h))
    · exact Or.inr (Or.inr (decode 39 8 1 h))
  have q47 : q 47 = (7, 0) ∨ q 47 = (8, 0) ∨ q 47 = (8, 1) := by
    rcases h47 with h | h | h
    · exact Or.inl (decode 47 7 0 h)
    · exact Or.inr (Or.inl (decode 47 8 0 h))
    · exact Or.inr (Or.inr (decode 47 8 1 h))
  have qne : q 39 ≠ q 47 := fun heq => hne (by
    have h1 := toBij81_apply q 39
    have h2 := toBij81_apply q 47
    rw [heq] at h1
    exact h1.trans h2.symm)
  have hle := hcore q35 q29 q39 q47 qne
  omega

end DelacorteBridge9
"""
    (OUT_SRC / "DelacorteBridge9_R2.lean").write_text(bridge)
    print(f"Wrote DelacorteBridge9_R2.lean ({len(bridge)} bytes)")

if __name__ == "__main__":
    manifest = json.loads((CERTS_DIR / "manifest.json").read_text())
    s1_mods, s2_mods = [], []
    for name in manifest:
        mod, kind = emit_cert_module(name)
        (s1_mods if kind == "s1" else s2_mods).append(mod)
    print(f"Emitted {len(s1_mods)} S1 modules + {len(s2_mods)} S1S2 modules = {len(manifest)} total")
    (OUT_SRC / "s1_mods.txt").write_text("\n".join(s1_mods) + "\n")
    (OUT_SRC / "s2_mods.txt").write_text("\n".join(s2_mods) + "\n")
    emit_master(manifest)
