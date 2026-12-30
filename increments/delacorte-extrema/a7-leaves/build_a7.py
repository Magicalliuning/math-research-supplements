#!/usr/bin/env python3
"""Generate Delacorte7 (n=7 pure-list S1+S2 checker) from verified DelacorteCore + DelacorteCoreCheck,
plus complete standalone single-file Lean 4.33.1 proofs for BOTH final open a(7) leaves on main:
  - Leaf 1: oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
  - Leaf 2: oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1
"""
import json, re
from pathlib import Path

CORE_DIR = Path("/home/jizuo/agy-topic08/h4r1/src")
CERTS_DIR = Path("/home/jizuo/agy-topic08/a7_certs")
OUT_DIR = Path("/home/jizuo/agy-topic08/a7_lean")
OUT_DIR.mkdir(parents=True, exist_ok=True)

PHI7 = [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8]
W7 = [49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91]

def coord7(x: int) -> int:
    return 2 * x - 6

def rad7(s: int) -> int:
    return coord7(s // 7) ** 2 + coord7(s % 7) ** 2

def transform_core_to_7() -> str:
    c1 = (CORE_DIR / "DelacorteCore.lean").read_text()
    c2 = (CORE_DIR / "DelacorteCoreCheck.lean").read_text()
    # Strip module import and namespace open/close between files
    c1 = c1.replace("namespace DelacorteCore", "namespace Delacorte7")
    c1 = c1.replace("end DelacorteCore", "")
    c2 = c2.replace("import DelacorteCore", "")
    c2 = c2.replace("namespace DelacorteCore", "")
    c2 = c2.replace("end DelacorteCore", "end Delacorte7")
    src = c1 + "\n" + c2

    # Replace specific non-numeric / structural definitions BEFORE numeric substitutions
    src = src.replace(
        "| [_,_,_,_,_,_,_,_,_], [_,_,_,_,_,_,_,_,_], rfl, rfl => rfl",
        "| [_,_,_,_,_,_,_], [_,_,_,_,_,_,_], rfl, rfl => rfl",
    )
    src = src.replace(
        "def zeroList9 : List Int := [0,0,0,0,0,0,0,0,0]",
        "def zeroList7 : List Int := [0,0,0,0,0,0,0]",
    )
    src = src.replace(
        "| 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl\n  | _ + 9 => rfl",
        "| 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl\n  | _ + 7 => rfl",
    )
    src = src.replace(
        "def cy2List : List Int := [64, 36, 16, 4, 0, 4, 16, 36, 64]",
        "def cy2List : List Int := [36, 16, 4, 0, 4, 16, 36]",
    )
    src = src.replace(
        "| 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl",
        "| 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl",
    )
    src = src.replace(
        "  | a0::a1::a2::a3::a4::a5::a6::a7::a8::rest => ([a0,a1,a2,a3,a4,a5,a6,a7,a8], rest)",
        "  | a0::a1::a2::a3::a4::a5::a6::rest => ([a0,a1,a2,a3,a4,a5,a6], rest)",
    )
    src = src.replace(
        "  | a0::a1::a2::a3::a4::a5::a6::a7::a8::rest =>",
        "  | a0::a1::a2::a3::a4::a5::a6::rest =>",
    )
    src = src.replace(
        "  | [a0,a1,a2,a3,a4,a5,a6] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega\n                                                      rw [h]; rfl⟩\n"
        "  | [a0,a1,a2,a3,a4,a5,a6,a7] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega\n                                                         rw [h]; rfl⟩\n",
        "",
    )
    src = src.replace(
        "cases i with | zero => simp at hi | succ m => exact ih m (by simp at hi; omega)\n        rw [this phi9 d (by omega)]; exact Int.le_refl 0",
        "cases i with | zero => simp only [List.length_cons] at hi; omega | succ m => exact ih m (by simp at hi; omega)\n        simp only [this phi9 d (by omega), Int.le_refl]",
    )
    src = src.replace(
        "    rw [heq_ite, sumFN_ite_eq (nthD b.free j 0) hk_lt]\n    exact Int.le_refl _",
        "    rw [heq_ite, sumFN_ite_eq (nthD b.free j 0) hk_lt]",
    )
    # Also fix any remaining 9-element list pattern in menuFeeXY_len
    src = src.replace(
        "zeroList9", "zeroList7"
    ).replace("addList9", "addList7").replace("take9", "take7").replace(
        "check9ColsR", "check7ColsR"
    ).replace("check9RowsR", "check7RowsR").replace(
        "phi9", "phi7"
    ).replace("W9", "W7").replace("penalty9", "penalty7").replace("Bij81", "Bij49")

    # Careful numeric substitutions (order matters! 24 -> 18 BEFORE 40 -> 24!)
    src = src.replace("- 24 + Z0", "- __B3_SHIFT__ + Z0")
    src = src.replace("- 24 + Z1", "- __B3_SHIFT__ + Z1")
    src = src.replace("- 16 + Z0", "- __B2_SHIFT__ + Z0")
    src = src.replace("- 16 + Z1", "- __B2_SHIFT__ + Z1")
    src = src.replace("81", "49")
    src = src.replace("41", "25")
    src = src.replace("40", "24")
    src = src.replace("17", "13")
    src = src.replace("__B3_SHIFT__", "18")
    src = src.replace("__B2_SHIFT__", "12")
    src = src.replace("curLen + 8", "curLen + 6")
    src = src.replace("cl + 8", "cl + 6")
    src = src.replace("2 * (x : Int) - 8", "2 * (x : Int) - 6")
    src = src.replace("2 * (getC i : Int) - 8", "2 * (getC i : Int) - 6")
    src = src.replace("* 8", "* 6")
    src = src.replace("9 + k = k + 9", "7 + k = k + 7")
    src = src.replace("9 + k", "7 + k")
    src = src.replace("k + 9", "k + 7")
    src = src.replace("9 + (", "7 + (")
    src = src.replace("/ 9", "/ 7")
    src = src.replace("% 9", "% 7")
    src = src.replace("9 *", "7 *")
    src = src.replace("== 9", "== 7")
    src = src.replace("= 9", "= 7")
    src = src.replace("< 9", "< 7")
    src = src.replace("c9", "c7")
    src = src.replace("f9", "f7")
    src = src.replace("y ≤ 8", "y ≤ 6")
    src = src.replace("≤ 8", "≤ 6")
    # NOW substitute exact phi7 and W7 tables AFTER numeric replacements!
    src = re.sub(
        r"def phi7 : List Int :=\n  \[[^\]]+\]",
        "def phi7 : List Int :=\n  " + str(PHI7).replace(" ", ""),
        src,
    )
    src = re.sub(
        r"def W7 : List Int :=\n  \[[^\]]+\]",
        "def W7 : List Int :=\n  " + str(W7).replace(" ", ""),
        src,
    )
    # Also fix any 9-element list constructor in menuFeeXY_len (`[u0,u1,...,u8]`) if present
    return src


BRIDGE_7 = r"""
namespace Delacorte7Bridge
open scoped BigOperators
open Finset Delacorte7

private lemma W7_eq (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) =
    nthD W7 i.val 0 := by
  revert i; decide +kernel

private lemma phi7_eq (d : ℕ) (hd : d ∈ Icc 1 24) :
    nthD phi7 d 0 = (d.totient : ℤ) := by
  revert d hd; decide +kernel

private lemma sumFN_range_eq_fin {n : ℕ} (f : ℕ → ℤ) :
    sumFN f (List.range n) = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumFN]
  | succ k ih =>
    rw [List.range_succ, sumFN_append, sumFN, sumFN, Int.add_zero, ih, Fin.sum_univ_castSucc]
    rfl

private lemma sumFN_groupList_eq (d : ℕ) (f : ℕ → ℤ) :
    sumFN f (groupList d) =
    ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), f i.val := by
  have hsub : ∀ (m : ℕ),
      sumFN f ((List.range m).filter (fun i => (i + 1) % d == 0)) =
      sumFN (fun i => if d ∣ i + 1 then f i else 0) (List.range m) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      rw [sumFN_append, sumFN_append, ih]
      by_cases hd : d ∣ k + 1
      · have hmod : ((k + 1) % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        simp [hmod, hd, sumFN]
      · have hmod : ((k + 1) % d == 0) = false := by
          cases hm : ((k + 1) % d == 0)
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)) hd
        simp [hmod, hd, sumFN]
  rw [groupList, hsub 49, sumFN_range_eq_fin, Finset.sum_filter]

private lemma sumFN_penalty7_eq (q : ℕ → ℕ) :
    sumFN (penalty7 q) (List.range 25) =
    ∑ d ∈ Icc 1 24,
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((∑ i ∈ s, coord (q i.val / 7)) ^ 2 + (∑ i ∈ s, coord (q i.val % 7)) ^ 2) := by
  have h0 : List.range 25 = 0 :: (List.range 24).map (· + 1) := by
    rw [List.range_succ_eq_map]
  rw [h0, sumFN_cons]
  have hp0 : penalty7 q 0 = 0 := by simp [penalty7]
  rw [hp0, Int.zero_add]
  have hmap : ∀ (m : ℕ) (h : ℕ → ℤ),
      sumFN h ((List.range m).map (· + 1)) = ∑ d ∈ Icc 1 m, h d := by
    intro m h; induction m with
    | zero => simp [sumFN]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sumFN_append, sumFN, sumFN,
        Int.add_zero, ih]
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
  rw [hmap 24 (penalty7 q)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d ∧ d ≤ 24 := Finset.mem_Icc.mp hd
  have hmany : 1 < 49 / d := by
    have h2 : 2 ≤ 49 / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  simp only [penalty7, if_pos hmany, phi7_eq d hd, sumFN_groupList_eq]
  ring

theorem of_injective_bound (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g)
    (hkill : ∀ q : Bij49, (∀ i : Fin 49, q.f i.val = 7 * (g i).1.val + (g i).2.val) →
      scoreLHS q.f < 4 * (57192 + 1)) :
    let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
    let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
         (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ) := by
  let enc : Fin 49 → Fin 49 := fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩
  have henc_inj : Function.Injective enc := by
    intro a b hab
    have hv : 7 * (g a).1.val + (g a).2.val = 7 * (g b).1.val + (g b).2.val := congrArg Fin.val hab
    have ha2 := (g a).2.isLt; have hb2 := (g b).2.isLt
    exact hinj (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  let qE : Equiv.Perm (Fin 49) := Equiv.ofBijective enc ((Finite.injective_iff_bijective).mp henc_inj)
  let q : Bij49 := {
    f := fun i => if h : i < 49 then (qE ⟨i, h⟩).val else 0
    inv := fun s => if h : s < 49 then (qE.symm ⟨s, h⟩).val else 0
    flt := fun i hi => by simp only [dif_pos hi]; exact (qE ⟨i, hi⟩).isLt
    invlt := fun s hs => by simp only [dif_pos hs]; exact (qE.symm ⟨s, hs⟩).isLt
    li := fun i hi => by
      simp only [dif_pos hi, dif_pos (qE ⟨i, hi⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    ri := fun s hs => by
      simp only [dif_pos hs, dif_pos (qE.symm ⟨s, hs⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
  }
  have hq : ∀ i : Fin 49, q.f i.val = 7 * (g i).1.val + (g i).2.val := by
    intro i; simp only [q, dif_pos i.isLt, Fin.eta]; rfl
  have hlt := hkill q hq
  have hx : ∀ i : Fin 49, 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1) = coord (q.f i.val / 7) := by
    intro i; unfold coord; have h1 := hq i; have h2 := (g i).2.isLt
    have hdiv : q.f i.val / 7 = (g i).1.val := by omega
    rw [hdiv]; ring
  have hy : ∀ i : Fin 49, 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1) = coord (q.f i.val % 7) := by
    intro i; unfold coord; have h1 := hq i; have h2 := (g i).2.isLt
    have hmod : q.f i.val % 7 = (g i).2.val := by omega
    rw [hmod]; ring
  have hrad : ∀ i : Fin 49, coord (q.f i.val / 7) ^ 2 + coord (q.f i.val % 7) ^ 2 = radCell (q.f i.val) := by
    intro i; unfold radCell; ring
  have heq :
      (∑ d ∈ Icc 1 (49 / 2),
        let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
          (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
          (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
          (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) = scoreLHS q.f := by
    change (∑ d ∈ Icc 1 24, _) = scoreLHS q.f
    have hstep : ∀ d ∈ Icc 1 24,
        (d.totient : ℤ) * (((univ.filter (fun i : Fin 49 => d ∣ i.val + 1)).card : ℤ) *
          (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1),
            ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
          (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
          (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2) =
        (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (q.f i.val)) -
        (d.totient : ℤ) * ((∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), coord (q.f i.val / 7)) ^ 2 +
          (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), coord (q.f i.val % 7)) ^ 2) := by
      intro d _
      simp only [hx, hy, hrad]
      have hsum : (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (q.f i.val)) =
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) *
          (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), radCell (q.f i.val)) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      rw [hsum]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← sumFN_penalty7_eq q.f]
    unfold scoreLHS
    rw [sumFN_range_eq_fin]
    congr 1
    calc
      (∑ d ∈ Icc 1 24, ∑ i : Fin 49,
          (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
            (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
            radCell (q.f i.val))
          = ∑ i : Fin 49, ∑ d ∈ Icc 1 24,
              (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
                (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
                radCell (q.f i.val) := Finset.sum_comm
      _ = ∑ i : Fin 49, nthD W7 i.val 0 * radCell (q.f i.val) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, W7_eq i]
  -- Divisibility by 4: every coord is even, so scoreLHS q.f is a multiple of 4
  have h4 : 4 ∣ scoreLHS q.f := by
    rw [← heq]
    refine Finset.dvd_sum fun d _ => dvd_mul_of_dvd_right ?_ _
    have hdiv_sq : ∀ (f : Fin 49 → ℤ), (∀ i, 2 ∣ f i) → ∀ s : Finset (Fin 49), 4 ∣ (∑ i ∈ s, f i) ^ 2 := by
      intro f hf s
      obtain ⟨k, hk⟩ : 2 ∣ ∑ i ∈ s, f i := Finset.dvd_sum fun i _ => hf i
      rw [hk]; exact ⟨k * k, by ring⟩
    have hxe : ∀ i : Fin 49, 2 ∣ (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) := fun i => ⟨(g i).1.val - 3, by ring⟩
    have hye : ∀ i : Fin 49, 2 ∣ (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) := fun i => ⟨(g i).2.val - 3, by ring⟩
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right ?_ _) (hdiv_sq _ hxe _)) (hdiv_sq _ hye _)
    refine Finset.dvd_sum fun i _ => dvd_add ?_ ?_
    · obtain ⟨k, hk⟩ := hxe i; rw [hk]; exact ⟨k * k, by ring⟩
    · obtain ⟨k, hk⟩ := hye i; rw [hk]; exact ⟨k * k, by ring⟩
  dsimp only
  rw [heq]
  obtain ⟨m, hm⟩ := h4
  omega

end Delacorte7Bridge
"""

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

def emit_cert_ns(name: str, data: dict) -> str:
    kind = data["kind"]
    target = int(data["target"])
    pins0 = sorted((int(k) - 1, int(v)) for k, v in data["pin"].items())
    forbMs = [0] * 49
    for k, seats in (data.get("forbid") or {}).items():
        m = 0
        for s in seats:
            m |= (1 << int(s))
        forbMs[int(k) - 1] = m
    s1 = data["s1"]
    sc1 = int(s1["scale"])
    rows1 = [int(x) for x in s1["rows"]]
    cols1 = [int(x) for x in s1["cols"]]

    b1_defs, b1_names, slot_lookup = [], [], {}
    for bid, b in enumerate(s1["bands"]):
        d, rate = int(b["d"]), int(b["rate"])
        bX, bY = int(b["bias"][0]), int(b["bias"][1])
        free0 = [int(x) - 1 for x in b["free"]]
        frozen0 = [int(x) - 1 for x in b["frozen"]]
        for sl, i0 in enumerate(free0):
            slot_lookup[(bid, i0)] = sl
        ax0, ax1 = b["axes"][0], b["axes"][1]
        nm = f"b1_{bid}"
        b1_names.append(nm)
        b1_defs.append(
            f"private def {nm} : Band1 := {{ d := {d}, rate := {fmt_int(rate)}, bX := {fmt_int(bX)}, bY := {fmt_int(bY)}, "
            f"free := {fmt_list_nat(free0)}, frozen := {fmt_list_nat(frozen0)}, "
            f"rX := {fmt_list_list_int(ax0['rows'])}, rY := {fmt_list_list_int(ax1['rows'])}, "
            f"pX := {fmt_list_list_int(ax0['pot'])}, pY := {fmt_list_list_int(ax1['pot'])}, "
            f"mX := {fmt_int(int(ax0['margin']))}, mY := {fmt_int(int(ax1['margin']))} }}"
        )
    menus1 = ["[" + ",".join(f"({int(bid)},{slot_lookup[(int(bid), i0)]})" for bid in s1["menu"][i0]) + "]" for i0 in range(49)]

    lines = [
        f"namespace {name}",
        "open Delacorte7",
        f"private abbrev pins : List (Nat × Nat) := {fmt_pairs_nat(pins0)}",
        f"private def forbMs : List Nat := {fmt_list_nat(forbMs)}",
        f"private def rows1 : List Int := {fmt_list_int(rows1)}",
        f"private def cols1 : List Int := {fmt_list_int(cols1)}",
        "\n".join(b1_defs),
        f"private def bands1 : List Band1 := [{','.join(b1_names)}]",
        f"private def menus1 : List (List (Nat × Nat)) := [{','.join(menus1)}]",
    ]
    if kind == "s1":
        lines += [
            f"private def domMs : List Nat := {fmt_list_nat([0]*49)}",
            f"set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in",
            f"private theorem ok_s1 : checkS1 pins {sc1} (-1) rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl",
            f"private theorem ok_tot : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 < {sc1} * (4 * ({target} + 1)))) = true := by rfl",
            "theorem kill (q : Bij49) (ob : ObeysPins pins q.f)",
            "    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :",
            f"    scoreLHS q.f < 4 * ({target} + 1) :=",
            "  kill_by_S1 ok_s1 (of_decide_eq_true ok_tot) (by decide) q ob hforb",
        ]
    else:
        pin0 = {int(k) - 1: int(v) for k, v in data["pin"].items()}
        domL, domMs = [], []
        for i0 in range(49):
            ds = [pin0[i0]] if i0 in pin0 else sorted(int(s) for s in data["dom"][str(i0 + 1)])
            domL.append(ds)
            m = 0
            for s in ds: m |= (1 << s)
            domMs.append(m)
        s2 = data["s2"]
        sc2 = int(s2["scale"])
        gap1 = int(s1["total"]) - 4 * sc1 * (target + 1)
        rows2 = [sc2 * W7[i0] * rad7(pin0[i0]) if i0 in pin0 else int(s2["U"][str(i0 + 1)]) for i0 in range(49)]
        cols2 = [0 if s in pin0.values() else int(s2["V"][str(s)]) for s in range(49)]

        b2_defs, b2_names = [], []
        menus2_raw = [[] for _ in range(49)]
        def add_b2(b_str, free0):
            bid = len(b2_names)
            nm = f"b2_{bid}"
            b2_names.append(nm)
            b2_defs.append(f"private def {nm} : BandAny := {b_str}")
            for i0 in free0: menus2_raw[i0].append(bid)

        pin_map = {int(k): int(v) for k, v in data["pin"].items()}
        seen_d = {int(b["d"]) for b in s2["bands1"] + s2["bands2"] + s2["bands3"]}
        for d in range(1, 25):
            if d in seen_d: continue
            mults = list(range(d, 50, d))
            if all(i in pin_map for i in mults):
                Z0 = sum(coord7(pin_map[i] // 7) for i in mults)
                Z1 = sum(coord7(pin_map[i] % 7) for i in mults)
                add_b2(f"BandAny.b0 {d} {fmt_int(sc2*PHI7[d])} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_list_nat([i-1 for i in mults])}", [])
        for b in s2["bands1"]:
            d, rate = int(b["d"]), int(b["rate"])
            bX, bY = int(b["bias"][0]), int(b["bias"][1])
            free0 = [int(x) - 1 for x in b["free"]]
            frozen0 = [int(x) - 1 for x in b["frozen"]]
            ax0, ax1 = b["axes"][0], b["axes"][1]
            add_b2(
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
            add_b2(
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
            grid = [[-1] * 13 for _ in range(13)]
            for px_c, py_c, pv in b["pot_ab"]:
                px_i = (int(px_c) + 12) // 2
                py_i = (int(py_c) + 12) // 2
                assert 2 * px_i - 12 == int(px_c) and 2 * py_i - 12 == int(py_c)
                grid[px_i][py_i] = int(pv)
            add_b2(
                f"BandAny.b3 {d} {fmt_int(rate)} {fmt_int(Z0)} {fmt_int(Z1)} {fmt_int(margin)} "
                f"{a0} {b0} {c0} {fmt_list_nat(frozen0)} {fmt_pairs_nat_int(rA)} {fmt_pairs_nat_int(rB)} "
                f"{fmt_pairs_nat_int(rC)} {fmt_list_list_int(grid)}",
                [a0, b0, c0],
            )
        lines += [
            f"private def domMs : List Nat := {fmt_list_nat(domMs)}",
            f"private def domL : List (List Nat) := [{','.join(fmt_list_nat(d) for d in domL)}]",
            f"private def rows2 : List Int := {fmt_list_int(rows2)}",
            f"private def cols2 : List Int := {fmt_list_int(cols2)}",
            "\n".join(b2_defs),
            f"private def bands2 : List BandAny := [{','.join(b2_names)}]",
            f"private def menus2 : List (List Nat) := [{','.join(fmt_list_nat(m) for m in menus2_raw)}]",
            f"set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in",
            f"private theorem ok_s1 : checkS1 pins {sc1} {gap1} rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl",
            f"private theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - {sc1} * (4 * ({target} + 1)) ≤ {gap1})) = true := by rfl",
            "private theorem ok_dm : checkDomMasks domL domMs = true := by rfl",
            "private theorem ok_domL : domL.length = 49 := rfl",
            f"set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in",
            f"private theorem ok_s2 : checkS2 pins {sc2} rows2 cols2 domL bands2 menus2 = true := by rfl",
            f"private theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < {sc2} * (4 * ({target} + 1)))) = true := by rfl",
            "theorem kill (q : Bij49) (ob : ObeysPins pins q.f)",
            "    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :",
            f"    scoreLHS q.f < 4 * ({target} + 1) :=",
            "  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2",
            "    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb",
        ]
    lines += [f"end {name}", ""]
    return "\n".join(lines)


def main():
    core7 = transform_core_to_7()
    (OUT_DIR / "Delacorte7Test.lean").write_text("import Mathlib\n\n" + core7 + "\n" + BRIDGE_7)
    print("Wrote Delacorte7Test.lean")

    # Emit standalone Leaf 1
    p1_mod = "OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1"
    c_l1 = json.loads((CERTS_DIR / "leaf1_c0.json").read_text())
    leaf1_body = f"""import {p1_mod}

/-! Exact single-certificate Stage-1 + Stage-2 Delacorte bound for n = 7 leaf
`oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`.
Credit @Magicalliuning, AI-assisted. Zero `sorry`, zero `native_decide`, standard axioms only. -/

{core7}
{BRIDGE_7}
{emit_cert_ns("CertL1", c_l1)}

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h13 hne32 _hne13
  apply Delacorte7Bridge.of_injective_bound g hinj
  intro q hq
  have hne : q.f 32 ≠ 3 := by
    intro heq
    have h1 : q.f 32 = 7 * (g 32).1.val + (g 32).2.val := hq 32
    rw [heq] at h1
    have hlt := (g 32).2.isLt
    exact hne32 (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have ob : Delacorte7.ObeysPins
      [(11,35),(13,27),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)] q.f := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [h11] using hq 11
    · simpa [h13] using hq 13
    · simpa [h17] using hq 17
    · simpa [h19] using hq 19
    · simpa [h20] using hq 20
    · simpa [h21] using hq 21
    · simpa [h23] using hq 23
    · simpa [h27] using hq 27
    · simpa [h29] using hq 29
    · simpa [h35] using hq 35
    · simpa [h39] using hq 39
    · simpa [h41] using hq 41
    · simpa [h43] using hq 43
    · simpa [h44] using hq 44
    · simpa [h47] using hq 47
  have hforb : ∀ i, i < 49 → (Delacorte7.nthD CertL1.forbMs i 0).testBit (q.f i) = false := by
    have hsp : ∀ i, i < 49 → Delacorte7.nthD CertL1.forbMs i 0 = if i == 32 then 8 else 0 := by decide
    have h8 : ∀ s, s < 49 → s ≠ 3 → (8 : Nat).testBit s = false := by decide
    intro i hi
    rw [hsp i hi]
    by_cases h : i = 32
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact h8 (q.f 32) (q.flt 32 (by decide)) hne
    · simp [beq_false_of_ne h]
  exact CertL1.kill q ob hforb
"""
    (OUT_DIR / "Leaf1.lean").write_text(leaf1_body)
    print(f"Wrote Leaf1.lean ({len(leaf1_body)} bytes)")

    # Emit standalone Leaf 2 (7 certs!)
    p2_mod = "OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1"
    certs_l2 = [
        ("C_rest15", "leaf2_rest15"),
        ("C_45_ne11", "leaf2_15_45_ne11"),
        ("C_45_38_ne46", "leaf2_15_45_11_38_ne46"),
        ("C_45_38_eq46", "leaf2_15_45_11_38_eq46"),
        ("C_46_ne11", "leaf2_15_46_ne11"),
        ("C_46_38_eq10", "leaf2_15_46_11_38_eq10"),
        ("C_46_38_ne10", "leaf2_15_46_11_38_ne10"),
    ]
    certs_l2_code = "\n".join(
        emit_cert_ns(ns, json.loads((CERTS_DIR / f"{fn}.json").read_text()))
        for ns, fn in certs_l2
    )
    leaf2_body = f"""import {p2_mod}

/-! Exact 7-certificate Stage-1 + Stage-2 Delacorte bound for n = 7 leaf
`oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1`.
Credit @Magicalliuning, AI-assisted. Zero `sorry`, zero `native_decide`, standard axioms only. -/

{core7}
{BRIDGE_7}
{certs_l2_code}

private theorem forb_zero (ms : List Nat) (h : ms = List.replicate 49 0) (q : Delacorte7.Bij49) :
    ∀ i, i < 49 → (Delacorte7.nthD ms i 0).testBit (q.f i) = false := by
  rw [h]; intro i _
  have h0 : ∀ (n k : Nat), Delacorte7.nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

private theorem forb_single (ms : List Nat) (k0 mask : Nat)
    (hsp : ∀ i, i < 49 → Delacorte7.nthD ms i 0 = if i == k0 then mask else 0)
    (q : Delacorte7.Bij49) (hm : mask.testBit (q.f k0) = false) :
    ∀ i, i < 49 → (Delacorte7.nthD ms i 0).testBit (q.f i) = false := by
  intro i hi
  rw [hsp i hi]
  by_cases h : i = k0
  · subst h; simp [hm]
  · simp [beq_false_of_ne h]

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32 h5 hne14
  apply Delacorte7Bridge.of_injective_bound g hinj
  intro q hq
  have q5  : q.f 5 = 4   := by simpa [h5] using hq 5
  have q11 : q.f 11 = 35 := by simpa [h11] using hq 11
  have q17 : q.f 17 = 43 := by simpa [h17] using hq 17
  have q19 : q.f 19 = 47 := by simpa [h19] using hq 19
  have q20 : q.f 20 = 5  := by simpa [h20] using hq 20
  have q21 : q.f 21 = 14 := by simpa [h21] using hq 21
  have q23 : q.f 23 = 48 := by simpa [h23] using hq 23
  have q27 : q.f 27 = 2  := by simpa [h27] using hq 27
  have q29 : q.f 29 = 13 := by simpa [h29] using hq 29
  have q32 : q.f 32 = 3  := by simpa [h32] using hq 32
  have q35 : q.f 35 = 6  := by simpa [h35] using hq 35
  have q39 : q.f 39 = 1  := by simpa [h39] using hq 39
  have q41 : q.f 41 = 42 := by simpa [h41] using hq 41
  have q43 : q.f 43 = 41 := by simpa [h43] using hq 43
  have q44 : q.f 44 = 7  := by simpa [h44] using hq 44
  have q47 : q.f 47 = 0  := by simpa [h47] using hq 47
  have hne14' : q.f 14 ≠ 44 := by
    intro heq
    have h1 : q.f 14 = 7 * (g 14).1.val + (g 14).2.val := hq 14
    rw [heq] at h1
    have hlt := (g 14).2.isLt
    exact hne14 (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  by_cases h14_45 : q.f 14 = 45
  · by_cases h10_38 : q.f 10 = 38
    · by_cases h45_12 : q.f 45 = 12
      · apply C_45_38_eq46.kill q _ (forb_zero _ rfl q)
        intro p hp; simp only [C_45_38_eq46.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · apply C_45_38_ne46.kill q _ (forb_single _ 45 (1 <<< 12) (by decide) q
          ((by decide : ∀ s, s < 49 → s ≠ 12 → ((1 <<< 12 : Nat)).testBit s = false) _ (q.flt 45 (by decide)) h45_12))
        intro p hp; simp only [C_45_38_ne46.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · apply C_45_ne11.kill q _ (forb_single _ 10 (1 <<< 38) (by decide) q
        ((by decide : ∀ s, s < 49 → s ≠ 38 → ((1 <<< 38 : Nat)).testBit s = false) _ (q.flt 10 (by decide)) h10_38))
      intro p hp; simp only [C_45_ne11.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · by_cases h14_46 : q.f 14 = 46
    · by_cases h10_38 : q.f 10 = 38
      · by_cases h9_28 : q.f 9 = 28
        · apply C_46_38_eq10.kill q _ (forb_zero _ rfl q)
          intro p hp; simp only [C_46_38_eq10.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · apply C_46_38_ne10.kill q _ (forb_single _ 9 (1 <<< 28) (by decide) q
            ((by decide : ∀ s, s < 49 → s ≠ 28 → ((1 <<< 28 : Nat)).testBit s = false) _ (q.flt 9 (by decide)) h9_28))
          intro p hp; simp only [C_46_38_ne10.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · apply C_46_ne11.kill q _ (forb_single _ 10 (1 <<< 38) (by decide) q
          ((by decide : ∀ s, s < 49 → s ≠ 38 → ((1 <<< 38 : Nat)).testBit s = false) _ (q.flt 10 (by decide)) h10_38))
        intro p hp; simp only [C_46_ne11.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · apply C_rest15.kill q _ (forb_single _ 14 ((1 <<< 44) ||| (1 <<< 45) ||| (1 <<< 46)) (by decide) q
        ((by decide : ∀ s, s < 49 → s ≠ 44 → s ≠ 45 → s ≠ 46 →
          (((1 <<< 44) ||| (1 <<< 45) ||| (1 <<< 46) : Nat)).testBit s = false) _ (q.flt 14 (by decide)) hne14' h14_45 h14_46))
      intro p hp; simp only [C_rest15.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
"""
    (OUT_DIR / "Leaf2.lean").write_text(leaf2_body)
    print(f"Wrote Leaf2.lean ({len(leaf2_body)} bytes)")

if __name__ == "__main__":
    main()
