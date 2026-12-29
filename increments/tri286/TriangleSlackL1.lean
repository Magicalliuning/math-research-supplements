import TriangleSlack

/-!
# Unconditional `L¹ √(log T)` secant lower bound under two omitted columns

Uses the triangle-slack master approximation from `TriangleSlack.lean`,
dyadic secant comparison against right-slopes in `ℤ[√2]`, `norm_sqrt2_half_int`,
and discrete Cauchy-Schwarz on a fine grid (zero measure theory, zero finite search).
-/

namespace OMA.TriangleSlack
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open scoped Classical

section Sec_L1Helpers

/-- Grid-point count inside a half-open interval `[L, R)`. -/
lemma grid_card_Ico_le (t0 δ L R : ℝ) (hδ : 0 < δ) (hLR : L ≤ R) (M : ℕ) :
    δ * (((range M).filter (fun m : ℕ => L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R)).card : ℝ) ≤
      (R - L) + δ := by
  let P (m : ℕ) : Prop := L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R
  let S := (range M).filter P
  change δ * (S.card : ℝ) ≤ (R - L) + δ
  by_cases hne : S.Nonempty
  · let mmin := S.min' hne
    let mmax := S.max' hne
    have hmin_mem : mmin ∈ S := min'_mem S hne
    have hmax_mem : mmax ∈ S := max'_mem S hne
    have hle_mm : mmin ≤ mmax := min'_le S mmax hmax_mem
    have hsub : S ⊆ Icc mmin mmax := fun m hm =>
      mem_Icc.mpr ⟨min'_le S m hm, le_max' S m hm⟩
    have hcle : S.card ≤ mmax - mmin + 1 := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    have hmin_p := (mem_filter.mp hmin_mem).2
    have hmax_p := (mem_filter.mp hmax_mem).2
    have hdiff : ((mmax - mmin : ℕ) : ℝ) * δ < R - L := by
      rw [Nat.cast_sub hle_mm]
      linarith [hmin_p.1, hmax_p.2]
    have hcR : (S.card : ℝ) ≤ ((mmax - mmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
    have hmul : δ * (S.card : ℝ) ≤ δ * (((mmax - mmin : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hcR hδ.le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, mul_zero]
    linarith

/-- Grid-averaged secant error of a single hinge `max 0 (α * t - z)` against its right-slope. -/
lemma hinge_secant_grid_le (α z t0 h δ : ℝ) (hα : 0 < α) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(max 0 (α * (t0 + (m : ℝ) * δ + h) - z) - max 0 (α * (t0 + (m : ℝ) * δ) - z)) / h -
        (if z ≤ α * (t0 + (m : ℝ) * δ) then α else 0)| ≤
      α * (h + δ) := by
  let P (m : ℕ) : Prop := z / α - h ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < z / α
  let S := (range M).filter P
  let term (m : ℕ) : ℝ :=
    |(max 0 (α * (t0 + (m : ℝ) * δ + h) - z) - max 0 (α * (t0 + (m : ℝ) * δ) - z)) / h -
      (if z ≤ α * (t0 + (m : ℝ) * δ) then α else 0)|
  have hzero : ∀ m ∈ range M, m ∉ S → term m = 0 := by
    intro m hm hnot
    have hnp : ¬ P m := fun hp => hnot (mem_filter.mpr ⟨hm, hp⟩)
    dsimp [P] at hnp
    set t := t0 + (m : ℝ) * δ
    dsimp [term]
    by_cases hle : z / α ≤ t
    · have h1 : z ≤ α * t := by linarith [(div_le_iff₀ hα).mp hle]
      have h2 : z ≤ α * (t + h) := by nlinarith [hα, hh]
      rw [max_eq_right (sub_nonneg.mpr h2), max_eq_right (sub_nonneg.mpr h1), if_pos h1]
      have hq : (α * (t + h) - z - (α * t - z)) / h = α := by field_simp [hh.ne']; ring
      rw [hq, sub_self, abs_zero]
    · push Not at hle
      have hlo : t < z / α - h := by
        by_contra! hge
        exact hnp ⟨hge, hle⟩
      have h1 : α * t < z := by linarith [(lt_div_iff₀ hα).mp hle]
      have h2 : α * (t + h) < z := by
        have : t + h < z / α := by linarith
        linarith [(lt_div_iff₀ hα).mp this]
      rw [max_eq_left (sub_nonpos.mpr h2.le), max_eq_left (sub_nonpos.mpr h1.le), if_neg (not_le.mpr h1)]
      simp
  have hle_α : ∀ m ∈ S, term m ≤ α := by
    intro m hm
    have hp := (mem_filter.mp hm).2
    set t := t0 + (m : ℝ) * δ
    have h1 : α * t < z := by linarith [(lt_div_iff₀ hα).mp hp.2]
    have h2 : α * (t + h) - z ≤ α * h := by linarith
    dsimp [term]
    rw [max_eq_left (sub_nonpos.mpr h1.le), if_neg (not_le.mpr h1), sub_zero, sub_zero]
    have hnn : 0 ≤ max 0 (α * (t + h) - z) / h := div_nonneg (le_max_left _ _) hh.le
    rw [abs_of_nonneg hnn, div_le_iff₀ hh]
    exact max_le (by positivity) h2
  have hsum_eq : ∑ m ∈ range M, term m = ∑ m ∈ S, term m :=
    (sum_subset (filter_subset P (range M)) hzero).symm
  have hsum_le : ∑ m ∈ S, term m ≤ (S.card : ℝ) * α := by
    calc ∑ m ∈ S, term m
        ≤ ∑ _m ∈ S, α := sum_le_sum hle_α
      _ = (S.card : ℝ) * α := by rw [sum_const, nsmul_eq_mul]
  have hcard := grid_card_Ico_le t0 δ (z / α - h) (z / α) hδ (by linarith) M
  have hsub : z / α - (z / α - h) = h := by ring
  rw [hsub] at hcard
  change δ * ∑ m ∈ range M, term m ≤ α * (h + δ)
  rw [hsum_eq]
  calc δ * ∑ m ∈ S, term m
      ≤ δ * ((S.card : ℝ) * α) := mul_le_mul_of_nonneg_left hsum_le hδ.le
    _ = α * (δ * (S.card : ℝ)) := by ring
    _ ≤ α * (h + δ) := mul_le_mul_of_nonneg_left hcard hα.le

/-- Right-slope of a triangle tent `tri (a * t - x) (b * t - y)`. -/
noncomputable def triSlope (a b x y t : ℝ) : ℝ :=
  (if x ≤ a * t then a else 0) + (if y ≤ b * t then b else 0) -
    (if x + y ≤ (a + b) * t then a + b else 0)

/-- Indicator of whether a triangle tent `tri (a * t - x) (b * t - y)` is active at `t`. -/
noncomputable def triActive (a b x y t : ℝ) : ℝ :=
  if (x ≤ a * t ↔ y ≤ b * t) then 0 else 1

lemma triActive_nonneg (a b x y t : ℝ) : 0 ≤ triActive a b x y t := by
  unfold triActive; split_ifs <;> norm_num

lemma triActive_le_one (a b x y t : ℝ) : triActive a b x y t ≤ 1 := by
  unfold triActive; split_ifs <;> norm_num

/-- Grid-sum bound for `triActive`. -/
lemma triActive_grid_le (a b x y t0 δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) ≤
      |b * x - a * y| / (a * b) + δ := by
  let L := min (x / a) (y / b)
  let R := max (x / a) (y / b)
  have hRL : R - L = |b * x - a * y| / (a * b) := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have h1 : x / a - y / b = (b * x - a * y) / (a * b) := by field_simp [ha.ne', hb.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
  let P (m : ℕ) : Prop := L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R
  let S := (range M).filter P
  have hle : ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) ≤ (S.card : ℝ) := by
    have hsub : ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) =
        ∑ m ∈ S, triActive a b x y (t0 + (m : ℝ) * δ) := by
      rw [← sum_subset (filter_subset P (range M))]
      intro m hm hnot
      have hnp : ¬ P m := fun hp => hnot (mem_filter.mpr ⟨hm, hp⟩)
      unfold triActive
      rw [if_pos]
      set t := t0 + (m : ℝ) * δ
      dsimp [P] at hnp
      by_contra hne
      have hmem : L ≤ t ∧ t < R := by
        by_cases hx : x ≤ a * t
        · have hy : ¬ (y ≤ b * t) := fun h => hne ⟨fun _ => h, fun _ => hx⟩
          push Not at hy
          have h1 : x / a ≤ t := (div_le_iff₀ ha).mpr (by linarith)
          have h2 : t < y / b := (lt_div_iff₀ hb).mpr (by linarith)
          exact ⟨(min_le_left _ _).trans h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
        · have hy : y ≤ b * t := by
            by_contra hny
            exact hne ⟨fun h => (hx h).elim, fun h => (hny h).elim⟩
          push Not at hx
          have h1 : y / b ≤ t := (div_le_iff₀ hb).mpr (by linarith)
          have h2 : t < x / a := (lt_div_iff₀ ha).mpr (by linarith)
          exact ⟨(min_le_right _ _).trans h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
      exact hnp hmem
    rw [hsub]
    calc ∑ m ∈ S, triActive a b x y (t0 + (m : ℝ) * δ)
        ≤ ∑ _m ∈ S, (1 : ℝ) := sum_le_sum (fun m _ => triActive_le_one _ _ _ _ _)
      _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hcard := grid_card_Ico_le t0 δ L R hδ (min_le_max) M
  rw [hRL] at hcard
  exact (mul_le_mul_of_nonneg_left hle hδ.le).trans hcard

/-- Grid-averaged secant error for a single triangle tent against its right-slope. -/
lemma tri_secant_wide_grid_le (a b x y t0 h δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope a b x y (t0 + (m : ℝ) * δ)| ≤
      2 * (a + b) * (h + δ) := by
  have hab : 0 < a + b := by linarith
  have h1 := hinge_secant_grid_le a x t0 h δ ha hh hδ M
  have h2 := hinge_secant_grid_le b y t0 h δ hb hh hδ M
  have h3 := hinge_secant_grid_le (a + b) (x + y) t0 h δ hab hh hδ M
  have hpt : ∀ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope a b x y (t0 + (m : ℝ) * δ)| ≤
      |(max 0 (a * (t0 + (m : ℝ) * δ + h) - x) - max 0 (a * (t0 + (m : ℝ) * δ) - x)) / h -
        (if x ≤ a * (t0 + (m : ℝ) * δ) then a else 0)| +
      |(max 0 (b * (t0 + (m : ℝ) * δ + h) - y) - max 0 (b * (t0 + (m : ℝ) * δ) - y)) / h -
        (if y ≤ b * (t0 + (m : ℝ) * δ) then b else 0)| +
      |(max 0 ((a + b) * (t0 + (m : ℝ) * δ + h) - (x + y)) -
        max 0 ((a + b) * (t0 + (m : ℝ) * δ) - (x + y))) / h -
        (if x + y ≤ (a + b) * (t0 + (m : ℝ) * δ) then a + b else 0)| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold tri triSlope
    have hs1 : (a * (t + h) - x) + (b * (t + h) - y) = (a + b) * (t + h) - (x + y) := by ring
    have hs2 : (a * t - x) + (b * t - y) = (a + b) * t - (x + y) := by ring
    rw [hs1, hs2]
    set d1 := (max 0 (a * (t + h) - x) - max 0 (a * t - x)) / h - (if x ≤ a * t then a else 0)
    set d2 := (max 0 (b * (t + h) - y) - max 0 (b * t - y)) / h - (if y ≤ b * t then b else 0)
    set d3 := (max 0 ((a + b) * (t + h) - (x + y)) - max 0 ((a + b) * t - (x + y))) / h -
      (if x + y ≤ (a + b) * t then a + b else 0)
    have heq : ((max 0 (a * (t + h) - x) + max 0 (b * (t + h) - y) -
        max 0 ((a + b) * (t + h) - (x + y))) -
        (max 0 (a * t - x) + max 0 (b * t - y) - max 0 ((a + b) * t - (x + y)))) / h -
        ((if x ≤ a * t then a else 0) + (if y ≤ b * t then b else 0) -
        (if x + y ≤ (a + b) * t then a + b else 0)) = d1 + d2 - d3 := by
      dsimp [d1, d2, d3]; ring
    rw [heq]
    have ht1 := abs_sub (d1 + d2) d3
    have ht2 := abs_add_le d1 d2
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  linarith

/-- Shifted version of `grid_sum_tri_le` on `t0 + m * δ`. -/
lemma grid_sum_tri_shift_le (a b x y t0 δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y) ≤
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
  have h := grid_sum_tri_le a b (x - a * t0) (y - b * t0) δ ha hb hδ M
  have hcancel : b * (x - a * t0) - a * (y - b * t0) = b * x - a * y := by ring
  rw [hcancel] at h
  have hcong : ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y) =
      ∑ m ∈ range M, tri (a * ((m : ℝ) * δ) - (x - a * t0)) (b * ((m : ℝ) * δ) - (y - b * t0)) := by
    apply sum_congr rfl; intro m _; congr 1 <;> ring
  rw [hcong]; exact h

/-- Grid-averaged secant size for a narrow triangle tent (without subtracting a slope). -/
lemma tri_secant_narrow_grid_le (a b x y t0 h δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h| ≤
      (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by
  have hpt : ∀ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h| ≤
      (1 / h) * (tri (a * ((t0 + h) + (m : ℝ) * δ) - x) (b * ((t0 + h) + (m : ℝ) * δ) - y) +
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) := by
    intro m _
    have hnn1 := tri_nonneg (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y)
    have hnn2 := tri_nonneg (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)
    have hrew : t0 + (m : ℝ) * δ + h = (t0 + h) + (m : ℝ) * δ := by ring
    rw [abs_div, abs_of_pos hh, div_eq_mul_inv, mul_comm, one_div]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    rw [← hrew]
    rw [abs_le]; constructor <;> linarith
  have h1 := grid_sum_tri_shift_le a b x y (t0 + h) δ ha hb hδ M
  have h2 := grid_sum_tri_shift_le a b x y t0 δ ha hb hδ M
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have hcalc : δ * ((1 / h) * ((∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) =
      (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) := by
    ring
  rw [hcalc] at hmul
  have hadd : (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) ≤
      (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by
    have hle := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 1 / h)
    calc (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
            (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
            (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)))
        ≤ (1 / h) * (((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) +
            ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b))) := hle
      _ = (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by ring
  exact hmul.trans hadd

/-- Integer and `√2`-integer parts of `triSlope` when `a = a1 + a2 * √2`, `b = b1 + b2 * √2`. -/
noncomputable def triSlopeA (a1 b1 : ℤ) (a b x y t : ℝ) : ℤ :=
  (if x ≤ a * t then a1 else 0) + (if y ≤ b * t then b1 else 0) -
    (if x + y ≤ (a + b) * t then a1 + b1 else 0)

noncomputable def triSlopeB (a2 b2 : ℤ) (a b x y t : ℝ) : ℤ :=
  (if x ≤ a * t then a2 else 0) + (if y ≤ b * t then b2 else 0) -
    (if x + y ≤ (a + b) * t then a2 + b2 else 0)

lemma triSlope_int_eq (a1 a2 b1 b2 : ℤ) (a b x y t : ℝ)
    (ha : a = (a1 : ℝ) + (a2 : ℝ) * s2) (hb : b = (b1 : ℝ) + (b2 : ℝ) * s2) :
    (triSlopeA a1 b1 a b x y t : ℝ) + (triSlopeB a2 b2 a b x y t : ℝ) * s2 =
      triSlope a b x y t := by
  unfold triSlopeA triSlopeB triSlope
  push_cast
  split_ifs <;> (try simp only [ha, hb]) <;> ring

lemma abs_tri_ite_le (u v : ℝ) (p q r : Prop) :
    |(if p then u else 0) + (if q then v else 0) - (if r then u + v else 0)| ≤ 2 * (|u| + |v|) := by
  have h1 := abs_add_le u v
  have h2 := abs_nonneg u
  have h3 := abs_nonneg v
  split_ifs
  · rw [sub_self, abs_zero]; linarith
  · rw [sub_zero]; linarith
  · rw [add_zero, show u - (u + v) = -v by ring, abs_neg]; linarith
  · rw [add_zero, sub_zero]; linarith
  · rw [zero_add, show v - (u + v) = -u by ring, abs_neg]; linarith
  · rw [zero_add, sub_zero]; linarith
  · rw [add_zero, zero_sub, abs_neg]; linarith
  · rw [add_zero, sub_self, abs_zero]; linarith

lemma triSlope_int_abs_le (a1 a2 b1 b2 : ℤ) (a b x y t : ℝ) :
    |(triSlopeA a1 b1 a b x y t : ℝ)| + |(triSlopeB a2 b2 a b x y t : ℝ)| ≤
      2 * (|(a1 : ℝ)| + |(b1 : ℝ)| + |(a2 : ℝ)| + |(b2 : ℝ)|) * triActive a b x y t := by
  unfold triSlopeA triSlopeB triActive
  by_cases heq : (x ≤ a * t ↔ y ≤ b * t)
  · rw [if_pos heq, mul_zero]
    by_cases hx : x ≤ a * t
    · have hy : y ≤ b * t := heq.mp hx
      have hxy : x + y ≤ (a + b) * t := by linarith
      simp only [hx, hy, hxy, ↓reduceIte, sub_self, Int.cast_zero, abs_zero, add_zero]; norm_num
    · have hy : ¬ (y ≤ b * t) := fun h => hx (heq.mpr h)
      have hxy : ¬ (x + y ≤ (a + b) * t) := by push Not at hx hy ⊢; linarith
      simp only [hx, hy, hxy, ↓reduceIte, add_zero, sub_self, Int.cast_zero, abs_zero]; norm_num
  · rw [if_neg heq, mul_one]
    have hA : |(((if x ≤ a * t then a1 else 0) + (if y ≤ b * t then b1 else 0) -
        (if x + y ≤ (a + b) * t then a1 + b1 else 0) : ℤ) : ℝ)| ≤
        2 * (|(a1 : ℝ)| + |(b1 : ℝ)|) := by
      push_cast; exact abs_tri_ite_le (a1 : ℝ) (b1 : ℝ) _ _ _
    have hB : |(((if x ≤ a * t then a2 else 0) + (if y ≤ b * t then b2 else 0) -
        (if x + y ≤ (a + b) * t then a2 + b2 else 0) : ℤ) : ℝ)| ≤
        2 * (|(a2 : ℝ)| + |(b2 : ℝ)|) := by
      push_cast; exact abs_tri_ite_le (a2 : ℝ) (b2 : ℝ) _ _ _
    linarith

/-- Discrete Cauchy-Schwarz for positive averages: `M^2 ≤ (∑ g) * (∑ g⁻¹)`. -/
lemma cauchy_schwarz_inv {M : ℕ} (g : ℕ → ℝ) (hg : ∀ m ∈ range M, 0 < g m) :
    (M : ℝ) ^ 2 ≤ (∑ m ∈ range M, g m) * (∑ m ∈ range M, (g m)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range M)
    (fun m => Real.sqrt (g m)) (fun m => (Real.sqrt (g m))⁻¹)
  have hlhs : ∑ m ∈ range M, Real.sqrt (g m) * (Real.sqrt (g m))⁻¹ = (M : ℝ) := by
    have h1 : ∀ m ∈ range M, Real.sqrt (g m) * (Real.sqrt (g m))⁻¹ = 1 := fun m hm =>
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hg m hm)).ne'
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hr1 : ∑ m ∈ range M, (Real.sqrt (g m)) ^ 2 = ∑ m ∈ range M, g m :=
    sum_congr rfl (fun m hm => Real.sq_sqrt (hg m hm).le)
  have hr2 : ∑ m ∈ range M, ((Real.sqrt (g m))⁻¹) ^ 2 = ∑ m ∈ range M, (g m)⁻¹ :=
    sum_congr rfl (fun m hm => by rw [inv_pow, Real.sq_sqrt (hg m hm).le])
  rw [hlhs, hr1, hr2] at hcs
  exact hcs

lemma sum_range_pow_two (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ, ih, pow_succ, pow_succ]; ring

/-- Geometric sum of powers of 2 up to `Δ`. -/
lemma dyadic_wide_sum_le (k_lo k_hi : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ Δ), (2 : ℝ) ^ k ≤ 2 * Δ := by
  let S := (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ Δ)
  change ∑ k ∈ S, (2 : ℝ) ^ k ≤ 2 * Δ
  by_cases hne : S.Nonempty
  · let km := S.max' hne
    have hkm_mem : km ∈ S := max'_mem S hne
    have hkm_le : (2 : ℝ) ^ km ≤ Δ := (mem_filter.mp hkm_mem).2
    have hsub : S ⊆ range (km + 1) := fun k hk =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' S k hk))
    have hle1 : ∑ k ∈ S, (2 : ℝ) ^ k ≤ ∑ k ∈ range (km + 1), (2 : ℝ) ^ k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [sum_range_pow_two km, pow_succ] at hle1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; linarith

/-- Geometric sum of inverse powers of 2 above `k_lo`. -/
lemma dyadic_inv_sum_le (k_lo k_hi : ℕ) :
    ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ k_lo := by
  by_cases hle : k_lo ≤ k_hi
  · have hsum_geo (m : ℕ) :
        ∑ j ∈ range m, ((1 : ℝ) / 2) ^ j = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
      induction m with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
    have hshift : ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k =
        (1 / (2 : ℝ) ^ k_lo) * ∑ j ∈ range (k_hi - k_lo), ((1 : ℝ) / 2) ^ j := by
      rw [mul_sum]
      symm
      refine sum_nbij (fun j => k_lo + j) ?_ ?_ ?_ ?_
      · intro j hj; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
      · intro j1 _ j2 _ he; dsimp only at he; omega
      · intro k hk; obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        exact ⟨k - k_lo, mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j _
        rw [pow_add, one_div_pow]
        field_simp
    rw [hshift, hsum_geo]
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (k_hi - k_lo) := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k_lo := by positivity
    have : 2 - 2 * ((1 : ℝ) / 2) ^ (k_hi - k_lo) ≤ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (2 : ℝ) ^ k_lo)
    have h2eq : (1 : ℝ) / (2 : ℝ) ^ k_lo * 2 = 2 / (2 : ℝ) ^ k_lo := by ring
    linarith
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity

/-- Geometric sum of `Δ^2 / 2^k` for `2^k > Δ`. -/
lemma dyadic_narrow_sum_le (k_lo k_hi : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), Δ ^ 2 / (2 : ℝ) ^ k ≤ 2 * Δ := by
  let S := (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)
  change ∑ k ∈ S, Δ ^ 2 / (2 : ℝ) ^ k ≤ 2 * Δ
  by_cases hne : S.Nonempty
  · let km := S.min' hne
    have hkm_mem : km ∈ S := min'_mem S hne
    have hkm_gt : Δ < (2 : ℝ) ^ km := (mem_filter.mp hkm_mem).2
    have hsub : S ⊆ Ico km k_hi := fun k hk =>
      mem_Ico.mpr ⟨min'_le S k hk, (mem_Ico.mp (mem_filter.mp hk).1).2⟩
    have hle1 : ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k ≤ ∑ k ∈ Ico km k_hi, (1 : ℝ) / (2 : ℝ) ^ k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hle2 := hle1.trans (dyadic_inv_sum_le km k_hi)
    have hrew : ∑ k ∈ S, Δ ^ 2 / (2 : ℝ) ^ k = Δ ^ 2 * ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hrew]
    have hmul : Δ ^ 2 * ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k ≤ Δ ^ 2 * (2 / (2 : ℝ) ^ km) :=
      mul_le_mul_of_nonneg_left hle2 (sq_nonneg Δ)
    have hfin : Δ ^ 2 * (2 / (2 : ℝ) ^ km) ≤ 2 * Δ := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ km := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith only [hkm_gt, hΔ]
    exact hmul.trans hfin
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; linarith

end Sec_L1Helpers

section Sec_BundledS

/-- Single-mark contribution to `S(t) = CA(t) + CA(u₀ t) + 2 CB(t) - CB(v₀ t)`. -/
noncomputable def S_term (x y t : ℝ) : ℝ :=
  tri (v0 * t - x) (u0 * t - y) +
  tri (v0 * (u0 * t) - x) (u0 * (u0 * t) - y) +
  2 * tri (u0 * t - x) (v0 * t - 2 * y) -
  tri (u0 * (v0 * t) - x) (v0 * (v0 * t) - 2 * y)

noncomputable def S_slope (x y t : ℝ) : ℝ :=
  triSlope v0 u0 x y t +
  triSlope (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlope u0 v0 x (2 * y) t -
  triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t

noncomputable def S_slopeA (x y t : ℝ) : ℤ :=
  triSlopeA 2 (-1) v0 u0 x y t +
  triSlopeA (-4) 3 (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlopeA (-1) 2 u0 v0 x (2 * y) t -
  triSlopeA (-4) 6 (u0 * v0) (v0 ^ 2) x (2 * y) t

noncomputable def S_slopeB (x y t : ℝ) : ℤ :=
  triSlopeB (-1) 1 v0 u0 x y t +
  triSlopeB 3 (-2) (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlopeB 1 (-1) u0 v0 x (2 * y) t -
  triSlopeB 3 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t

noncomputable def S_act (x y t : ℝ) : ℝ :=
  triActive v0 u0 x y t +
  triActive (v0 * u0) (u0 ^ 2) x y t +
  triActive u0 v0 x (2 * y) t +
  triActive (u0 * v0) (v0 ^ 2) x (2 * y) t

lemma S_act_nonneg (x y t : ℝ) : 0 ≤ S_act x y t := by
  unfold S_act
  have h1 := triActive_nonneg v0 u0 x y t
  have h2 := triActive_nonneg (v0 * u0) (u0 ^ 2) x y t
  have h3 := triActive_nonneg u0 v0 x (2 * y) t
  have h4 := triActive_nonneg (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

lemma S_act_le_four (x y t : ℝ) : S_act x y t ≤ 4 := by
  unfold S_act
  have h1 := triActive_le_one v0 u0 x y t
  have h2 := triActive_le_one (v0 * u0) (u0 ^ 2) x y t
  have h3 := triActive_le_one u0 v0 x (2 * y) t
  have h4 := triActive_le_one (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

lemma v0_repr : v0 = ((2 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * s2 := by unfold v0; push_cast; ring
lemma u0_repr : u0 = ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * s2 := by unfold u0; push_cast; ring
lemma v0u0_repr : v0 * u0 = ((-4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * s2 := by
  unfold v0 u0; push_cast; nlinarith [s2_sq]
lemma u0v0_repr : u0 * v0 = ((-4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * s2 := by
  rw [mul_comm]; exact v0u0_repr
lemma u0sq_repr : u0 ^ 2 = ((3 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) * s2 := by
  rw [u0_sq_eq]; push_cast; ring
lemma v0sq_repr : v0 ^ 2 = ((6 : ℤ) : ℝ) + ((-4 : ℤ) : ℝ) * s2 := by
  rw [v0_sq_eq]; push_cast; ring

lemma S_slope_eq_int (x y t : ℝ) :
    (S_slopeA x y t : ℝ) + (S_slopeB x y t : ℝ) * s2 = S_slope x y t := by
  have h1 := triSlope_int_eq 2 (-1) (-1) 1 v0 u0 x y t v0_repr u0_repr
  have h2 := triSlope_int_eq (-4) 3 3 (-2) (v0 * u0) (u0 ^ 2) x y t v0u0_repr u0sq_repr
  have h3 := triSlope_int_eq (-1) 1 2 (-1) u0 v0 x (2 * y) t u0_repr v0_repr
  have h4 := triSlope_int_eq (-4) 3 6 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t u0v0_repr v0sq_repr
  unfold S_slopeA S_slopeB S_slope
  push_cast
  linarith

lemma S_slope_abs_le (x y t : ℝ) :
    |(S_slopeA x y t : ℝ)| + |(S_slopeB x y t : ℝ)| ≤ 34 * S_act x y t := by
  have h1 := triSlope_int_abs_le 2 (-1) (-1) 1 v0 u0 x y t
  have h2 := triSlope_int_abs_le (-4) 3 3 (-2) (v0 * u0) (u0 ^ 2) x y t
  have h3 := triSlope_int_abs_le (-1) 1 2 (-1) u0 v0 x (2 * y) t
  have h4 := triSlope_int_abs_le (-4) 3 6 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t
  norm_num at h1 h2 h3 h4
  unfold S_slopeA S_slopeB S_act
  push_cast
  set a1 := (triSlopeA 2 (-1) v0 u0 x y t : ℝ)
  set a2 := (triSlopeA (-4) 3 (v0 * u0) (u0 ^ 2) x y t : ℝ)
  set a3 := (triSlopeA (-1) 2 u0 v0 x (2 * y) t : ℝ)
  set a4 := (triSlopeA (-4) 6 (u0 * v0) (v0 ^ 2) x (2 * y) t : ℝ)
  set b1 := (triSlopeB (-1) 1 v0 u0 x y t : ℝ)
  set b2 := (triSlopeB 3 (-2) (v0 * u0) (u0 ^ 2) x y t : ℝ)
  set b3 := (triSlopeB 1 (-1) u0 v0 x (2 * y) t : ℝ)
  set b4 := (triSlopeB 3 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t : ℝ)
  have hA : |a1 + a2 + 2 * a3 - a4| ≤ |a1| + |a2| + 2 * |a3| + |a4| := by
    have t1 := abs_sub (a1 + a2 + 2 * a3) a4
    have t2 := abs_add_le (a1 + a2) (2 * a3)
    have t3 := abs_add_le a1 a2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hB : |b1 + b2 + 2 * b3 - b4| ≤ |b1| + |b2| + 2 * |b3| + |b4| := by
    have t1 := abs_sub (b1 + b2 + 2 * b3) b4
    have t2 := abs_add_le (b1 + b2) (2 * b3)
    have t3 := abs_add_le b1 b2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hn1 := triActive_nonneg v0 u0 x y t
  have hn2 := triActive_nonneg (v0 * u0) (u0 ^ 2) x y t
  have hn3 := triActive_nonneg u0 v0 x (2 * y) t
  have hn4 := triActive_nonneg (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

lemma S_act_grid_le (x y t0 δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, S_act x y (t0 + (m : ℝ) * δ) ≤ 20 * |y - x / s2| + 4 * δ := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  have hv0 : v0 ≠ 0 := v0_pos.ne'
  have hu0 : u0 ≠ 0 := u0_pos.ne'
  have h1 := triActive_grid_le v0 u0 x y t0 δ v0_pos u0_pos hδ M
  have h2 := triActive_grid_le (v0 * u0) (u0 ^ 2) x y t0 δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hδ M
  have h3 := triActive_grid_le u0 v0 x (2 * y) t0 δ u0_pos v0_pos hδ M
  have h4 := triActive_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hδ M
  set Δ : ℝ := y - x / s2
  have hd1 : u0 * x - v0 * y = -v0 * Δ := by
    dsimp [Δ]; field_simp [hs]; rw [v0_eq_s2_mul_u0]; nlinarith [s2_sq]
  have hd2 : u0 ^ 2 * x - v0 * u0 * y = -(u0 * v0) * Δ := by
    have : u0 ^ 2 * x - v0 * u0 * y = u0 * (u0 * x - v0 * y) := by ring
    rw [this, hd1]; ring
  have hd3 : v0 * x - u0 * (2 * y) = -(2 * u0) * Δ := by
    have hvx : v0 * x = 2 * u0 * (x / s2) := by
      rw [v0_eq_s2_mul_u0]; field_simp [hs]; rw [s2_sq]; ring
    dsimp [Δ]; linarith only [hvx]
  have hd4 : v0 ^ 2 * x - u0 * v0 * (2 * y) = -(2 * u0 * v0) * Δ := by
    have : v0 ^ 2 * x - u0 * v0 * (2 * y) = v0 * (v0 * x - u0 * (2 * y)) := by ring
    rw [this, hd3]; ring
  have hb1 : |u0 * x - v0 * y| / (v0 * u0) ≤ 3 * |Δ| := by
    rw [hd1, abs_mul, abs_neg, abs_of_pos v0_pos]
    have hq : v0 * |Δ| / (v0 * u0) = (1 / u0) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 1 / u0 = s2 + 1 := by rw [div_eq_iff hu0]; unfold u0; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb2 : |u0 ^ 2 * x - v0 * u0 * y| / (v0 * u0 * u0 ^ 2) ≤ 6 * |Δ| := by
    rw [hd2, abs_mul, abs_neg, abs_of_pos (mul_pos u0_pos v0_pos)]
    have hq : u0 * v0 * |Δ| / (v0 * u0 * u0 ^ 2) = (1 / u0 ^ 2) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 1 / u0 ^ 2 = 3 + 2 * s2 := by
      rw [div_eq_iff (sq_pos_of_pos u0_pos).ne', u0_sq_eq]; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb3 : |v0 * x - u0 * (2 * y)| / (u0 * v0) ≤ 4 * |Δ| := by
    rw [hd3, abs_mul, abs_neg, abs_of_pos (by linarith [u0_pos] : 0 < 2 * u0)]
    have hq : 2 * u0 * |Δ| / (u0 * v0) = (2 / v0) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 2 / v0 = 2 + s2 := by rw [div_eq_iff hv0]; unfold v0; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb4 : |v0 ^ 2 * x - u0 * v0 * (2 * y)| / (u0 * v0 * v0 ^ 2) ≤ 6 * |Δ| := by
    rw [hd4, abs_mul, abs_neg, abs_of_pos (by have := u0_pos; have := v0_pos; positivity)]
    have hq : 2 * u0 * v0 * |Δ| / (u0 * v0 * v0 ^ 2) = (2 / v0 ^ 2) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 2 / v0 ^ 2 = 3 + 2 * s2 := by
      rw [div_eq_iff (sq_pos_of_pos v0_pos).ne', v0_sq_eq]; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hsplit : δ * ∑ m ∈ range M, S_act x y (t0 + (m : ℝ) * δ) =
      (δ * ∑ m ∈ range M, triActive v0 u0 x y (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive (v0 * u0) (u0 ^ 2) x y (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive u0 v0 x (2 * y) (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive (u0 * v0) (v0 ^ 2) x (2 * y) (t0 + (m : ℝ) * δ)) := by
    unfold S_act; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]; ring
  rw [hsplit]
  have hΔ_nn : 0 ≤ |Δ| := abs_nonneg Δ
  linarith

lemma S_secant_wide_grid_le (x y t0 h δ : ℝ) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h -
        S_slope x y (t0 + (m : ℝ) * δ)| ≤
      10 * (h + δ) := by
  have h1 := tri_secant_wide_grid_le v0 u0 x y t0 h δ v0_pos u0_pos hh hδ M
  have h2 := tri_secant_wide_grid_le (v0 * u0) (u0 ^ 2) x y t0 h δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hh hδ M
  have h3 := tri_secant_wide_grid_le u0 v0 x (2 * y) t0 h δ u0_pos v0_pos hh hδ M
  have h4 := tri_secant_wide_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 h δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hh hδ M
  have hpt : ∀ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h -
        S_slope x y (t0 + (m : ℝ) * δ)| ≤
      |(tri (v0 * (t0 + (m : ℝ) * δ + h) - x) (u0 * (t0 + (m : ℝ) * δ + h) - y) -
        tri (v0 * (t0 + (m : ℝ) * δ) - x) (u0 * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope v0 u0 x y (t0 + (m : ℝ) * δ)| +
      |(tri ((v0 * u0) * (t0 + (m : ℝ) * δ + h) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ + h) - y) -
        tri ((v0 * u0) * (t0 + (m : ℝ) * δ) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope (v0 * u0) (u0 ^ 2) x y (t0 + (m : ℝ) * δ)| +
      2 * |(tri (u0 * (t0 + (m : ℝ) * δ + h) - x) (v0 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri (u0 * (t0 + (m : ℝ) * δ) - x) (v0 * (t0 + (m : ℝ) * δ) - 2 * y)) / h -
        triSlope u0 v0 x (2 * y) (t0 + (m : ℝ) * δ)| +
      |(tri ((u0 * v0) * (t0 + (m : ℝ) * δ + h) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri ((u0 * v0) * (t0 + (m : ℝ) * δ) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ) - 2 * y)) / h -
        triSlope (u0 * v0) (v0 ^ 2) x (2 * y) (t0 + (m : ℝ) * δ)| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold S_term S_slope
    have r2a : v0 * (u0 * (t + h)) = (v0 * u0) * (t + h) := by ring
    have r2b : u0 * (u0 * (t + h)) = u0 ^ 2 * (t + h) := by ring
    have r2c : v0 * (u0 * t) = (v0 * u0) * t := by ring
    have r2d : u0 * (u0 * t) = u0 ^ 2 * t := by ring
    have r4a : u0 * (v0 * (t + h)) = (u0 * v0) * (t + h) := by ring
    have r4b : v0 * (v0 * (t + h)) = v0 ^ 2 * (t + h) := by ring
    have r4c : u0 * (v0 * t) = (u0 * v0) * t := by ring
    have r4d : v0 * (v0 * t) = v0 ^ 2 * t := by ring
    rw [r2a, r2b, r2c, r2d, r4a, r4b, r4c, r4d]
    set d1 := (tri (v0 * (t + h) - x) (u0 * (t + h) - y) - tri (v0 * t - x) (u0 * t - y)) / h -
      triSlope v0 u0 x y t
    set d2 := (tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) -
      tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y)) / h - triSlope (v0 * u0) (u0 ^ 2) x y t
    set d3 := (tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
      tri (u0 * t - x) (v0 * t - 2 * y)) / h - triSlope u0 v0 x (2 * y) t
    set d4 := (tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y) -
      tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y)) / h - triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t
    have heq : ((tri (v0 * (t + h) - x) (u0 * (t + h) - y) +
        tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) +
        2 * tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
        tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y)) -
        (tri (v0 * t - x) (u0 * t - y) +
        tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y) +
        2 * tri (u0 * t - x) (v0 * t - 2 * y) -
        tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y))) / h -
        (triSlope v0 u0 x y t + triSlope (v0 * u0) (u0 ^ 2) x y t +
        2 * triSlope u0 v0 x (2 * y) t - triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t) =
        d1 + d2 + 2 * d3 - d4 := by
      dsimp [d1, d2, d3, d4]; ring
    rw [heq]
    have t1 := abs_sub (d1 + d2 + 2 * d3) d4
    have t2 := abs_add_le (d1 + d2) (2 * d3)
    have t3 := abs_add_le d1 d2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have hcoeff : 2 * (v0 + u0) + 2 * (v0 * u0 + u0 ^ 2) + 2 * (2 * (u0 + v0)) + 2 * (u0 * v0 + v0 ^ 2) ≤ 10 := by
    have h1' : v0 + u0 = 1 := by linarith [u0_add_v0]
    have h2' : v0 * u0 + u0 ^ 2 = u0 := by linear_combination u0 * u0_add_v0
    have h4' : u0 * v0 + v0 ^ 2 = v0 := by linear_combination v0 * u0_add_v0
    rw [h1', h2', h4', u0_add_v0]; linarith [u0_add_v0]
  have hhd_nn : 0 ≤ h + δ := by linarith
  have htot : 2 * (v0 + u0) * (h + δ) + 2 * (v0 * u0 + u0 ^ 2) * (h + δ) +
      2 * (2 * (u0 + v0) * (h + δ)) + 2 * (u0 * v0 + v0 ^ 2) * (h + δ) ≤ 10 * (h + δ) := by
    nlinarith only [hcoeff, hhd_nn]
  linarith

lemma S_narrow_alg_bound (x y δ : ℝ) (hδ : 0 < δ) :
    ((u0 * x - v0 * y) ^ 2 / (v0 * u0 * (v0 + u0)) + δ * |u0 * x - v0 * y| / (v0 + u0) ≤
      2 * (y - x / s2) ^ 2 + δ * |y - x / s2|) ∧
    ((u0 ^ 2 * x - v0 * u0 * y) ^ 2 / (v0 * u0 * u0 ^ 2 * (v0 * u0 + u0 ^ 2)) +
      δ * |u0 ^ 2 * x - v0 * u0 * y| / (v0 * u0 + u0 ^ 2) ≤ 4 * (y - x / s2) ^ 2 + δ * |y - x / s2|) ∧
    ((v0 * x - u0 * (2 * y)) ^ 2 / (u0 * v0 * (u0 + v0)) +
      δ * |v0 * x - u0 * (2 * y)| / (u0 + v0) ≤ 3 * (y - x / s2) ^ 2 + 2 * δ * |y - x / s2|) ∧
    ((v0 ^ 2 * x - u0 * v0 * (2 * y)) ^ 2 / (u0 * v0 * v0 ^ 2 * (u0 * v0 + v0 ^ 2)) +
      δ * |v0 ^ 2 * x - u0 * v0 * (2 * y)| / (u0 * v0 + v0 ^ 2) ≤ 6 * (y - x / s2) ^ 2 + 2 * δ * |y - x / s2|) := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  have hv0 : v0 ≠ 0 := v0_pos.ne'
  have hu0 : u0 ≠ 0 := u0_pos.ne'
  set Δ : ℝ := y - x / s2
  have hd1 : u0 * x - v0 * y = -v0 * Δ := by
    dsimp [Δ]; field_simp [hs]; rw [v0_eq_s2_mul_u0]; nlinarith [s2_sq]
  have hd2 : u0 ^ 2 * x - v0 * u0 * y = -(u0 * v0) * Δ := by
    have : u0 ^ 2 * x - v0 * u0 * y = u0 * (u0 * x - v0 * y) := by ring
    rw [this, hd1]; ring
  have hd3 : v0 * x - u0 * (2 * y) = -(2 * u0) * Δ := by
    have hvx : v0 * x = 2 * u0 * (x / s2) := by
      rw [v0_eq_s2_mul_u0]; field_simp [hs]; rw [s2_sq]; ring
    dsimp [Δ]; linarith only [hvx]
  have hd4 : v0 ^ 2 * x - u0 * v0 * (2 * y) = -(2 * u0 * v0) * Δ := by
    have : v0 ^ 2 * x - u0 * v0 * (2 * y) = v0 * (v0 * x - u0 * (2 * y)) := by ring
    rw [this, hd3]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hvu : v0 + u0 = 1 := by linarith [u0_add_v0]
    rw [hd1, hvu, mul_one, div_one, abs_mul, abs_neg, abs_of_pos v0_pos]
    have hq : (-v0 * Δ) ^ 2 / (v0 * u0) = s2 * Δ ^ 2 := by rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0]
    rw [hq]
    have ha := mul_le_mul_of_nonneg_right (show s2 ≤ 2 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  · have hsum : v0 * u0 + u0 ^ 2 = u0 := by linear_combination u0 * u0_add_v0
    rw [hd2, hsum, abs_mul, abs_neg, abs_of_pos (mul_pos u0_pos v0_pos)]
    have hq : (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0) = (2 + s2) * Δ ^ 2 := by
      have hu_inv : v0 / u0 ^ 2 = 2 + s2 := by
        rw [div_eq_iff (sq_pos_of_pos u0_pos).ne', u0_sq_eq]; unfold v0; nlinarith [s2_sq]
      calc (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0)
          = (v0 / u0 ^ 2) * Δ ^ 2 := by field_simp [hv0, hu0]
        _ = (2 + s2) * Δ ^ 2 := by rw [hu_inv]
    have hl : δ * (u0 * v0 * |Δ|) / u0 = δ * (v0 * |Δ|) := by field_simp [hu0]
    rw [hq, hl]
    have ha := mul_le_mul_of_nonneg_right (show 2 + s2 ≤ 4 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  · rw [hd3, u0_add_v0, mul_one, div_one, abs_mul, abs_neg, abs_of_pos (by linarith [u0_pos] : 0 < 2 * u0)]
    have hq : (-(2 * u0) * Δ) ^ 2 / (u0 * v0) = (2 * s2) * Δ ^ 2 := by
      rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0, hs]; nlinarith [s2_sq]
    rw [hq]
    have ha := mul_le_mul_of_nonneg_right (show 2 * s2 ≤ 3 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (2 * u0 * |Δ|) ≤ 2 * δ * |Δ| := by
      have h' := mul_le_mul_of_nonneg_right (show 2 * u0 ≤ 2 by linarith [u0_lt_one]) (abs_nonneg Δ)
      have h'' := mul_le_mul_of_nonneg_left h' hδ.le
      linarith only [h'']
    linarith only [ha, hb]
  · have hsum : u0 * v0 + v0 ^ 2 = v0 := by linear_combination v0 * u0_add_v0
    rw [hd4, hsum, abs_mul, abs_neg, abs_of_pos (by have := u0_pos; have := v0_pos; positivity)]
    have hq : (-(2 * u0 * v0) * Δ) ^ 2 / (u0 * v0 * v0 ^ 2 * v0) = (2 * s2 + 2) * Δ ^ 2 := by
      have hv_inv : 4 * u0 / v0 ^ 2 = 2 * s2 + 2 := by
        rw [div_eq_iff (sq_pos_of_pos v0_pos).ne', v0_sq_eq]; unfold u0; nlinarith [s2_sq]
      calc (-(2 * u0 * v0) * Δ) ^ 2 / (u0 * v0 * v0 ^ 2 * v0)
          = (4 * u0 / v0 ^ 2) * Δ ^ 2 := by field_simp [hv0, hu0]; ring
        _ = (2 * s2 + 2) * Δ ^ 2 := by rw [hv_inv]
    have hl : δ * (2 * u0 * v0 * |Δ|) / v0 = δ * (2 * u0 * |Δ|) := by field_simp [hv0]
    rw [hq, hl]
    have ha := mul_le_mul_of_nonneg_right (show 2 * s2 + 2 ≤ 6 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (2 * u0 * |Δ|) ≤ 2 * δ * |Δ| := by
      have h' := mul_le_mul_of_nonneg_right (show 2 * u0 ≤ 2 by linarith [u0_lt_one]) (abs_nonneg Δ)
      have h'' := mul_le_mul_of_nonneg_left h' hδ.le
      linarith only [h'']
    linarith only [ha, hb]

lemma S_secant_narrow_grid_le (x y t0 h δ : ℝ) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h| ≤
      (40 / h) * (y - x / s2) ^ 2 + (16 * δ / h) * |y - x / s2| := by
  have h1 := tri_secant_narrow_grid_le v0 u0 x y t0 h δ v0_pos u0_pos hh hδ M
  have h2 := tri_secant_narrow_grid_le (v0 * u0) (u0 ^ 2) x y t0 h δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hh hδ M
  have h3 := tri_secant_narrow_grid_le u0 v0 x (2 * y) t0 h δ u0_pos v0_pos hh hδ M
  have h4 := tri_secant_narrow_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 h δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hh hδ M
  have hpt : ∀ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h| ≤
      |(tri (v0 * (t0 + (m : ℝ) * δ + h) - x) (u0 * (t0 + (m : ℝ) * δ + h) - y) -
        tri (v0 * (t0 + (m : ℝ) * δ) - x) (u0 * (t0 + (m : ℝ) * δ) - y)) / h| +
      |(tri ((v0 * u0) * (t0 + (m : ℝ) * δ + h) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ + h) - y) -
        tri ((v0 * u0) * (t0 + (m : ℝ) * δ) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ) - y)) / h| +
      2 * |(tri (u0 * (t0 + (m : ℝ) * δ + h) - x) (v0 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri (u0 * (t0 + (m : ℝ) * δ) - x) (v0 * (t0 + (m : ℝ) * δ) - 2 * y)) / h| +
      |(tri ((u0 * v0) * (t0 + (m : ℝ) * δ + h) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri ((u0 * v0) * (t0 + (m : ℝ) * δ) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ) - 2 * y)) / h| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold S_term
    have r2a : v0 * (u0 * (t + h)) = (v0 * u0) * (t + h) := by ring
    have r2b : u0 * (u0 * (t + h)) = u0 ^ 2 * (t + h) := by ring
    have r2c : v0 * (u0 * t) = (v0 * u0) * t := by ring
    have r2d : u0 * (u0 * t) = u0 ^ 2 * t := by ring
    have r4a : u0 * (v0 * (t + h)) = (u0 * v0) * (t + h) := by ring
    have r4b : v0 * (v0 * (t + h)) = v0 ^ 2 * (t + h) := by ring
    have r4c : u0 * (v0 * t) = (u0 * v0) * t := by ring
    have r4d : v0 * (v0 * t) = v0 ^ 2 * t := by ring
    rw [r2a, r2b, r2c, r2d, r4a, r4b, r4c, r4d]
    set d1 := (tri (v0 * (t + h) - x) (u0 * (t + h) - y) - tri (v0 * t - x) (u0 * t - y)) / h
    set d2 := (tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) -
      tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y)) / h
    set d3 := (tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
      tri (u0 * t - x) (v0 * t - 2 * y)) / h
    set d4 := (tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y) -
      tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y)) / h
    have heq : ((tri (v0 * (t + h) - x) (u0 * (t + h) - y) +
        tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) +
        2 * tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
        tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y)) -
        (tri (v0 * t - x) (u0 * t - y) +
        tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y) +
        2 * tri (u0 * t - x) (v0 * t - 2 * y) -
        tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y))) / h = d1 + d2 + 2 * d3 - d4 := by
      dsimp [d1, d2, d3, d4]; ring
    rw [heq]
    have t1 := abs_sub (d1 + d2 + 2 * d3) d4
    have t2 := abs_add_le (d1 + d2) (2 * d3)
    have t3 := abs_add_le d1 d2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  obtain ⟨hb1, hb2, hb3, hb4⟩ := S_narrow_alg_bound x y δ hδ
  set Δ : ℝ := y - x / s2
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have h2h : (0 : ℝ) ≤ 2 / h := by positivity
  have hc1 := h1.trans (mul_le_mul_of_nonneg_left hb1 h2h)
  have hc2 := h2.trans (mul_le_mul_of_nonneg_left hb2 h2h)
  have hc3 := h3.trans (mul_le_mul_of_nonneg_left hb3 h2h)
  have hc4 := h4.trans (mul_le_mul_of_nonneg_left hb4 h2h)
  have hcomb : (2 / h) * (2 * Δ ^ 2 + δ * |Δ|) + (2 / h) * (4 * Δ ^ 2 + δ * |Δ|) +
      2 * ((2 / h) * (3 * Δ ^ 2 + 2 * δ * |Δ|)) + (2 / h) * (6 * Δ ^ 2 + 2 * δ * |Δ|) =
      (36 / h) * Δ ^ 2 + (16 * δ / h) * |Δ| := by ring
  have h36 : (36 / h) * Δ ^ 2 ≤ (40 / h) * Δ ^ 2 := by
    have : (36 : ℝ) / h ≤ 40 / h := div_le_div_of_nonneg_right (by norm_num) hh.le
    exact mul_le_mul_of_nonneg_right this (sq_nonneg Δ)
  linarith only [hmul, hc1, hc2, hc3, hc4, hcomb, h36]

end Sec_BundledS

section Sec_L1Log

lemma dyadic_sum_powers_le (k_lo k_hi : ℕ) :
    ∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k_hi := by
  have hsub : Ico k_lo k_hi ⊆ range k_hi := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
  have hle : ∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ ∑ k ∈ range k_hi, (2 : ℝ) ^ k :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsum : ∑ k ∈ range k_hi, (2 : ℝ) ^ k = (2 : ℝ) ^ k_hi - 1 := by
    clear hsub hle
    induction k_hi with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  linarith

lemma norm_bound_from_g (A B q : ℤ) (N_act : ℝ) (hN : 0 ≤ N_act) (hq : 1 ≤ q)
    (hAB : |(A : ℝ)| + |(B : ℝ)| ≤ 34 * N_act) :
    (210 * (N_act + (q : ℝ)))⁻¹ ≤ |((A : ℝ) + (B : ℝ) * s2) - s2 * ((q : ℝ) - 1 / 2)| := by
  have hnorm := norm_sqrt2_half_int A B q
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : 0 < 2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2| := by
    have hnz : 2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2 ≠ 0 := by
      intro h0
      have h4 : (2 * (A : ℝ)) ^ 2 = 2 * (2 * (B : ℝ) - 2 * (q : ℝ) + 1) ^ 2 := by
        have h5 : 2 * (A : ℝ) = (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2 := sub_eq_zero.mp h0
        rw [h5, mul_pow, s2_sq]; ring
      have h4Z : (2 * A) ^ 2 = 2 * (2 * B - 2 * q + 1) ^ 2 := by exact_mod_cast h4
      have hmod1 : ((2 * A) ^ 2) % 4 = 0 := by
        have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        omega
      have hmod2 : (2 * (2 * B - 2 * q + 1) ^ 2) % 4 = 2 := by
        have : 2 * (2 * B - 2 * q + 1) ^ 2 = 4 * (2 * (B - q) ^ 2 + 2 * (B - q)) + 2 := by ring
        omega
      omega
    exact mul_pos (by norm_num) (abs_pos.mpr hnz)
  have hden_le : 2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2| ≤ 210 * (N_act + (q : ℝ)) := by
    have ht1 := abs_sub (2 * (A : ℝ)) ((2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos s2_pos] at ht1
    have ht2 : |2 * (B : ℝ) - 2 * (q : ℝ) + 1| ≤ 2 * |(B : ℝ)| + 2 * (q : ℝ) + 1 := by
      have t1 := abs_add_le (2 * (B : ℝ) - 2 * (q : ℝ)) (1 : ℝ)
      have t2 := abs_sub (2 * (B : ℝ)) (2 * (q : ℝ))
      rw [abs_of_pos zero_lt_one] at t1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by linarith : (0 : ℝ) < q)] at t2
      linarith
    have hs3 : |2 * (B : ℝ) - 2 * (q : ℝ) + 1| * s2 ≤ (2 * |(B : ℝ)| + 2 * (q : ℝ) + 1) * (3 / 2) := by
      have hnn : 0 ≤ 2 * |(B : ℝ)| + 2 * (q : ℝ) + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_right ht2 s2_pos.le
      have h2 := mul_le_mul_of_nonneg_left s2_lt.le hnn
      linarith
    linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]
  have hinv_le : (210 * (N_act + (q : ℝ)))⁻¹ ≤
      (2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2|)⁻¹ :=
    inv_anti₀ hden_pos hden_le
  have hcomm : ((q : ℝ) - 1 / 2) * s2 = s2 * ((q : ℝ) - 1 / 2) := by ring
  rw [one_div, hcomm] at hnorm
  exact hinv_le.trans hnorm

lemma FutFar_S_term_zero {T i j : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) (hi : 10 * T ≤ i) (hj : 2 * (T : ℝ) < (j : ℝ)) :
    S_term (i : ℝ) (j : ℝ) t = 0 := by
  have hiR : 10 * (T : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hut : u0 * t ≤ t := mul_le_of_le_one_left ht0 u0_lt_one.le
  have hvt : v0 * t ≤ t := mul_le_of_le_one_left ht0 v0_lt_one.le
  have hvut : v0 * (u0 * t) ≤ t := (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) v0_lt_one.le).trans hut
  have huvt : u0 * (v0 * t) ≤ t := (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) u0_lt_one.le).trans hvt
  have hu3 : u0 * t ≤ 2 * (T : ℝ) := by
    have hu_half : u0 ≤ 1 / 2 := by unfold u0; linarith [s2_lt]
    have h1 : u0 * t ≤ (1 / 2) * t := mul_le_mul_of_nonneg_right hu_half ht0
    linarith only [h1, ht3, hT_nn]
  have hu23 : u0 * (u0 * t) ≤ 2 * (T : ℝ) :=
    (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) u0_lt_one.le).trans hu3
  have hv3 : v0 * t ≤ 4 * (T : ℝ) := by linarith only [hvt, ht3, hT_nn]
  have hv23 : v0 * (v0 * t) ≤ 4 * (T : ℝ) :=
    (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) v0_lt_one.le).trans hv3
  have ht1 : tri (v0 * t - (i : ℝ)) (u0 * t - (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hvt, ht3, hiR, hT_nn]) (by linarith only [hu3, hj])
  have ht2 : tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hvut, ht3, hiR, hT_nn]) (by linarith only [hu23, hj])
  have ht3' : tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hut, ht3, hiR, hT_nn]) (by linarith only [hv3, hj])
  have ht4 : tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [huvt, ht3, hiR, hT_nn]) (by linarith only [hv23, hj])
  unfold S_term; rw [ht1, ht2, ht3', ht4]; ring

lemma dyadic_k_step_bound (Past10 FutAct : Finset ℕ) (hDisj : Disjoint Past10 FutAct)
    (j : ℕ → ℕ) (q : ℤ) (hq : 1 ≤ q) (C_S T_R δ h : ℝ)
    (hT_pos : 0 < T_R) (hδ_pos : 0 < δ) (hh_pos : 0 < h) (hh_le_T : h ≤ T_R)
    (M : ℕ) (hMδ : (M : ℝ) * δ = T_R)
    (hS_approx : ∀ t : ℝ, 0 ≤ t → t ≤ 3 * T_R →
      |(∑ i ∈ Past10 ∪ FutAct, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
        C_S * Real.sqrt (3 * T_R + 1)) :
    δ * ∑ m ∈ range M,
      (210 * ((∑ i ∈ Past10 ∪ FutAct, S_act (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) + (q : ℝ)))⁻¹ ≤
      T_R * (2 * C_S * Real.sqrt (3 * T_R + 1) / h) +
      (FutAct.card : ℝ) * (10 * (h + δ)) +
      (∑ _i ∈ Past10.filter (fun i => h ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * (h + δ)) +
      (∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < h),
        ((40 / h) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
         (16 * δ / h) * |(j i : ℝ) - (i : ℝ) / s2|)) := by
  let Act := Past10 ∪ FutAct
  let PastW := Past10.filter (fun i => h ≤ |(j i : ℝ) - (i : ℝ) / s2|)
  let PastN := Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < h)
  let Wide := FutAct ∪ PastW
  have hDisjW : Disjoint FutAct PastW := hDisj.symm.mono_right (filter_subset _ _)
  have hDisjWN : Disjoint Wide PastN := by
    rw [disjoint_union_left]
    exact ⟨hDisj.symm.mono_right (filter_subset _ _),
           disjoint_filter.mpr (fun _ _ h1 h2 => not_lt.mpr h1 h2)⟩
  have hAct_eq : Act = Wide ∪ PastN := by
    ext _i
    simp only [Act, Wide, PastW, PastN, mem_union, mem_filter]
    by_cases hlt' : |(j _i : ℝ) - (_i : ℝ) / s2| < h
    · have hnot : ¬ h ≤ |(j _i : ℝ) - (_i : ℝ) / s2| := not_le.mpr hlt'
      tauto
    · have hge' : h ≤ |(j _i : ℝ) - (_i : ℝ) / s2| := le_of_not_gt hlt'
      tauto
  have hpt : ∀ m ∈ range M,
      (210 * ((∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) + (q : ℝ)))⁻¹ ≤
        2 * C_S * Real.sqrt (3 * T_R + 1) / h +
        (∑ i ∈ Wide, |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h -
          S_slope (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)|) +
        (∑ i ∈ PastN, |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h|) := by
    intro m hm
    set t := T_R + (m : ℝ) * δ
    have hm_lt : (m : ℝ) < (M : ℝ) := by exact_mod_cast mem_range.mp hm
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht2 : t ≤ 2 * T_R := by
      have : (m : ℝ) * δ ≤ T_R := by rw [← hMδ]; exact mul_le_mul_of_nonneg_right hm_lt.le hδ_pos.le
      dsimp [t]; linarith
    have hth3 : t + h ≤ 3 * T_R := by linarith
    let A_m : ℤ := ∑ i ∈ Wide, S_slopeA (i : ℝ) (j i : ℝ) t
    let B_m : ℤ := ∑ i ∈ Wide, S_slopeB (i : ℝ) (j i : ℝ) t
    have hAB_eq : (A_m : ℝ) + (B_m : ℝ) * s2 = ∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t := by
      dsimp [A_m, B_m]; push_cast; rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => S_slope_eq_int (i : ℝ) (j i : ℝ) t)
    have hAB_bd : |(A_m : ℝ)| + |(B_m : ℝ)| ≤ 34 * ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t := by
      have hA : |(A_m : ℝ)| ≤ ∑ i ∈ Wide, |(S_slopeA (i : ℝ) (j i : ℝ) t : ℝ)| := by
        dsimp [A_m]; push_cast; exact abs_sum_le_sum_abs _ _
      have hB : |(B_m : ℝ)| ≤ ∑ i ∈ Wide, |(S_slopeB (i : ℝ) (j i : ℝ) t : ℝ)| := by
        dsimp [B_m]; push_cast; exact abs_sum_le_sum_abs _ _
      have hW_sub : Wide ⊆ Act := by rw [hAct_eq]; exact subset_union_left
      calc |(A_m : ℝ)| + |(B_m : ℝ)|
          ≤ ∑ i ∈ Wide, (|(S_slopeA (i : ℝ) (j i : ℝ) t : ℝ)| + |(S_slopeB (i : ℝ) (j i : ℝ) t : ℝ)|) := by
            rw [sum_add_distrib]; linarith
        _ ≤ ∑ i ∈ Wide, (34 * S_act (i : ℝ) (j i : ℝ) t) := sum_le_sum (fun i _ => S_slope_abs_le _ _ _)
        _ = 34 * ∑ i ∈ Wide, S_act (i : ℝ) (j i : ℝ) t := by rw [← mul_sum]
        _ ≤ 34 * ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hW_sub (fun _ _ _ => S_act_nonneg _ _ _)) (by norm_num)
    have hN_nn : 0 ≤ ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t := sum_nonneg (fun _ _ => S_act_nonneg _ _ _)
    have hnorm := norm_bound_from_g A_m B_m q (∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t) hN_nn hq hAB_bd
    rw [hAB_eq] at hnorm
    have hboot1 := hS_approx (t + h) (by linarith) hth3
    have hboot2 := hS_approx t ht0 (by linarith)
    have hboot_sec : |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2)| ≤
        2 * C_S * Real.sqrt (3 * T_R + 1) / h := by
      have hrew : ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2) =
          (((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - s2 * ((q : ℝ) - 1 / 2) * (t + h)) -
          ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t)) / h := by
        field_simp [hh_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hh_pos]
      apply div_le_div_of_nonneg_right _ hh_pos.le
      exact (abs_sub _ _).trans (by linarith)
    have hdiff_split : ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) =
        (∑ i ∈ Wide, ((S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h -
          S_slope (i : ℝ) (j i : ℝ) t)) +
        (∑ i ∈ PastN, (S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h) := by
      rw [hAct_eq, Finset.sum_union hDisjWN, Finset.sum_union hDisjWN]
      simp only [sum_sub_distrib, sub_div, add_div, sum_div]
      ring
    have hdiff_abs : |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| ≤
        (∑ i ∈ Wide, |(S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h -
          S_slope (i : ℝ) (j i : ℝ) t|) +
        (∑ i ∈ PastN, |(S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h|) := by
      rw [hdiff_split]
      exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
    have htri : |(∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2)| ≤
        |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2)| +
        |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| := by
      have h1 := abs_sub_le (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)
        (((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h)
        (s2 * ((q : ℝ) - 1 / 2))
      have h2 : |(∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) -
          ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h| =
          |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h -
          (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| := abs_sub_comm _ _
      linarith only [h1, h2]
    linarith only [hnorm, htri, hboot_sec, hdiff_abs]
  have hsum_m := mul_le_mul_of_nonneg_left (sum_le_sum hpt) hδ_pos.le
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      mul_add, mul_add] at hsum_m
  have hboot_m : δ * ((M : ℝ) * (2 * C_S * Real.sqrt (3 * T_R + 1) / h)) =
      T_R * (2 * C_S * Real.sqrt (3 * T_R + 1) / h) := by
    rw [← mul_assoc, mul_comm δ (M : ℝ), hMδ]
  have hW_m : δ * ∑ m ∈ range M, ∑ i ∈ Wide,
        |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h -
          S_slope (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)| ≤
      (FutAct.card : ℝ) * (10 * (h + δ)) + ∑ i ∈ PastW, 10 * (h + δ) := by
    rw [sum_comm, mul_sum]
    calc _ ≤ ∑ i ∈ Wide, (10 * (h + δ)) :=
          sum_le_sum (fun i _ => S_secant_wide_grid_le (i : ℝ) (j i : ℝ) T_R h δ hh_pos hδ_pos M)
      _ = (∑ _i ∈ FutAct, 10 * (h + δ)) + (∑ _i ∈ PastW, 10 * (h + δ)) := Finset.sum_union hDisjW
      _ = (FutAct.card : ℝ) * (10 * (h + δ)) + ∑ _i ∈ PastW, 10 * (h + δ) := by
          rw [sum_const, nsmul_eq_mul]
  have hN_m : δ * ∑ m ∈ range M, ∑ i ∈ PastN,
        |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h| ≤
      ∑ i ∈ PastN, ((40 / h) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
        (16 * δ / h) * |(j i : ℝ) - (i : ℝ) / s2|) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum (fun i _ => S_secant_narrow_grid_le (i : ℝ) (j i : ℝ) T_R h δ hh_pos hδ_pos M)
  linarith only [hsum_m, hboot_m, hW_m, hN_m]

lemma dyadic_past_sum_le (Past10 : Finset ℕ) (j : ℕ → ℕ) (k_lo k_hi : ℕ) (δ : ℝ) (hδ_pos : 0 < δ) :
    (∑ k ∈ Ico k_lo k_hi,
        ∑ _i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) ≤
      20 * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) +
      10 * (Past10.card : ℝ) * ((k_hi - k_lo : ℕ) : ℝ) * δ ∧
    (∑ k ∈ Ico k_lo k_hi,
        ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) ≤
      80 * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) +
      16 * ((k_hi - k_lo : ℕ) : ℝ) * δ * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) := by
  let L1_10 : ℝ := ∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|
  let K_dyad : ℕ := k_hi - k_lo
  constructor
  · have hswap : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) =
        ∑ i ∈ Past10,
          ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|),
            10 * ((2 : ℝ) ^ k + δ) := by
      simp only [sum_filter]; exact sum_comm
    rw [hswap]
    have hi_bd : ∀ i ∈ Past10,
        ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) ≤
        20 * |(j i : ℝ) - (i : ℝ) / s2| + 10 * (K_dyad : ℝ) * δ := by
      intro i _
      have hsplit : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|),
            10 * ((2 : ℝ) ^ k + δ) =
          10 * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), (2 : ℝ) ^ k) +
          10 * (((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card : ℝ) * δ := by
        have h1' : ∀ k, 10 * ((2 : ℝ) ^ k + δ) = 10 * (2 : ℝ) ^ k + 10 * δ := fun k => by ring
        simp only [h1', sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
      rw [hsplit]
      have hgeo := dyadic_wide_sum_le k_lo k_hi |(j i : ℝ) - (i : ℝ) / s2| (abs_nonneg _)
      have hcard : (((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card : ℝ) ≤ (K_dyad : ℝ) := by
        have : ((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card ≤ (Ico k_lo k_hi).card :=
          card_filter_le _ _
        rw [Nat.card_Ico] at this; exact_mod_cast this
      nlinarith only [hgeo, hcard, hδ_pos]
    calc _ ≤ ∑ i ∈ Past10, (20 * |(j i : ℝ) - (i : ℝ) / s2| + 10 * (K_dyad : ℝ) * δ) := sum_le_sum hi_bd
      _ = 20 * L1_10 + 10 * (Past10.card : ℝ) * (K_dyad : ℝ) * δ := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; dsimp [L1_10]; ring
  · have hswap : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) =
        ∑ i ∈ Past10,
          ∑ k ∈ (Ico k_lo k_hi).filter (fun k => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) := by
      simp only [sum_filter]; exact sum_comm
    rw [hswap]
    have hi_bd : ∀ i ∈ Past10,
        ∑ k ∈ (Ico k_lo k_hi).filter (fun k => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) ≤
        80 * |(j i : ℝ) - (i : ℝ) / s2| + 16 * (K_dyad : ℝ) * δ * |(j i : ℝ) - (i : ℝ) / s2| := by
      intro i _
      set Δ := |(j i : ℝ) - (i : ℝ) / s2|
      have hsq : ((j i : ℝ) - (i : ℝ) / s2) ^ 2 = Δ ^ 2 := (sq_abs _).symm
      rw [hsq]
      have hsplit : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * Δ ^ 2 + (16 * δ / (2 : ℝ) ^ k) * Δ) =
          40 * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), Δ ^ 2 / (2 : ℝ) ^ k) +
          16 * δ * Δ * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1 <;> (apply sum_congr rfl; intro k _; ring)
      rw [hsplit]
      have hgeo := dyadic_narrow_sum_le k_lo k_hi Δ (abs_nonneg _)
      have hinv : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k ≤ (K_dyad : ℝ) := by
        calc _ ≤ ∑ _k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) :=
              sum_le_sum (fun k _ => div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
          _ = (((Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)).card : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (K_dyad : ℝ) := by
              have : ((Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)).card ≤ (Ico k_lo k_hi).card :=
                card_filter_le _ _
              rw [Nat.card_Ico] at this; exact_mod_cast this
      have h16 : 16 * δ * Δ * ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k ≤
          16 * δ * Δ * (K_dyad : ℝ) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      linarith only [hgeo, h16]
    calc _ ≤ ∑ i ∈ Past10, (80 * |(j i : ℝ) - (i : ℝ) / s2| + 16 * (K_dyad : ℝ) * δ * |(j i : ℝ) - (i : ℝ) / s2|) :=
          sum_le_sum hi_bd
      _ = 80 * L1_10 + 16 * (K_dyad : ℝ) * δ * L1_10 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]

lemma dyadic_err_terms_le (T L L1 L2 k_lo k_hi : ℕ) (C_S K_A FA_card δ : ℝ)
    (hCS_nn : 0 ≤ C_S) (hKA_nn : 0 ≤ K_A) (hFA_nn : 0 ≤ FA_card)
    (hT_pos : 0 < (T : ℝ)) (hT_lo : 2 ^ L ≤ T) (hT_hi : T < 2 ^ (L + 1))
    (hL1 : 2000 * (C_S + 1) ^ 2 < (2 : ℝ) ^ L1)
    (hL2 : 2000 * (18 * K_A + 1) < (2 : ℝ) ^ L2)
    (hFA : FA_card ≤ 18 * K_A)
    (hklo_ge : L + L1 ≤ k_lo * 2) (hkhi_le : k_hi + L2 ≤ L)
    (hδFA : 10 * FA_card * ((k_hi - k_lo : ℕ) : ℝ) * δ ≤ (T : ℝ)) :
    (∑ k ∈ Ico k_lo k_hi, (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k)) ≤ (T : ℝ) ∧
    (∑ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ))) ≤ 2 * (T : ℝ) := by
  constructor
  · have hpull : ∑ k ∈ Ico k_lo k_hi, (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k) =
        (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) * ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hpull]
    have hgeo := dyadic_inv_sum_le k_lo k_hi
    have hmul := mul_le_mul_of_nonneg_left hgeo
      (mul_nonneg hT_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCS_nn) (Real.sqrt_nonneg (3 * (T : ℝ) + 1))))
    have hcs_le : 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k_lo ≤ 1 := by
      have hsq : (4 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ k_lo) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
        have h3T : 3 * (T : ℝ) + 1 ≤ 8 * (2 : ℝ) ^ L := by
          have hT_hiR : (T : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hT_hi
          rw [pow_succ] at hT_hiR
          have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
          linarith
        have hpow_ge : (2 : ℝ) ^ L * (2 : ℝ) ^ L1 ≤ (2 : ℝ) ^ (k_lo * 2) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hklo_ge
        have hCS_bd : 16 * C_S ^ 2 * 8 ≤ (2 : ℝ) ^ L1 := by
          have : 16 * C_S ^ 2 * 8 ≤ 2000 * (C_S + 1) ^ 2 := by nlinarith only [hCS_nn]
          linarith only [this, hL1]
        have h1' : (4 : ℝ) ^ 2 * C_S ^ 2 * (3 * (T : ℝ) + 1) ≤ (16 * C_S ^ 2 * 8) * (2 : ℝ) ^ L := by
          have := mul_le_mul_of_nonneg_left h3T (show 0 ≤ (4 : ℝ) ^ 2 * C_S ^ 2 by positivity)
          linarith
        have h2' : (16 * C_S ^ 2 * 8) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ L1 * (2 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_right hCS_bd (by positivity)
        linarith only [h1', h2', hpow_ge, show (2 : ℝ) ^ L1 * (2 : ℝ) ^ L = (2 : ℝ) ^ L * (2 : ℝ) ^ L1 by ring]
      rw [div_le_one (by positivity)]
      have hnn1 : 0 ≤ 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCS_nn) (Real.sqrt_nonneg _)
      have hnn2 : (0 : ℝ) ≤ (2 : ℝ) ^ k_lo := by positivity
      nlinarith only [hsq, hnn1, hnn2, sq_nonneg ((2 : ℝ) ^ k_lo - 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1))]
    have hrew2 : (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) * (2 / (2 : ℝ) ^ k_lo) =
        (T : ℝ) * (4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k_lo) := by ring
    rw [hrew2] at hmul
    exact hmul.trans (by nlinarith only [hcs_le, hT_pos])
  · have hrew : ∑ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ)) =
        10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k) +
        10 * FA_card * ((k_hi - k_lo : ℕ) : ℝ) * δ := by
      have h1' : ∀ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ)) =
          10 * FA_card * (2 : ℝ) ^ k + 10 * FA_card * δ := fun k _ => by ring
      rw [sum_congr rfl h1', sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    rw [hrew]
    have hA : 10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k) ≤ (T : ℝ) := by
      have hpow := dyadic_sum_powers_le k_lo k_hi
      have hpow_T : (2 : ℝ) ^ k_hi * (2 : ℝ) ^ L2 ≤ (T : ℝ) := by
        have h1' : (2 : ℝ) ^ (k_hi + L2) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hkhi_le
        have h2' : (2 : ℝ) ^ L ≤ (T : ℝ) := by exact_mod_cast hT_lo
        rw [pow_add] at h1'; linarith
      have hFA' : 10 * FA_card ≤ (2 : ℝ) ^ L2 := by
        have : 10 * FA_card ≤ 2000 * (18 * K_A + 1) := by nlinarith only [hFA, hKA_nn]
        linarith only [this, hL2]
      calc 10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k)
          ≤ 10 * FA_card * (2 : ℝ) ^ k_hi := mul_le_mul_of_nonneg_left hpow (by linarith)
        _ ≤ (2 : ℝ) ^ L2 * (2 : ℝ) ^ k_hi := mul_le_mul_of_nonneg_right hFA' (by positivity)
        _ ≤ (T : ℝ) := by linarith only [hpow_T, show (2 : ℝ) ^ L2 * (2 : ℝ) ^ k_hi = (2 : ℝ) ^ k_hi * (2 : ℝ) ^ L2 by ring]
    linarith only [hA, hδFA]

/-- Unconditional `L¹ √(log T)` secant lower bound under two omitted columns `c < e`
for ANY value `v : ℕ`. -/
theorem two_omissions_l1_log_lower {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let j (i : ℕ) := r i + C - (i + J)
    ∃ (c₁ : ℝ) (T₀ : ℕ), 0 < c₁ ∧ ∀ T : ℕ, T₀ ≤ T →
      c₁ * (Nat.log 2 T : ℝ) ≤
        (1 + (∑ i ∈ (range (10 * T)).filter U, |(j i : ℝ) - (i : ℝ) / s2|) / (T : ℝ)) ^ 2 := by
  intro J C U j
  obtain ⟨q, invJ, K_A, _K_B, _K_D, _C_e, C_S, hq, _hinvJ, hKA_nn, _hKB_nn, _hKD_nn, _hCe_nn, hCS_nn,
    hS_bd, _, _⟩ := two_omissions_bootstrap r hr c e hlt mc me
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let C_avg : ℝ := 210 * ((q : ℝ) + 72 * K_A + 21)
  have hCavg_pos : 0 < C_avg := by dsimp [C_avg]; positivity
  let c₁ : ℝ := 1 / (4800 * C_avg)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  obtain ⟨L1, hL1⟩ := pow_unbounded_of_one_lt (2000 * (C_S + 1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨L2, hL2⟩ := pow_unbounded_of_one_lt (2000 * (18 * K_A + 1)) (by norm_num : (1 : ℝ) < 2)
  let L₀ : ℕ := max 48 (max (3 * L1 + 3) (4 * L2 + 4))
  let T₀ : ℕ := 2 ^ L₀
  refine ⟨c₁, T₀, hc₁_pos, fun T hT => ?_⟩
  let L : ℕ := Nat.log 2 T
  have hL_ge : L₀ ≤ L := by
    have h2pos : 1 < (2 : ℕ) := by norm_num
    have hlog := Nat.log_mono_right (b := 2) hT
    rwa [Nat.log_pow h2pos] at hlog
  have hL48 : 48 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hT_lo : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ L₀ := Nat.pos_of_ne_zero (by positivity)
    omega)
  have hT_hi : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hT1 : 1 ≤ T := le_trans (Nat.one_le_pow L 2 (by norm_num)) hT_lo
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  let k_lo : ℕ := (2 * L) / 3 + 1
  let k_hi : ℕ := (3 * L) / 4
  have hk_le : k_lo ≤ k_hi := by dsimp [k_lo, k_hi]; omega
  have hK_dyad : (L : ℝ) / 24 ≤ ((k_hi - k_lo : ℕ) : ℝ) := by
    have hnat : L ≤ 24 * (k_hi - k_lo) := by dsimp [k_lo, k_hi]; omega
    have hR : (L : ℝ) ≤ 24 * ((k_hi - k_lo : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_hi_le_T : ∀ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ (T : ℝ) := by
    intro k hk
    have hkl : k ≤ L := by have := (mem_Ico.mp hk).2; dsimp [k_hi] at this; omega
    have h1 : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hkl
    have h2 : 2 ^ k ≤ T := h1.trans hT_lo
    exact_mod_cast h2
  let N : ℕ := max (10 * T + 1) ((Icc 1 (6 * T + 1)).sup invJ + 1)
  let Past10 := (range (10 * T)).filter U
  let Fut := ((range N).filter U) \ Past10
  let FutAct := Fut.filter (fun i => (j i : ℝ) ≤ 2 * (T : ℝ))
  let FutFar := Fut.filter (fun i => ¬ ((j i : ℝ) ≤ 2 * (T : ℝ)))
  let Act := Past10 ∪ FutAct
  have hPast_sub : Past10 ⊆ (range N).filter U :=
    filter_subset_filter U (range_mono (by dsimp [N]; omega))
  have hDisj : Disjoint Past10 FutAct :=
    disjoint_sdiff_self_right.mono_right (filter_subset _ _)
  have hAct_sub : Act ⊆ (range N).filter U :=
    union_subset hPast_sub ((filter_subset _ _).trans sdiff_subset)
  have hFutAct_card : (FutAct.card : ℝ) ≤ 18 * K_A := by
    have hN6 : max (⌊6 * (T : ℝ)⌋₊ + 1) ((Icc 1 (⌊6 * (T : ℝ)⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hfl : ⌊6 * (T : ℝ)⌋₊ = 6 * T := by
        have : (6 * (T : ℝ)) = ((6 * T : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      rw [hfl]; dsimp [N]; omega
    have hCA6 := (hS_bd (6 * (T : ℝ)) (by positivity) N hN6).1
    have hFut_sub : FutAct ⊆ (range N).filter U := (filter_subset _ _).trans sdiff_subset
    have hterm_ge : ∀ i ∈ FutAct, (2 / 5) * (T : ℝ) ≤
        tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) := by
      intro i hi
      obtain ⟨hiF, hji⟩ := mem_filter.mp hi
      obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
      have hiGe : 10 * T ≤ i := by
        by_contra hlt'
        exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
      have hiR : 10 * (T : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiGe
      have hu6 : (12 / 5) * (T : ℝ) ≤ u0 * (6 * (T : ℝ)) := by
        have hu_lo : (2 : ℝ) / 5 ≤ u0 := by unfold u0; linarith [s2_gt]
        nlinarith only [hu_lo, hT_pos]
      have hv6 : v0 * (6 * (T : ℝ)) ≤ 6 * (T : ℝ) := by nlinarith only [v0_lt_one, hT_pos]
      have htr : tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) =
          u0 * (6 * (T : ℝ)) - (j i : ℝ) :=
        tri_future_exact (by linarith only [hv6, hiR, hT_pos])
          (by linarith only [hu6, hji, hT_pos])
          (by have : v0 * (6 * (T : ℝ)) + u0 * (6 * (T : ℝ)) = 6 * (T : ℝ) := by
                linear_combination (6 * (T : ℝ)) * u0_add_v0
              linarith only [this, hiR, hT_pos, Nat.cast_nonneg (α := ℝ) (j i)])
      linarith only [htr, hu6, hji]
    have hsum_lo : (FutAct.card : ℝ) * ((2 / 5) * (T : ℝ)) ≤
        ∑ i ∈ (range N).filter U, tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) :=
      calc (FutAct.card : ℝ) * ((2 / 5) * (T : ℝ))
          = ∑ _i ∈ FutAct, ((2 / 5) * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ FutAct, tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) :=
            sum_le_sum hterm_ge
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hFut_sub (fun _ _ _ => tri_nonneg _ _)
    have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    nlinarith only [hsum_lo, hCA6, hKA_nn, hTge1, hT_pos]
  have hS_eq_Act (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) :
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
      (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
      2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
      (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
      ∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t := by
    have h1 : (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
        (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
        2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
        (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
        ∑ i ∈ (range N).filter U, S_term (i : ℝ) (j i : ℝ) t := by
      unfold S_term; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    rw [h1, ← Finset.sum_sdiff hPast_sub,
        ← sum_filter_add_sum_filter_not Fut (fun i => (j i : ℝ) ≤ 2 * (T : ℝ))]
    have hFar0 : ∑ i ∈ FutFar, S_term (i : ℝ) (j i : ℝ) t = 0 := by
      apply sum_eq_zero; intro i hi
      obtain ⟨hiF, hnot⟩ := mem_filter.mp hi
      obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
      have hiGe : 10 * T ≤ i := by
        by_contra hlt'
        exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
      exact FutFar_S_term_zero ht0 ht3 hiGe (lt_of_not_ge hnot)
    change ∑ i ∈ FutAct, S_term (i : ℝ) (j i : ℝ) t + ∑ i ∈ FutFar, S_term (i : ℝ) (j i : ℝ) t +
      ∑ i ∈ Past10, S_term (i : ℝ) (j i : ℝ) t = ∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t
    rw [hFar0, add_zero, add_comm, Finset.sum_union hDisj]
  have hS_approx_Act (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) :
      |(∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
        C_S * Real.sqrt (3 * (T : ℝ) + 1) := by
    have hfl : ⌊t⌋₊ ≤ 6 * T := by
      have : ⌊t⌋₊ ≤ ⌊((6 * T : ℕ) : ℝ)⌋₊ := Nat.floor_mono (by push_cast; linarith)
      rwa [Nat.floor_natCast] at this
    have hNok : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invJ ≤ (Icc 1 (6 * T + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N]; omega
    have hb := (hS_bd t ht0 N hNok).2.2
    rw [hS_eq_Act t ht0 ht3] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hCS_nn)
  let L1_10 : ℝ := ∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|
  have hL1_nn : 0 ≤ L1_10 := sum_nonneg (fun _ _ => abs_nonneg _)
  let E : ℝ := 1 + L1_10 / (T : ℝ)
  have hE_ge1 : 1 ≤ E := by
    have hnn : 0 ≤ L1_10 / (T : ℝ) := by positivity
    dsimp [E]; linarith
  let K_dyad : ℕ := k_hi - k_lo
  let M : ℕ := max 1 (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let δ : ℝ := (T : ℝ) / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos hT_pos hMR_pos
  have hMδ : (M : ℝ) * δ = (T : ℝ) := mul_div_cancel₀ (T : ℝ) hMR_pos.ne'
  have hδ_tiny : δ * (((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)) ≤ (T : ℝ) / 1000 := by
    have hM_ge : 1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) ≤ (M : ℝ) := by
      have h1 : _ ≤ (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ : ℝ) ≤ (M : ℝ) := by
        dsimp [M]; exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 1 _))
      linarith
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hMR_pos (by norm_num)]
    nlinarith only [hM_ge, hT_pos]
  let g (m : ℕ) : ℝ := 210 * ((∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) + (q : ℝ))
  have hg_pos : ∀ m ∈ range M, 0 < g m := fun m _ => by
    dsimp [g]
    have hnn : 0 ≤ ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) :=
      sum_nonneg (fun _ _ => S_act_nonneg _ _ _)
    linarith
  have hg_sum : δ * ∑ m ∈ range M, g m ≤ C_avg * E * (T : ℝ) := by
    have hrew : δ * ∑ m ∈ range M, g m =
        210 * ((∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
               (∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
               (T : ℝ) * (q : ℝ)) := by
      dsimp [g]
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have hswap : ∑ m ∈ range M, ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) =
          (∑ i ∈ Past10, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) := by
        rw [sum_comm, Finset.sum_union hDisj]
      rw [hswap]
      have hmul1 : δ * ((∑ i ∈ Past10, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (M : ℝ) * (q : ℝ)) =
          (∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          ((M : ℝ) * δ) * (q : ℝ) := by
        rw [mul_add, mul_add, mul_sum, mul_sum]; ring
      rw [← mul_assoc, mul_comm δ 210, mul_assoc, hmul1, hMδ]
    have hP_bd : ∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤
        20 * L1_10 + (T : ℝ) := by
      calc _ ≤ ∑ i ∈ Past10, (20 * |(j i : ℝ) - (i : ℝ) / s2| + 4 * δ) :=
            sum_le_sum (fun i _ => S_act_grid_le (i : ℝ) (j i : ℝ) (T : ℝ) δ hδ_pos M)
        _ = 20 * L1_10 + 4 * (δ * (Past10.card : ℝ)) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; dsimp [L1_10]; ring
        _ ≤ 20 * L1_10 + (T : ℝ) := by
            have h1 : (Past10.card : ℝ) ≤ ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
              have hnn : (0 : ℝ) ≤ (FutAct.card : ℝ) + L1_10 + 1 := by positivity
              have hk1 : (1 : ℝ) ≤ (K_dyad : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_dyad]
              nlinarith only [hnn, hk1, Nat.cast_nonneg (α := ℝ) Past10.card]
            have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
            linarith only [h2, hδ_tiny, hT_pos]
    have hF_bd : ∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤
        72 * K_A * (T : ℝ) := by
      have h1 : ∀ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤ 4 * (T : ℝ) := by
        intro i _
        calc δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)
            ≤ δ * ∑ _m ∈ range M, (4 : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => S_act_le_four _ _ _)) hδ_pos.le
          _ = 4 * ((M : ℝ) * δ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
          _ = 4 * (T : ℝ) := by rw [hMδ]
      calc _ ≤ ∑ _i ∈ FutAct, (4 * (T : ℝ)) := sum_le_sum h1
        _ = (FutAct.card : ℝ) * (4 * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (18 * K_A) * (4 * (T : ℝ)) := mul_le_mul_of_nonneg_right hFutAct_card (by positivity)
        _ = 72 * K_A * (T : ℝ) := by ring
    rw [hrew]
    have hET : E * (T : ℝ) = (T : ℝ) + L1_10 := by dsimp [E]; field_simp [hT_pos.ne']
    have htot : 210 * (20 * L1_10 + (T : ℝ) + 72 * K_A * (T : ℝ) + (T : ℝ) * (q : ℝ)) ≤ C_avg * ((T : ℝ) + L1_10) := by
      dsimp [C_avg]
      nlinarith only [hL1_nn, hKA_nn, hqR, hT_pos]
    rw [mul_assoc, hET]
    linarith only [hP_bd, hF_bd, htot]
  have hk_bound : ∀ k ∈ Ico k_lo k_hi,
      δ * ∑ m ∈ range M, (g m)⁻¹ ≤
        (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k) +
        (FutAct.card : ℝ) * (10 * ((2 : ℝ) ^ k + δ)) +
        (∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) +
        (∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) :=
    fun k hk => dyadic_k_step_bound Past10 FutAct hDisj j q hq C_S (T : ℝ) δ ((2 : ℝ) ^ k)
      hT_pos hδ_pos (by positivity) (hk_hi_le_T k hk) M hMδ hS_approx_Act
  have hsum_k : ((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹) ≤ 100 * (T : ℝ) * E := by
    have h1 := sum_le_sum hk_bound
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1
    have hP_nn : (0 : ℝ) ≤ (Past10.card : ℝ) := Nat.cast_nonneg _
    have hF_nn : (0 : ℝ) ≤ (FutAct.card : ℝ) := Nat.cast_nonneg _
    have hK_nn : (0 : ℝ) ≤ (K_dyad : ℝ) := Nat.cast_nonneg _
    have hklo_ge : L + L1 ≤ k_lo * 2 := by
      have hL1_le : 3 * L1 + 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
      dsimp [k_lo]; omega
    have hkhi_le : k_hi + L2 ≤ L := by
      have hL2_le : 4 * L2 + 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
      dsimp [k_hi]; omega
    have hδFA : 10 * (FutAct.card : ℝ) * (K_dyad : ℝ) * δ ≤ (T : ℝ) := by
      have h1' : (FutAct.card : ℝ) * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      linarith only [h2', hδ_tiny, hT_pos]
    obtain ⟨hterm1, hterm2⟩ := dyadic_err_terms_le T L L1 L2 k_lo k_hi C_S K_A (FutAct.card : ℝ) δ
      hCS_nn hKA_nn hF_nn hT_pos hT_lo hT_hi hL1 hL2 hFutAct_card hklo_ge hkhi_le hδFA
    obtain ⟨hp3, hp4⟩ := dyadic_past_sum_le Past10 j k_lo k_hi δ hδ_pos
    have hterm3 : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) ≤
        20 * L1_10 + (T : ℝ) := by
      have h1' : (Past10.card : ℝ) * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      have hp3' : (∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) ≤
          20 * L1_10 + 10 * (Past10.card : ℝ) * (K_dyad : ℝ) * δ := hp3
      linarith only [hp3', h2', hδ_tiny, hT_pos]
    have hterm4 : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) ≤
        80 * L1_10 + (T : ℝ) := by
      have h1' : L1_10 * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      have hp4' : (∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) ≤
          80 * L1_10 + 16 * (K_dyad : ℝ) * δ * L1_10 := hp4
      linarith only [hp4', h2', hδ_tiny, hT_pos]
    have hET : (T : ℝ) * E = (T : ℝ) + L1_10 := by dsimp [E]; field_simp [hT_pos.ne']
    have htot : (T : ℝ) + 2 * (T : ℝ) + (20 * L1_10 + (T : ℝ)) + (80 * L1_10 + (T : ℝ)) ≤ 100 * ((T : ℝ) + L1_10) := by
      linarith only [hT_pos, hL1_nn]
    rw [mul_assoc, hET]
    exact h1.trans (by linarith only [hterm1, hterm2, hterm3, hterm4, htot])
  have hcs := cauchy_schwarz_inv g hg_pos
  have hTsq : (T : ℝ) ^ 2 ≤ (δ * ∑ m ∈ range M, g m) * (δ * ∑ m ∈ range M, (g m)⁻¹) := by
    have h1 : (δ * ∑ m ∈ range M, g m) * (δ * ∑ m ∈ range M, (g m)⁻¹) =
        δ ^ 2 * ((∑ m ∈ range M, g m) * (∑ m ∈ range M, (g m)⁻¹)) := by ring
    have h2 : (T : ℝ) ^ 2 = δ ^ 2 * (M : ℝ) ^ 2 := by rw [← hMδ]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
  have hprod : ((K_dyad : ℕ) : ℝ) * (T : ℝ) ^ 2 ≤ (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) := by
    have h1 : ((K_dyad : ℕ) : ℝ) * (T : ℝ) ^ 2 ≤
        (δ * ∑ m ∈ range M, g m) * (((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹)) := by
      have hmul := mul_le_mul_of_nonneg_left hTsq (Nat.cast_nonneg (α := ℝ) K_dyad)
      linarith only [hmul]
    have h2 : (δ * ∑ m ∈ range M, g m) * (((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹)) ≤
        (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) :=
      mul_le_mul hg_sum hsum_k
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hδ_pos.le (sum_nonneg (fun m hm => inv_nonneg.mpr (hg_pos m hm).le))))
        (by positivity)
    exact h1.trans h2
  have hcancel : ((K_dyad : ℕ) : ℝ) ≤ 100 * C_avg * E ^ 2 := by
    have hT2_pos : 0 < (T : ℝ) ^ 2 := sq_pos_of_pos hT_pos
    have hrew : (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) = (100 * C_avg * E ^ 2) * (T : ℝ) ^ 2 := by ring
    rw [hrew] at hprod
    exact le_of_mul_le_mul_right hprod hT2_pos
  have hL_bd : (L : ℝ) / 24 ≤ 100 * C_avg * E ^ 2 := hK_dyad.trans hcancel
  have hfin : c₁ * (L : ℝ) ≤ E ^ 2 := by
    dsimp [c₁]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4800 * C_avg)]
    nlinarith only [hL_bd, hCavg_pos]
  exact hfin

/-- Immediate refutation corollary: if under two omitted columns `c < e` for value `v`,
the `L¹` deviation `∑_{i < 10 T, U i} |j i - i / √2|` satisfies `O(T)` along infinitely many `T`
(or for all `T ≥ T₁`), we reach a contradiction. -/
theorem two_omissions_refuted_by_linear_dev {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v)
    (B : ℝ)
    (hdev : ∀ T₁ : ℕ, ∃ T : ℕ, T₁ ≤ T ∧
      let J := (-c).toNat
      let C := c.toNat
      let U (i : ℕ) := i + J < r i + C
      let j (i : ℕ) := r i + C - (i + J)
      ∑ i ∈ (range (10 * T)).filter U, |(j i : ℝ) - (i : ℝ) / s2| ≤ B * (T : ℝ)) :
    False := by
  obtain ⟨c₁, T₀, hc₁, hlog⟩ := two_omissions_l1_log_lower r hr c e hlt mc me
  let B' := max B 0
  let L₁ : ℕ := ⌈(1 + B') ^ 2 / c₁⌉₊ + 1
  obtain ⟨T, hT, hB⟩ := hdev (max T₀ (2 ^ L₁))
  have hT_ge0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge2 : 2 ^ L₁ ≤ T := le_trans (le_max_right _ _) hT
  have hlogT := hlog T hT_ge0
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := le_trans (Nat.one_le_pow L₁ 2 (by norm_num)) hT_ge2
    exact_mod_cast this
  have hL_ge : L₁ ≤ Nat.log 2 T := by
    have h2 : 1 < (2 : ℕ) := by norm_num
    have h := Nat.log_mono_right (b := 2) hT_ge2
    rwa [Nat.log_pow h2] at h
  have hdiv : (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
      |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / s2|) / (T : ℝ) ≤ B' := by
    rw [div_le_iff₀ hT_pos]
    exact hB.trans (mul_le_mul_of_nonneg_right (le_max_left B 0) hT_pos.le)
  have hE_le : (1 + (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
      |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / s2|) / (T : ℝ)) ^ 2 ≤ (1 + B') ^ 2 := by
    have hnn : 0 ≤ 1 + (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
        |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / s2|) / (T : ℝ) := by
      have : 0 ≤ (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
          |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / s2|) / (T : ℝ) :=
        div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) hT_pos.le
      linarith
    have hle : 1 + (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
        |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / s2|) / (T : ℝ) ≤ 1 + B' := by linarith
    exact sq_le_sq' (by linarith) hle
  have hbig : (1 + B') ^ 2 < c₁ * (Nat.log 2 T : ℝ) := by
    have h1 : (1 + B') ^ 2 / c₁ < (L₁ : ℝ) := by
      have hceil := Nat.le_ceil ((1 + B') ^ 2 / c₁)
      dsimp [L₁]; push_cast; linarith
    have h2 : (L₁ : ℝ) ≤ (Nat.log 2 T : ℝ) := by exact_mod_cast hL_ge
    have h3 : (1 + B') ^ 2 / c₁ < (Nat.log 2 T : ℝ) := lt_of_lt_of_le h1 h2
    linarith [(div_lt_iff₀ hc₁).mp h3]
  linarith

end Sec_L1Log

end OMA.TriangleSlack
