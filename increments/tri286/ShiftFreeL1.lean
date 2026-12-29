import ShiftFreeLogCost

/-!
# Constant-Free Shift-Free `L¹` Harmonic Reduction for All Values `v ≥ 1`

Strengthens `ShiftFreeLogCost` by eliminating BOTH the quadratic `L²` requirement AND any fixed
numerical constant (like `1 / 20`) from `H2`:

* **Early bound (`H1`, shift-free, `a = 1`, >8× weaker than `LRC07`)**:
  `√2 * g - x(g) ≤ log g + C` on negative columns `-g`.
* **Late bound (`H2`, shift-free, ANY-constant `L¹` harmonic bound + `o(g)` worst-case)**:
  `(∃ B : ℝ, ∀ M₁, ∃ M ≥ M₁, ∑_{g ∈ Icc g₀ M} max 0 (x g - √2 g) / g ≤ B * log M)`
  AND `(∀ δ > 0, ∃ g₁, ∀ g ≥ g₁, x g ≤ (1 + δ) * √2 * g)`.

Works uniformly for EVERY `v ≥ 1`, regardless of any `O(v)` constant drift in `x_v(g) - √2 g`!
Zero `sorry`, zero `set_option`, default 200,000 heartbeats.
-/

namespace OMA.ShiftFreeL1
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open OMA.TriangleSlack
open OMA.LogCost
open OMA.ShiftFreeLogCost
open scoped Classical

section Sec_ShiftFreeL1Helpers

/-- Pointwise late-mark shift-removal `L¹` bound for `x g ≤ (1 + δ) √2 g`:
splits into small deviation (`≤ 10 √2 |c|`, quadratic `O(c² / k²)`) and large deviation
(`> 10 √2 |c|`, where `x g - √2 k ≤ (11/10)(x g - √2 g) ≤ 2 δ √2 k`, giving `≤ δ (x g - √2 g)_+ / g`). -/
lemma late_phi_l1_pointwise {k g xg : ℕ} {c : ℤ} {δ : ℝ}
    (hδ : 0 < δ)
    (hk_pos_n : 0 < k) (hg_pos_n : 0 < g)
    (habs_le : 20 * c.natAbs ≤ k) (hg_int : (g : ℤ) = (k : ℤ) - c)
    (hk_late : s2 * (k : ℝ) < (xg : ℝ))
    (hupper : (xg : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    u0 * v0 * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      δ * (max 0 ((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) +
        121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hgR : (g : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_n
  have huv_lt : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have hg_le_k : (g : ℝ) ≤ (21 / 20 : ℝ) * (k : ℝ) := by
    have h1 : 20 * (c.natAbs : ℝ) ≤ (k : ℝ) := by exact_mod_cast habs_le
    have hc_ge : -(c.natAbs : ℝ) ≤ (c : ℝ) := by
      have : -(c.natAbs : ℤ) ≤ c := by omega
      exact_mod_cast this
    linarith
  have hsq_eq : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2) := by
    field_simp [s2_pos.ne', hk_pos.ne']
    nlinarith [s2_sq]
  have hshift_eq : (xg : ℝ) - s2 * (k : ℝ) = ((xg : ℝ) - s2 * (g : ℝ)) - s2 * (c : ℝ) := by
    rw [hgR]; ring
  have hdiff_pos : 0 < (xg : ℝ) - s2 * (k : ℝ) := by linarith
  by_cases hsmall : max 0 ((xg : ℝ) - s2 * (g : ℝ)) ≤ 10 * s2 * |(c : ℝ)|
  · -- Small deviation: `0 < xg - s2 * k ≤ 11 * s2 * |c|`, hence `≤ 121 * u0 * v0 * c² / k²`!
    have hle11 : (xg : ℝ) - s2 * (k : ℝ) ≤ 11 * s2 * |(c : ℝ)| := by
      have h1 : (xg : ℝ) - s2 * (g : ℝ) ≤ max 0 ((xg : ℝ) - s2 * (g : ℝ)) := le_max_right _ _
      have h2 : -(c : ℝ) ≤ |(c : ℝ)| := neg_le_abs (c : ℝ)
      nlinarith [s2_pos]
    have hsq_le : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 242 * (c : ℝ) ^ 2 := by
      have h1 : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (11 * s2 * |(c : ℝ)|) ^ 2 := by
        have hnn : 0 ≤ 11 * s2 * |(c : ℝ)| := mul_nonneg (mul_nonneg (by norm_num) s2_pos.le) (abs_nonneg _)
        nlinarith
      have h2 : (11 * s2 * |(c : ℝ)|) ^ 2 = 242 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, s2_sq, sq_abs]; ring
      linarith
    rw [hsq_eq]
    have h1 : u0 * v0 * (((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) ≤
        121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hsq_le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2)
      have hmul := mul_le_mul_of_nonneg_left hdiv huv_nn
      have hrew : u0 * v0 * (242 * (c : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) =
          121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
      linarith
    have hnn1 : 0 ≤ δ * (max 0 ((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) := by
      have : 0 ≤ max 0 ((xg : ℝ) - s2 * (g : ℝ)) := le_max_left _ _
      positivity
    linarith
  · -- Large deviation: `10 * s2 * |c| < xg - s2 * g ≤ δ * s2 * g`!
    push Not at hsmall
    have hdg_pos : 0 < (xg : ℝ) - s2 * (g : ℝ) := by
      have hnn : 0 ≤ 10 * s2 * |(c : ℝ)| := mul_nonneg (mul_nonneg (by norm_num) s2_pos.le) (abs_nonneg _)
      by_contra! hle
      rw [max_eq_left hle] at hsmall; linarith
    have hmax_eq : max 0 ((xg : ℝ) - s2 * (g : ℝ)) = (xg : ℝ) - s2 * (g : ℝ) := max_eq_right hdg_pos.le
    rw [hmax_eq] at hsmall ⊢
    have hle_11_10 : (xg : ℝ) - s2 * (k : ℝ) ≤ (11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ)) := by
      have h2 : -(c : ℝ) ≤ |(c : ℝ)| := neg_le_abs (c : ℝ)
      nlinarith only [hshift_eq, hsmall, h2, s2_pos]
    have hdg_le_delta : (xg : ℝ) - s2 * (g : ℝ) ≤ δ * s2 * (g : ℝ) := by linarith only [hupper]
    have hdk_le_2delta : (xg : ℝ) - s2 * (k : ℝ) ≤ 2 * δ * (s2 * (k : ℝ)) := by
      have h1 : (xg : ℝ) - s2 * (k : ℝ) ≤ (11 / 10 : ℝ) * (δ * s2 * (g : ℝ)) := by
        linarith only [hle_11_10, hdg_le_delta]
      have hδs : 0 < δ * s2 := mul_pos hδ s2_pos
      have h2 : (δ * s2) * (g : ℝ) ≤ (δ * s2) * ((21 / 20 : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hg_le_k hδs.le
      have h3 : 0 < (δ * s2) * (k : ℝ) := mul_pos hδs hk_pos
      linarith only [h1, h2, h3]
    have hratio_eq : (xg : ℝ) / (s2 * (k : ℝ)) - 1 = ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) := by
      field_simp [s2_pos.ne', hk_pos.ne']
    have hratio_le : (xg : ℝ) / (s2 * (k : ℝ)) - 1 ≤ 2 * δ := by
      rw [hratio_eq, div_le_iff₀ (mul_pos s2_pos hk_pos)]
      exact hdk_le_2delta
    have hratio_nn : 0 ≤ (xg : ℝ) / (s2 * (k : ℝ)) - 1 := by
      rw [hratio_eq]; exact div_nonneg hdiff_pos.le (mul_pos s2_pos hk_pos).le
    have hsq_lin : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        (2 * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by
      have h1 : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤ (2 * δ) * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) := by
        nlinarith only [hratio_le, hratio_nn]
      rw [← hratio_eq]; exact h1
    have hstep1 : u0 * v0 * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        (1 / 2 : ℝ) * δ * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_lin huv_nn
      have hq_nn : 0 ≤ ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) :=
        div_nonneg hdiff_pos.le (mul_pos s2_pos hk_pos).le
      have h2 : u0 * v0 * (2 * δ) ≤ (1 / 2 : ℝ) * δ := by nlinarith only [huv_lt, hδ]
      have h3 : (u0 * v0 * (2 * δ)) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) ≤
          ((1 / 2 : ℝ) * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 hq_nn
      have hrew : u0 * v0 * ((2 * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)))) =
          (u0 * v0 * (2 * δ)) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by ring
      linarith only [h1, h3, hrew]
    have hstep2 : (1 / 2 : ℝ) * δ * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) ≤
        δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) := by
      have h43 : (4 / 3 : ℝ) * (g : ℝ) ≤ s2 * (k : ℝ) := by
        have h1 : (20 / 21 : ℝ) * (g : ℝ) ≤ (k : ℝ) := by linarith only [hg_le_k]
        have h2 : (7 / 5 : ℝ) * ((20 / 21 : ℝ) * (g : ℝ)) ≤ s2 * (k : ℝ) := by
          nlinarith only [s2_gt, h1, hg_pos, hk_pos]
        linarith only [h2]
      have h43_pos : 0 < (4 / 3 : ℝ) * (g : ℝ) := mul_pos (by norm_num) hg_pos
      have hnum_le : ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) ≤
          (11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) := by
        have h1 : ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) ≤
            ((xg : ℝ) - s2 * (k : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_left hdiff_pos.le h43_pos h43
        have h2 : ((xg : ℝ) - s2 * (k : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) ≤
            ((11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ))) / ((4 / 3 : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_right hle_11_10 h43_pos.le
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hnum_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ.le)
      have hrew : (1 / 2 : ℝ) * δ * (((11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ))) / ((4 / 3 : ℝ) * (g : ℝ))) =
          (33 / 80 : ℝ) * (δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ))) := by ring
      have hpos_r : 0 ≤ δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) :=
        mul_nonneg hδ.le (div_nonneg hdg_pos.le hg_pos.le)
      linarith only [hmul, hrew, hpos_r]
    have hnn2 : 0 ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have h121 : 0 ≤ 121 * (u0 * v0) * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) huv_nn) (sq_nonneg _)) (sq_nonneg _)
      have h121_eq : 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 =
          121 * (u0 * v0) * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
      linarith only [h121, h121_eq]
    linarith only [hstep1, hstep2, hnn2]

/-- Late-mark `Φ`-cost sum bounded purely by `L¹` harmonic energy `δ * ∑ (x g - √2 g)_+ / g + O(1)`. -/
lemma shift_free_late_l1_bd (U : ℕ → Prop) [DecidablePred U] (h invH x : ℕ → ℕ)
    (c : ℤ) (g₀ g₁ K_sh N : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hKsh_ge : max (max (max (g₀ + c.toNat + 2) (20 * c.natAbs + 2)) (g₁ + c.toNat + 2)) 2 ≤ K_sh)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (hinvH : ∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k)
    (hshift_id : ∀ k, K_sh ≤ k →
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g)
    (hupper : ∀ g : ℕ, g₁ ≤ g → (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ))
    (Late : Finset ℕ)
    (hL_sub : Late ⊆ (range N).filter U ∪ (Icc 1 N).image invH)
    (hL_U : ∀ i ∈ Late, U i) (hL_gt : ∀ i ∈ Late, s2 * (h i : ℝ) < (i : ℝ)) :
    (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
        121 * u0 * v0 * (c : ℝ) ^ 2 +
        δ * ∑ g ∈ Icc g₀ (N + (-c).toNat),
          max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
  have hinj_L : Set.InjOn h (Late : Set ℕ) := fun i₁ h1 i₂ h2 heq =>
    hh_inj i₁ i₂ (hL_U i₁ h1) (hL_U i₂ h2) heq
  let L_k := Late.image h
  have hLk_sub : L_k ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hAct_i := hL_sub hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i (hL_U i hi)
    have hkN : h i ≤ N := by
      rcases mem_union.mp hAct_i with hi1 | hi2
      · have hiN : (i : ℝ) < (N : ℝ) := by exact_mod_cast mem_range.mp (mem_filter.mp hi1).1
        have : (h i : ℝ) < (N : ℝ) := by nlinarith [s2_gt, hgt, hiN]
        exact_mod_cast this.le
      · obtain ⟨k', hk', heq⟩ := mem_image.mp hi2
        have : h i = k' := by rw [← heq]; exact (hinvH k' (mem_Icc.mp hk').1).2
        rw [this]; exact (mem_Icc.mp hk').2
    exact mem_Icc.mpr ⟨hk1, hkN⟩
  have hrew_L : (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    rw [sum_image hinj_L]
    apply sum_le_sum; intro i hi
    have hUi := hL_U i hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hk_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast hk1
    rw [hinv_eq i hUi]
    split_ifs with hi1
    · let z := min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))
      have hz_ge1 : 1 ≤ z := by
        dsimp [z]; rw [one_le_div (mul_pos s2_pos hk_pos)]
        exact le_min hgt.le (le_max_right _ _)
      have hz_le : z ≤ (i : ℝ) / (s2 * (h i : ℝ)) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (mul_pos s2_pos hk_pos).le
      have hq := Phi_le_quad (show 0 < z by linarith)
      have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
      have hdiv_le : u0 * v0 * (z - 1) ^ 2 / z ≤ u0 * v0 * (z - 1) ^ 2 := by
        rw [div_le_iff₀ (show 0 < z by linarith)]
        have hprod_nn : 0 ≤ u0 * v0 * (z - 1) ^ 2 := mul_nonneg huv_nn (sq_nonneg _)
        have h1 := mul_le_mul_of_nonneg_left hz_ge1 hprod_nn
        linarith only [h1]
      have hsq_le : (z - 1) ^ 2 ≤ ((i : ℝ) / (s2 * (h i : ℝ)) - 1) ^ 2 := by
        nlinarith [hz_ge1, hz_le]
      exact hq.trans (hdiv_le.trans (mul_le_mul_of_nonneg_left hsq_le huv_nn))
    · have := u0_pos; have := v0_pos; positivity
  have hsplit_Lk : ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      (∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
      (∑ k ∈ L_k.filter (fun k => ¬ (k ≤ K_sh)), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) :=
    (sum_filter_add_sum_filter_not L_k (fun k => k ≤ K_sh) _).symm
  have hL1 : ∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      ∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).1, (mem_filter.mp hk).2⟩
    · intro k _ _; have := u0_pos; have := v0_pos; positivity
  let L_big := L_k.filter (fun k => ¬ (k ≤ K_sh))
  have hL2_sub : L_big ⊆ Icc K_sh N := by
    intro k hk
    exact mem_Icc.mpr ⟨by have := (mem_filter.mp hk).2; omega, (mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).2⟩
  let shiftG (k : ℕ) : ℕ := ((k : ℤ) - c).toNat
  have hL2_term (k : ℕ) (hk : k ∈ L_big) :
      u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ)) +
          121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hk_ge : K_sh ≤ k := (mem_Icc.mp (hL2_sub hk)).1
    have hk_late : s2 * (k : ℝ) < (invH k : ℝ) := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp hk).1
      rw [hinv_eq i (hL_U i hi)]
      exact hL_gt i hi
    obtain ⟨_, hg2, hg1, hg_int, hinv_x⟩ := hshift_id k hk_ge
    rw [hinv_x] at hk_late ⊢
    have hk_pos_n : 0 < k := by
      have h2 : 2 ≤ K_sh := le_trans (le_max_right _ _) hKsh_ge
      omega
    have h20 : 20 * c.natAbs ≤ k := by
      have h1 : 20 * c.natAbs + 2 ≤ K_sh :=
        le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hKsh_ge
      omega
    exact late_phi_l1_pointwise hδ hk_pos_n (by dsimp [shiftG]; omega) h20 hg_int hk_late (hupper _ hg1)
  have hL2_sum := sum_le_sum hL2_term
  rw [sum_add_distrib] at hL2_sum
  have hinj_G : Set.InjOn shiftG (L_big : Set ℕ) := by
    intro k₁ h1 k₂ h2 heq
    have h1' := (hshift_id k₁ (mem_Icc.mp (hL2_sub h1)).1).2.2.2.1
    have h2' := (hshift_id k₂ (mem_Icc.mp (hL2_sub h2)).1).2.2.2.1
    dsimp [shiftG] at heq; omega
  have hG_sub : L_big.image shiftG ⊆ Icc g₀ (N + (-c).toNat) := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
    have hk_Icc := hL2_sub hk
    have hsh := hshift_id k (mem_Icc.mp hk_Icc).1
    have hkN : k ≤ N := (mem_Icc.mp hk_Icc).2
    refine mem_Icc.mpr ⟨hsh.1, ?_⟩
    dsimp [shiftG]; omega
  have hG_bd : (∑ k ∈ L_big, δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ))) ≤
      δ * ∑ g ∈ Icc g₀ (N + (-c).toNat), max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    have h1 : (∑ k ∈ L_big, δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ))) =
        δ * ∑ g ∈ L_big.image shiftG, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
      rw [sum_image hinj_G, mul_sum]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact sum_le_sum_of_subset_of_nonneg hG_sub (fun g _ _ => div_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
  have hErr_sub : L_big ⊆ Icc 2 N := by
    intro k hk
    have hk_Icc := hL2_sub hk
    have h2 : 2 ≤ K_sh := le_trans (le_max_right _ _) hKsh_ge
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hk_Icc).1; omega, (mem_Icc.mp hk_Icc).2⟩
  have hErr_bd : (∑ k ∈ L_big, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 := by
    have huv_nn : 0 ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 := by
      have := u0_pos; have := v0_pos; positivity
    have hsub : (∑ k ∈ L_big, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
        ∑ k ∈ Icc 2 N, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hErr_sub (fun k _ _ => by positivity)
    have hfac : ∑ k ∈ Icc 2 N, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 =
        (121 * u0 * v0 * (c : ℝ) ^ 2) * ∑ k ∈ Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hsq1 := sum_inv_sq_le N
    have hpos : (0 : ℝ) ≤ 1 / ((max 1 N : ℕ) : ℝ) := by positivity
    nlinarith [hsub, hfac, hsq1, hpos, huv_nn]
  linarith [hrew_L, hsplit_Lk, hL1, hL2_sum, hG_bd, hErr_bd]

end Sec_ShiftFreeL1Helpers

section Sec_ShiftFreeL1Main

/-- Constant-free shift-free `L¹` refutation theorem:
Under a least omitted column `c` for value `v`, negative-column positions `x g = n - g`
(`V (x g + g) (-g) = v`, `g ≥ g₀`) CANNOT simultaneously satisfy:
1. the one-sided logarithmic early bound `√2 g - x g ≤ log g + C_e`,
2. an `L¹` harmonic late bound `∑_{g ∈ Icc g₀ M} max 0 (x g - √2 g) / g ≤ B * log M`
   along arbitrarily large `M` for ANY constant `B : ℝ` (no fixed threshold!), AND
3. asymptotic upper slope `∀ δ > 0, ∃ g₁, ∀ g ≥ g₁, x g ≤ (1 + δ) * √2 * g`! -/
theorem least_omission_shift_free_l1_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e)
    (B_raw : ℝ)
    (hlate_l1 : ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) ≤
        B_raw * Real.log (M : ℝ))
    (hupper_all : ∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
      (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    False := by
  let B : ℝ := max B_raw 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_ge_raw : B_raw ≤ B := le_max_left _ _
  let δ : ℝ := 1 / (500 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g₁, hupper⟩ := hupper_all δ hδ
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  obtain ⟨invH, K, H₀, hinvH, hlog⟩ := least_omission_log_cost r hr c mc hleft
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  let K_sh : ℕ := max (max (max (g₀ + C + 2) (20 * c.natAbs + 2)) (g₁ + C + 2)) 2
  have hshift_id (k : ℕ) (hk : K_sh ≤ k) :
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g := by
    intro g
    have hk_ge1 : 1 ≤ k := by dsimp [K_sh] at hk; omega
    have hg_int : (g : ℤ) = (k : ℤ) - c := by dsimp [g, K_sh, C] at hk ⊢; omega
    have hg0 : g₀ ≤ g := by dsimp [K_sh, C] at hk; omega
    have hg2 : 2 ≤ g := by dsimp [K_sh, C] at hk; omega
    have hg1 : g₁ ≤ g := by dsimp [K_sh, C] at hk; omega
    have hV_eq := hx g hg0
    let n := x g + g
    have hi_le : x g ≤ 2 * n := by dsimp [n]; omega
    have ha_eq : a (n * n + x g) = v := by
      unfold V at hV_eq
      have heq_int : (n : ℤ) ^ 2 + (n : ℤ) + -(g : ℤ) = ((n * n + x g : ℕ) : ℤ) := by
        dsimp [n]; ring
      rw [heq_int, Int.toNat_natCast] at hV_eq
      exact hV_eq
    have hrx : r (x g) = n :=
      actual_left_injective (hr (x g)).1 hi_le ((hr (x g)).2.trans ha_eq.symm)
    have hUx : U (x g) := by dsimp [U, J, C]; omega
    have hhx : h (x g) = k := by dsimp [h, J, C]; omega
    have hinv_x : invH k = x g :=
      hh_inj _ _ (hinvH k hk_ge1).1 hUx ((hinvH k hk_ge1).2.trans hhx.symm)
    exact ⟨hg0, hg2, hg1, hg_int, hinv_x⟩
  let C₁ : ℝ := max (C_e + 1 + s2 * (c.natAbs : ℝ)) (s2 * (K_sh : ℝ))
  have hC₁_nn : 0 ≤ C₁ := le_trans (mul_nonneg s2_pos.le (Nat.cast_nonneg K_sh)) (le_max_right _ _)
  have hearly_k (k : ℕ) (hk : 1 ≤ k) :
      s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁ := by
    by_cases hbig : K_sh ≤ k
    · obtain ⟨hg0, hg2, _, hg_int, hinv_x⟩ := hshift_id k hbig
      have he := hearly ((k : ℤ) - c).toNat hg0 hg2
      rw [← hinv_x] at he
      have hgR : (((((k : ℤ) - c).toNat : ℕ) : ℝ)) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
      have hc_le : (c : ℝ) ≤ (c.natAbs : ℝ) := by
        have h1 : (c : ℝ) ≤ ((c.natAbs : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        simpa using h1
      have hg_le2k : ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : ((k : ℤ) - c).toNat ≤ 2 * k := by dsimp [K_sh] at hbig; omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hg_pos : (0 : ℝ) < ((((k : ℤ) - c).toNat : ℕ) : ℝ) := by exact_mod_cast (show 0 < ((k : ℤ) - c).toNat by omega)
      have hlog_le : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (k : ℝ) + 1 := by
        have h1 : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
          Real.log_le_log hg_pos hg_le2k
        rw [Real.log_mul (by norm_num) hk_pos.ne'] at h1
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      have hC_le : C_e + 1 + s2 * (c.natAbs : ℝ) ≤ C₁ := le_max_left _ _
      rw [hgR] at he hlog_le
      nlinarith [s2_pos]
    · have hk_lt : (k : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (show k ≤ K_sh by omega)
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      have hinv_nn : (0 : ℝ) ≤ (invH k : ℝ) := Nat.cast_nonneg _
      have hC_le : s2 * (K_sh : ℝ) ≤ C₁ := le_max_right _ _
      nlinarith [s2_pos]
  let N_cnt : ℕ := max (Nat.ceil C₁ + 2) 2
  let K_e : ℕ := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
  let K_early_tot : ℝ := (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) + 24 + C₁ ^ 2
  let K_late_err : ℝ := (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) + 121 * u0 * v0 * (c : ℝ) ^ 2
  let K_tot : ℝ := (muLog / s2) * (C₁ + 2) + K_early_tot + K_late_err + K + 1 / 500
  let M_cut : ℕ := max (max (max (H₀ + J + 2) (N_cnt + J + 2)) (2 * J + 4))
    (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + J + 2)
  obtain ⟨M, hM, hl1⟩ := hlate_l1 M_cut
  let N : ℕ := M - J
  have hN_ge_H0 : H₀ ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
  have hN_ge_cnt : N_cnt ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
  have hNJ_eq : N + J = M := by dsimp [N, M_cut] at hM ⊢; omega
  have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by
    have : M ≤ 2 * N := by dsimp [N, M_cut] at hM ⊢; omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N, M_cut] at hM ⊢; omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by dsimp [M_cut] at hM; omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by dsimp [N, M_cut] at hM ⊢; omega))
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hM_pos hM_le_2N
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hN_big : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by
      have : Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + 2 ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
      exact_mod_cast this
    linarith
  have hlogN_gt : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_big
    rwa [Real.log_exp] at this
  have hcnt := shift_free_early_cnt U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N hN_ge_cnt
  have hA_nn : 0 ≤ Real.log (N : ℝ) + C₁ + 2 := by linarith
  have hmain := hlog N (Real.log (N : ℝ) + C₁ + 2) hN_ge_H0 hA_nn hcnt
  let Active := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with hi1 | hi2
    · exact (mem_filter.mp hi1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let Early := Active.filter (fun i : ℕ => (i : ℝ) ≤ s2 * (h i : ℝ))
  let Late := Active.filter (fun i : ℕ => ¬ ((i : ℝ) ≤ s2 * (h i : ℝ)))
  have hpart : Active = Early ∪ Late := by
    ext i; simp only [Early, Late, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Early Late := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hEarly_bd := shift_free_early_phi_bd U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N Early
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hLate_bd := shift_free_late_l1_bd U h invH x c g₀ g₁ K_sh N δ hδ le_rfl
    hh_pos hh_inj hinv_eq hinvH hshift_id hupper Late (filter_subset _ _)
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => not_le.mp (mem_filter.mp hi).2)
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_early_tot + K_late_err +
        δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    rw [hpart, sum_union hdisj]
    have hNJ' : N + (-c).toNat = M := hNJ_eq
    rw [hNJ'] at hLate_bd
    dsimp [K_early_tot, K_late_err, K_e]
    linarith [hEarly_bd, hLate_bd]
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by dsimp [M_cut] at hM; omega))
  have hl1_B : δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
      (1 / 500 : ℝ) * (Real.log (N : ℝ) + 1) := by
    have h1 : B_raw * Real.log (M : ℝ) ≤ B * Real.log (M : ℝ) :=
      mul_le_mul_of_nonneg_right hB_ge_raw hlogM_nn
    have h2 : δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
        δ * (B * Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (hl1.trans h1) hδ.le
    have hδB : δ * B = 1 / 500 := by
      dsimp [δ]; field_simp [(show (0 : ℝ) < B by linarith).ne']
    have h3 : δ * (B * Real.log (M : ℝ)) = (1 / 500 : ℝ) * Real.log (M : ℝ) := by
      rw [← mul_assoc, hδB]
    linarith [h2, h3, hlogM_le]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  have _ := hCe_nn
  dsimp [K_tot] at hlogN_gt hK_le ⊢
  linarith [hmain, hphi_tot, hl1_B, hmu_log, hlogN_gt, hK_le, abs_nonneg K_tot]

end Sec_ShiftFreeL1Main

end OMA.ShiftFreeL1
