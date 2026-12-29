import OMAReductions.R_oeis_a286297_R1_H2_R1

/-!
# Centered quadratic-discrepancy identity, Diaconis-Graham footrule bound,
and exact discrete cubic count-discrepancy bridge

Completely elementary (`Finset.sum` algebra, zero measure theory, zero `set_option`).
-/

namespace OMA.NoTwoOnes
open Finset
open scoped Classical

section Sec_QuadIdentity

/-- Kernel `M(t, d) = t - (t - d)_+ - (t - 2d)_+`. -/
def M_ker (t d : ℝ) : ℝ := t - max 0 (t - d) - max 0 (t - 2 * d)

lemma M_ker_mono_d (t d₁ d₂ : ℝ) (h : d₁ ≤ d₂) : M_ker t d₁ ≤ M_ker t d₂ := by
  unfold M_ker
  have h1 : max 0 (t - d₂) ≤ max 0 (t - d₁) := max_le_max_left 0 (by linarith)
  have h2 : max 0 (t - 2 * d₂) ≤ max 0 (t - 2 * d₁) := max_le_max_left 0 (by linarith)
  linarith

/-- Sorted quadratic discrepancy `W_p(y) = (1/p) ∑_i (y_(i) - p(i + 1/2))²`,
expressed via its permutation-invariant pairwise formula. -/
noncomputable def W_discr {N : ℕ} (p : ℝ) (y : Fin N → ℝ) : ℝ :=
  (1 / p) * (∑ i : Fin N, (y i) ^ 2) - (N : ℝ) * (∑ i : Fin N, y i)
    - (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |y b - y a|)
    + p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2

/-- For any monotone `u : Fin N → ℝ`, `∑_a ∑_b |u b - u a| = 2 ∑_i (2 i - (N - 1)) u i`. -/
lemma sum_abs_sub_monotone {N : ℕ} (u : Fin N → ℝ) (hu : Monotone u) :
    ∑ a : Fin N, ∑ b : Fin N, |u b - u a| =
      2 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i := by
  have h1 (a b : Fin N) : |u b - u a| =
      (if a < b then u b - u a else 0) + (if b < a then u a - u b else 0) := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [if_pos hlt, if_neg (not_lt_of_gt hlt), add_zero, abs_of_nonneg (sub_nonneg.mpr (hu hlt.le))]
    · simp
    · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, zero_add, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hu hgt.le))]
  have h2 : ∑ a : Fin N, ∑ b : Fin N, |u b - u a| =
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u b - u a else 0) +
      (∑ a : Fin N, ∑ b : Fin N, if b < a then u a - u b else 0) := by
    simp_rw [h1, sum_add_distrib]
  have hsym : (∑ a : Fin N, ∑ b : Fin N, if b < a then u a - u b else 0) =
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u b - u a else 0) := by
    rw [sum_comm]
  rw [h2, hsym, ← two_mul]
  congr 1
  have hsplit : ∑ a : Fin N, ∑ b : Fin N, (if a < b then u b - u a else 0) =
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u b else 0) -
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u a else 0) := by
    simp_rw [← sum_sub_distrib]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    split_ifs <;> ring
  rw [hsplit]
  have hfirst : ∑ a : Fin N, ∑ b : Fin N, (if a < b then u b else 0) =
      ∑ i : Fin N, (i : ℝ) * u i := by
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun a : Fin N => a < b)).card = b.val := by
      have hbij : (univ.filter (fun a : Fin N => a < b)).image Fin.val = range b.val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hk; exact ⟨⟨k, lt_trans hk b.isLt⟩, hk, rfl⟩
      rw [← card_range b.val, ← hbij, card_image_of_injective _ Fin.val_injective]
    rw [hcard]
  have hsecond : ∑ a : Fin N, ∑ b : Fin N, (if a < b then u a else 0) =
      ∑ i : Fin N, ((N : ℝ) - 1 - (i : ℝ)) * u i := by
    apply sum_congr rfl; intro a _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun b : Fin N => a < b)).card = N - 1 - a.val := by
      have hbij : (univ.filter (fun b : Fin N => a < b)).image Fin.val = Ioo a.val N := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ioo]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact ⟨hb, b.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
      rw [← card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioo]; omega
    rw [hcard]
    have ha_le : a.val + 1 ≤ N := a.isLt
    have hcast : ((N - 1 - a.val : ℕ) : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
      have h1 : (N - 1 - a.val) + 1 + a.val = N := by omega
      have h1R : ((N - 1 - a.val : ℕ) : ℝ) + 1 + (a.val : ℝ) = (N : ℝ) := by exact_mod_cast h1
      linarith
    rw [hcast]
  rw [hfirst, hsecond, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; ring

/-- Exact identity between `W_discr p y` and the sorted squared sum `(1/p) ∑ (y (σ i) - p (i + 1/2))²`
for ANY sorting permutation `σ : Equiv.Perm (Fin N)` with `Monotone (y ∘ σ)`. -/
lemma W_discr_eq_sorted {N : ℕ} (p : ℝ) (hp : p ≠ 0) (y : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (hσ : Monotone (y ∘ σ)) :
    W_discr p y = (1 / p) * ∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 := by
  let u : Fin N → ℝ := y ∘ σ
  have hsq : ∑ i : Fin N, (y i) ^ 2 = ∑ i : Fin N, (u i) ^ 2 :=
    (Equiv.sum_comp σ (fun i => (y i) ^ 2)).symm
  have hlin : ∑ i : Fin N, y i = ∑ i : Fin N, u i :=
    (Equiv.sum_comp σ y).symm
  have habs : ∑ a : Fin N, ∑ b : Fin N, |y b - y a| =
      ∑ a : Fin N, ∑ b : Fin N, |u b - u a| := by
    rw [← Equiv.sum_comp σ (fun a => ∑ b : Fin N, |y b - y a|)]
    apply sum_congr rfl; intro a _
    exact (Equiv.sum_comp σ (fun b => |y b - y (σ a)|)).symm
  have hmono := sum_abs_sub_monotone u hσ
  have hexp : ∑ i : Fin N, (u i - p * ((i : ℝ) + 1 / 2)) ^ 2 =
      (∑ i : Fin N, (u i) ^ 2) - 2 * p * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i) +
      p ^ 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) := by
    have : ∀ i : Fin N, (u i - p * ((i : ℝ) + 1 / 2)) ^ 2 =
        (u i) ^ 2 - 2 * p * (((i : ℝ) + 1 / 2) * u i) + p ^ 2 * ((i : ℝ) + 1 / 2) ^ 2 := by
      intro i; ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hcross : (N : ℝ) * (∑ i : Fin N, u i) + ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i =
      2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro i _; ring
  unfold W_discr
  rw [hsq, hlin, habs, hmono]
  change (1 / p) * (∑ i : Fin N, (u i) ^ 2) - (N : ℝ) * (∑ i : Fin N, u i) -
        (1 / 2) * (2 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i) +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 =
      (1 / p) * ∑ i : Fin N, (u i - p * ((i : ℝ) + 1 / 2)) ^ 2
  rw [hexp]
  have hp_inv : (1 / p) * p = 1 := by field_simp
  have hp_inv2 : (1 / p) * p ^ 2 = p := by field_simp
  calc (1 / p) * (∑ i : Fin N, (u i) ^ 2) - (N : ℝ) * (∑ i : Fin N, u i) -
        (1 / 2) * (2 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i) +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2
      = (1 / p) * (∑ i : Fin N, (u i) ^ 2) -
        ((N : ℝ) * (∑ i : Fin N, u i) + ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i) +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 := by ring
    _ = (1 / p) * (∑ i : Fin N, (u i) ^ 2) - 2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 := by rw [hcross]
    _ = (1 / p) * ((∑ i : Fin N, (u i) ^ 2) - 2 * p * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i) +
        p ^ 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2)) := by field_simp

lemma W_discr_nonneg {N : ℕ} (p : ℝ) (hp : 0 < p) (y : Fin N → ℝ) :
    0 ≤ W_discr p y := by
  rw [W_discr_eq_sorted p hp.ne' y (Tuple.sort y) (Tuple.monotone_sort y)]
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))

lemma W_discr_shift_ge {N : ℕ} (p c δ : ℝ) (hp : 0 < p) (hδ : 0 < δ) (y : Fin N → ℝ) :
    (1 - δ) * W_discr p y - (c ^ 2 / (p * δ)) * (N : ℝ) ≤ W_discr p (fun i => y i + c) := by
  let σ := Tuple.sort y
  have hσ : Monotone (y ∘ σ) := Tuple.monotone_sort y
  have hσc : Monotone ((fun i => y i + c) ∘ σ) := by
    intro a b hab
    have h1 : y (σ a) ≤ y (σ b) := hσ hab
    dsimp; linarith
  rw [W_discr_eq_sorted p hp.ne' y σ hσ, W_discr_eq_sorted p hp.ne' (fun i => y i + c) σ hσc]
  have hpt (i : Fin N) :
      (1 - δ) * (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 - c ^ 2 / δ ≤
        (y (σ i) + c - p * ((i : ℝ) + 1 / 2)) ^ 2 := by
    let u := y (σ i) - p * ((i : ℝ) + 1 / 2)
    have hsq : 0 ≤ (δ * u + c) ^ 2 / δ + c ^ 2 := by positivity
    have hδne : δ ≠ 0 := hδ.ne'
    have hid : (u + c) ^ 2 - ((1 - δ) * u ^ 2 - c ^ 2 / δ) = (δ * u + c) ^ 2 / δ + c ^ 2 := by
      field_simp; ring
    have heq : y (σ i) + c - p * ((i : ℝ) + 1 / 2) = u + c := by dsimp [u]; ring
    change (1 - δ) * u ^ 2 - c ^ 2 / δ ≤ (y (σ i) + c - p * ((i : ℝ) + 1 / 2)) ^ 2
    rw [heq]; linarith
  have hsum : ∑ i : Fin N, ((1 - δ) * (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 - c ^ 2 / δ) ≤
      ∑ i : Fin N, (y (σ i) + c - p * ((i : ℝ) + 1 / 2)) ^ 2 :=
    sum_le_sum (fun i _ => hpt i)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / p by positivity)
  have hpne : p ≠ 0 := hp.ne'
  have hδne : δ ≠ 0 := hδ.ne'
  have hrew : (1 / p) * ((1 - δ) * ∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 -
      (N : ℝ) * (c ^ 2 / δ)) =
      (1 - δ) * ((1 / p) * ∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2) -
      (c ^ 2 / (p * δ)) * (N : ℝ) := by
    generalize (∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2) = S
    field_simp
  linarith

/-- Helper: `∑_{a, b : Fin N} (x b - x a) * sgn(R b - R a) = 2 ∑_i x i * (2 R i - (N - 1))`. -/
lemma sum_sgn_perm {N : ℕ} (x : Fin N → ℝ) (R : Equiv.Perm (Fin N)) :
    ∑ a : Fin N, ∑ b : Fin N, (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0) =
      2 * ∑ i : Fin N, x i * (2 * (R i : ℝ) - ((N : ℝ) - 1)) := by
  let sgn (a b : Fin N) : ℝ := if R a < R b then 1 else if R b < R a then -1 else 0
  have hsgn_anti (a b : Fin N) : sgn b a = - sgn a b := by
    dsimp [sgn]
    rcases lt_trichotomy (R a) (R b) with h | h | h
    · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h]
    · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
    · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
  have hsgn_sum (b : Fin N) : ∑ a : Fin N, sgn a b = 2 * (R b : ℝ) - ((N : ℝ) - 1) := by
    have hrew : ∑ a : Fin N, sgn a b =
        ((univ.filter (fun a : Fin N => R a < R b)).card : ℝ) -
        ((univ.filter (fun a : Fin N => R b < R a)).card : ℝ) := by
      have hpt (a : Fin N) : sgn a b =
          (if R a < R b then (1 : ℝ) else 0) - (if R b < R a then (1 : ℝ) else 0) := by
        dsimp [sgn]; rcases lt_trichotomy (R a) (R b) with h | h | h
        · rw [if_pos h, if_pos h, if_neg (not_lt_of_gt h)]; ring
        · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
        · rw [if_neg (not_lt_of_gt h), if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
      simp_rw [hpt, sum_sub_distrib, sum_boole]
    have hc1 : (univ.filter (fun a : Fin N => R a < R b)).card = (R b).val := by
      have hbij : (univ.filter (fun a : Fin N => R a < R b)).image (fun a => (R a).val) = range (R b).val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hk; refine ⟨R.symm ⟨k, lt_trans hk (R b).isLt⟩, ?_, ?_⟩
          · simp [Fin.lt_def, hk]
          · simp
      have hinj : Function.Injective (fun a : Fin N => (R a).val) :=
        Fin.val_injective.comp R.injective
      rw [← card_range (R b).val, ← hbij, card_image_of_injective _ hinj]
    have hc2 : (univ.filter (fun a : Fin N => R b < R a)).card = N - 1 - (R b).val := by
      have hbij : (univ.filter (fun a : Fin N => R b < R a)).image (fun a => (R a).val) = Ioo (R b).val N := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ioo]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨ha, (R a).isLt⟩
        · rintro ⟨h1, h2⟩; refine ⟨R.symm ⟨k, h2⟩, ?_, ?_⟩
          · simp [Fin.lt_def, h1]
          · simp
      have hinj : Function.Injective (fun a : Fin N => (R a).val) :=
        Fin.val_injective.comp R.injective
      rw [← card_image_of_injective _ hinj, hbij, Nat.card_Ioo]; omega
    rw [hrew, hc1, hc2]
    have hlt : (R b).val + 1 ≤ N := (R b).isLt
    have h1 : (N - 1 - (R b).val) + 1 + (R b).val = N := by omega
    have h1R : ((N - 1 - (R b).val : ℕ) : ℝ) + 1 + ((R b).val : ℝ) = (N : ℝ) := by exact_mod_cast h1
    linarith
  have hsplit : ∑ a : Fin N, ∑ b : Fin N, (x b - x a) * sgn a b =
      (∑ a : Fin N, ∑ b : Fin N, x b * sgn a b) - (∑ a : Fin N, ∑ b : Fin N, x a * sgn a b) := by
    simp_rw [sub_mul, sum_sub_distrib]
  rw [hsplit]
  have h1 : ∑ a : Fin N, ∑ b : Fin N, x b * sgn a b =
      ∑ b : Fin N, x b * (2 * (R b : ℝ) - ((N : ℝ) - 1)) := by
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    rw [← mul_sum, hsgn_sum]
  have h2 : ∑ a : Fin N, ∑ b : Fin N, x a * sgn a b =
      - ∑ a : Fin N, x a * (2 * (R a : ℝ) - ((N : ℝ) - 1)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro a _
    have h3 : ∑ b : Fin N, x a * sgn a b = - (x a * ∑ b : Fin N, sgn b a) := by
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl; intro b _
      rw [hsgn_anti]; ring
    rw [h3, hsgn_sum]
  rw [h1, h2]; ring

/-- Helper: `6 ∑ (i + 1/2)² - 3 N ∑ (i + 1/2) = (3/2) ∑_a ∑_b |R b - R a|`. -/
lemma sum_abs_perm_id {N : ℕ} (R : Equiv.Perm (Fin N)) :
    6 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) - 3 * (N : ℝ) * (∑ i : Fin N, ((i : ℝ) + 1 / 2)) =
      (3 / 2) * ∑ a : Fin N, ∑ b : Fin N, |(R b : ℝ) - (R a : ℝ)| := by
  have habs : ∑ a : Fin N, ∑ b : Fin N, |(R b : ℝ) - (R a : ℝ)| =
      ∑ a : Fin N, ∑ b : Fin N, |(b : ℝ) - (a : ℝ)| := by
    rw [← Equiv.sum_comp R (fun a : Fin N => ∑ b : Fin N, |(b : ℝ) - (a : ℝ)|)]
    apply sum_congr rfl; intro a _
    exact (Equiv.sum_comp R (fun b : Fin N => |(b : ℝ) - (R a : ℝ)|))
  rw [habs, sum_abs_sub_monotone (fun i : Fin N => (i : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)]
  have hsum_lin : ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) = 0 := by
    have h1 : ∑ i : Fin N, ((N : ℝ) - 1 - (i : ℝ)) = ∑ i : Fin N, (i : ℝ) := by
      rw [← Equiv.sum_comp (Fin.revPerm (n := N)) (fun i : Fin N => (i : ℝ))]
      apply sum_congr rfl; intro i _
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hlt : i.val + 1 ≤ N := i.isLt
      have h : (N - (i.val + 1)) + 1 + i.val = N := by omega
      have hR : ((N - (i.val + 1) : ℕ) : ℝ) + 1 + (i.val : ℝ) = (N : ℝ) := by exact_mod_cast h
      linarith
    have h2 : ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) =
        (∑ i : Fin N, (i : ℝ)) - ∑ i : Fin N, ((N : ℝ) - 1 - (i : ℝ)) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    linarith
  have h3 : ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * (i : ℝ) =
      ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * ((i : ℝ) + 1 / 2) := by
    have : ∀ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * ((i : ℝ) + 1 / 2) =
        (2 * (i : ℝ) - ((N : ℝ) - 1)) * (i : ℝ) + (1 / 2) * (2 * (i : ℝ) - ((N : ℝ) - 1)) := by
      intro i; ring
    simp_rw [this, sum_add_distrib, ← mul_sum, hsum_lin]; ring
  rw [h3]
  have h4 : 6 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) - 3 * (N : ℝ) * (∑ i : Fin N, ((i : ℝ) + 1 / 2)) =
      3 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * ((i : ℝ) + 1 / 2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _; ring
  linarith

/-- Exact centered quadratic-discrepancy identity (`#2888589`):
for ANY strictly increasing `x : Fin N → ℝ` and permutation `R : Equiv.Perm (Fin N)`,
setting `s = √2` and `ρ i = R i + 1/2`,
`W_{s+1}(x + ρ) + W_{s+2}(x + 2 ρ) - W_s(x) = 2 ∑_{a < b, R b < R a} M_ker (x b - x a) (R a - R b)`. -/
theorem W_centered_identity {N : ℕ} (x : Fin N → ℝ) (hx : StrictMono x) (R : Equiv.Perm (Fin N)) :
    let s := Real.sqrt 2
    let ρ : Fin N → ℝ := fun i => (R i : ℝ) + 1 / 2
    W_discr (s + 1) (fun i => x i + ρ i) + W_discr (s + 2) (fun i => x i + 2 * ρ i) - W_discr s x =
      2 * ∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R b < R a then M_ker (x b - x a) ((R a : ℝ) - (R b : ℝ)) else 0 := by
  intro s ρ
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hc_x2 : 1 / (s + 1) + 1 / (s + 2) - 1 / s = 0 := by
    have h1 : s + 1 ≠ 0 := by linarith
    have h2 : s + 2 ≠ 0 := by linarith
    have h3 : s ≠ 0 := hs_pos.ne'
    field_simp; nlinarith [hs2]
  have hc_xr : 2 / (s + 1) + 4 / (s + 2) = 2 := by
    have h1 : s + 1 ≠ 0 := by linarith
    have h2 : s + 2 ≠ 0 := by linarith
    field_simp; nlinarith [hs2]
  have hc_r2 : 1 / (s + 1) + 4 / (s + 2) + (s + 1) + (s + 2) - s = 6 := by
    have h1 : s + 1 ≠ 0 := by linarith
    have h2 : s + 2 ≠ 0 := by linarith
    field_simp; nlinarith [hs2]
  have hρ_sum : ∑ i : Fin N, ρ i = ∑ i : Fin N, ((i : ℝ) + 1 / 2) :=
    Equiv.sum_comp R (fun i : Fin N => (i : ℝ) + 1 / 2)
  have hρ_sq : ∑ i : Fin N, (ρ i) ^ 2 = ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 :=
    Equiv.sum_comp R (fun i : Fin N => ((i : ℝ) + 1 / 2) ^ 2)
  -- Expand the three `W_discr` terms
  have hpoly :
      (1 / (s + 1)) * (∑ i : Fin N, (x i + ρ i) ^ 2) +
      (1 / (s + 2)) * (∑ i : Fin N, (x i + 2 * ρ i) ^ 2) -
      (1 / s) * (∑ i : Fin N, (x i) ^ 2) -
      (N : ℝ) * (∑ i : Fin N, (x i + ρ i)) -
      (N : ℝ) * (∑ i : Fin N, (x i + 2 * ρ i)) +
      (N : ℝ) * (∑ i : Fin N, x i) +
      ((s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) =
      (1 / 2) * (∑ a : Fin N, ∑ b : Fin N,
        (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0)) +
      (3 / 2) * (∑ a : Fin N, ∑ b : Fin N, |(R b : ℝ) - (R a : ℝ)|) := by
    have he1 : ∑ i : Fin N, (x i + ρ i) ^ 2 =
        (∑ i, (x i) ^ 2) + 2 * (∑ i, x i * ρ i) + ∑ i, (ρ i) ^ 2 := by
      have : ∀ i : Fin N, (x i + ρ i) ^ 2 = (x i) ^ 2 + 2 * (x i * ρ i) + (ρ i) ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, ← mul_sum]
    have he2 : ∑ i : Fin N, (x i + 2 * ρ i) ^ 2 =
        (∑ i, (x i) ^ 2) + 4 * (∑ i, x i * ρ i) + 4 * ∑ i, (ρ i) ^ 2 := by
      have : ∀ i : Fin N, (x i + 2 * ρ i) ^ 2 = (x i) ^ 2 + 4 * (x i * ρ i) + 4 * (ρ i) ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, ← mul_sum]
    have hl1 : ∑ i : Fin N, (x i + ρ i) = (∑ i, x i) + ∑ i, ρ i := sum_add_distrib
    have hl2 : ∑ i : Fin N, (x i + 2 * ρ i) = (∑ i, x i) + 2 * ∑ i, ρ i := by
      rw [sum_add_distrib, ← mul_sum]
    have hxr_comb : 2 * (∑ i : Fin N, x i * ρ i) - (N : ℝ) * (∑ i : Fin N, x i) =
        ∑ i : Fin N, x i * (2 * (R i : ℝ) - ((N : ℝ) - 1)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _; dsimp [ρ]; ring
    rw [he1, he2, hl1, hl2, sum_sgn_perm x R, ← sum_abs_perm_id R]
    rw [hρ_sum, hρ_sq] at *
    have hmain : (1 / (s + 1)) * ((∑ i : Fin N, (x i) ^ 2) + 2 * (∑ i : Fin N, x i * ρ i) + ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) +
        (1 / (s + 2)) * ((∑ i : Fin N, (x i) ^ 2) + 4 * (∑ i : Fin N, x i * ρ i) + 4 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) -
        (1 / s) * (∑ i : Fin N, (x i) ^ 2) -
        (N : ℝ) * ((∑ i : Fin N, x i) + ∑ i : Fin N, ((i : ℝ) + 1 / 2)) -
        (N : ℝ) * ((∑ i : Fin N, x i) + 2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2)) +
        (N : ℝ) * (∑ i : Fin N, x i) +
        ((s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) =
        (1 / (s + 1) + 1 / (s + 2) - 1 / s) * (∑ i : Fin N, (x i) ^ 2) +
        (2 / (s + 1) + 4 / (s + 2)) * (∑ i : Fin N, x i * ρ i) - (N : ℝ) * (∑ i : Fin N, x i) +
        (1 / (s + 1) + 4 / (s + 2) + (s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) -
        3 * (N : ℝ) * (∑ i : Fin N, ((i : ℝ) + 1 / 2)) := by ring
    rw [hmain, hc_x2, hc_xr, hc_r2]
    linarith [hxr_comb]
  -- Combine with the three `- (1/2) ∑ ∑ |y b - y a|` terms
  let term (a b : Fin N) : ℝ :=
    (1 / 2) * (|x b - x a| +
      (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0) +
      3 * |(R b : ℝ) - (R a : ℝ)| -
      |(x b + ρ b) - (x a + ρ a)| -
      |(x b + 2 * ρ b) - (x a + 2 * ρ a)|)
  have hW_eq : W_discr (s + 1) (fun i => x i + ρ i) + W_discr (s + 2) (fun i => x i + 2 * ρ i) -
      W_discr s x = ∑ a : Fin N, ∑ b : Fin N, term a b := by
    have h1 : W_discr (s + 1) (fun i => x i + ρ i) + W_discr (s + 2) (fun i => x i + 2 * ρ i) -
        W_discr s x =
        ((1 / (s + 1)) * (∑ i : Fin N, (x i + ρ i) ^ 2) +
         (1 / (s + 2)) * (∑ i : Fin N, (x i + 2 * ρ i) ^ 2) -
         (1 / s) * (∑ i : Fin N, (x i) ^ 2) -
         (N : ℝ) * (∑ i : Fin N, (x i + ρ i)) -
         (N : ℝ) * (∑ i : Fin N, (x i + 2 * ρ i)) +
         (N : ℝ) * (∑ i : Fin N, x i) +
         ((s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2)) +
        (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |x b - x a|) -
        (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |(x b + ρ b) - (x a + ρ a)|) -
        (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |(x b + 2 * ρ b) - (x a + 2 * ρ a)|) := by
      unfold W_discr; ring
    rw [h1, hpoly]
    simp_rw [term]
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib]
    ring
  -- Check symmetry `term b a = term a b` and exact evaluation for `a < b`
  have hterm_sym (a b : Fin N) : term b a = term a b := by
    dsimp [term]
    have h1 : |x a - x b| = |x b - x a| := abs_sub_comm _ _
    have h2 : |(R a : ℝ) - (R b : ℝ)| = |(R b : ℝ) - (R a : ℝ)| := abs_sub_comm _ _
    have h3 : |(x a + ρ a) - (x b + ρ b)| = |(x b + ρ b) - (x a + ρ a)| := abs_sub_comm _ _
    have h4 : |(x a + 2 * ρ a) - (x b + 2 * ρ b)| = |(x b + 2 * ρ b) - (x a + 2 * ρ a)| := abs_sub_comm _ _
    have h5 : (x a - x b) * (if R b < R a then (1 : ℝ) else if R a < R b then -1 else 0) =
        (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0) := by
      rcases lt_trichotomy (R a) (R b) with h | h | h
      · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h]; ring
      · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
      · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
    rw [h1, h2, h3, h4, h5]
  have hterm_diag (a : Fin N) : term a a = 0 := by
    dsimp [term]
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    simp
  have hterm_lt (a b : Fin N) (hab : a < b) :
      term a b = if R b < R a then M_ker (x b - x a) ((R a : ℝ) - (R b : ℝ)) else 0 := by
    have ht : 0 < x b - x a := sub_pos.mpr (hx hab)
    have hne : R a ≠ R b := fun h => hab.ne (R.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `R a < R b`: non-inversion → `0`
      rw [if_neg (not_lt_of_gt hlt)]
      have hd : 0 < (R b : ℝ) - (R a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      dsimp [term, ρ]
      rw [if_pos hlt]
      have h1 : |x b - x a| = x b - x a := abs_of_pos ht
      have h2 : |(R b : ℝ) - (R a : ℝ)| = (R b : ℝ) - (R a : ℝ) := abs_of_pos hd
      have h3 : |(x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2))| =
          (x b - x a) + ((R b : ℝ) - (R a : ℝ)) := by
        rw [show (x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2)) =
            (x b - x a) + ((R b : ℝ) - (R a : ℝ)) by ring, abs_of_pos (by linarith)]
      have h4 : |(x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2))| =
          (x b - x a) + 2 * ((R b : ℝ) - (R a : ℝ)) := by
        rw [show (x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2)) =
            (x b - x a) + 2 * ((R b : ℝ) - (R a : ℝ)) by ring, abs_of_pos (by linarith)]
      rw [h1, h2, h3, h4]; ring
    · -- `R b < R a`: inversion → `M_ker (x b - x a) (R a - R b)`
      rw [if_pos hgt]
      have hd : 0 < (R a : ℝ) - (R b : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hgt)
      dsimp [term, ρ, M_ker]
      rw [if_neg (not_lt_of_gt hgt), if_pos hgt]
      have h1 : |x b - x a| = x b - x a := abs_of_pos ht
      have h2 : |(R b : ℝ) - (R a : ℝ)| = (R a : ℝ) - (R b : ℝ) := by
        rw [abs_sub_comm, abs_of_pos hd]
      have h3 : |(x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2))| =
          2 * max 0 ((x b - x a) - ((R a : ℝ) - (R b : ℝ))) - ((x b - x a) - ((R a : ℝ) - (R b : ℝ))) := by
        rw [show (x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2)) =
            (x b - x a) - ((R a : ℝ) - (R b : ℝ)) by ring]
        rcases le_total 0 ((x b - x a) - ((R a : ℝ) - (R b : ℝ))) with h | h
        · rw [abs_of_nonneg h, max_eq_right h]; ring
        · rw [abs_of_nonpos h, max_eq_left h]; ring
      have h4 : |(x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2))| =
          2 * max 0 ((x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ))) - ((x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ))) := by
        rw [show (x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2)) =
            (x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ)) by ring]
        rcases le_total 0 ((x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ))) with h | h
        · rw [abs_of_nonneg h, max_eq_right h]; ring
        · rw [abs_of_nonpos h, max_eq_left h]; ring
      rw [h1, h2, h3, h4]; ring
  rw [hW_eq]
  have hsplit : ∀ a b : Fin N, term a b =
      (if a < b then term a b else 0) + (if b < a then term a b else 0) := by
    intro a b; rcases lt_trichotomy a b with h | rfl | h
    · rw [if_pos h, if_neg (not_lt_of_gt h), add_zero]
    · simp [hterm_diag]
    · rw [if_neg (not_lt_of_gt h), if_pos h, zero_add]
  have hsum2 : ∑ a : Fin N, ∑ b : Fin N, term a b =
      2 * ∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0 := by
    have hsplit_sum : ∑ a : Fin N, ∑ b : Fin N, term a b =
        (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) +
        (∑ a : Fin N, ∑ b : Fin N, if b < a then term a b else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro a _
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro b _
      exact hsplit a b
    calc ∑ a : Fin N, ∑ b : Fin N, term a b
        = (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) +
          (∑ a : Fin N, ∑ b : Fin N, if b < a then term a b else 0) := hsplit_sum
      _ = (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) +
          (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) := by
            congr 1; rw [sum_comm]
            apply sum_congr rfl; intro a _
            apply sum_congr rfl; intro b _
            split_ifs with h
            · exact hterm_sym a b
            · rfl
      _ = 2 * ∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0 := by ring
  rw [hsum2]
  congr 1
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  by_cases hab : a < b
  · rw [if_pos hab, hterm_lt a b hab]
    by_cases hR : R b < R a
    · rw [if_pos hR, if_pos ⟨hab, hR⟩]
    · rw [if_neg hR, if_neg (fun h => hR h.2)]
  · rw [if_neg hab, if_neg (fun h => hab h.1)]

/-- Diaconis-Graham footrule bound: for any permutation `R : Equiv.Perm (Fin N)`,
`∑_i |R i - i| ≤ 2 * Inv(R)`. -/
theorem footrule_le_two_inv {N : ℕ} (R : Equiv.Perm (Fin N)) :
    ∑ i : Fin N, |(R i : ℝ) - (i : ℝ)| ≤
      2 * ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  have hpt (i : Fin N) : |(R i : ℝ) - (i : ℝ)| ≤
      ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) +
      ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := by
    have hRi : (R i).val = (univ.filter (fun j : Fin N => R j < R i)).card := by
      have hbij : (univ.filter (fun j : Fin N => R j < R i)).image (fun j => (R j).val) = range (R i).val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; refine ⟨R.symm ⟨k, lt_trans hk (R i).isLt⟩, ?_, ?_⟩
          · simp [Fin.lt_def, hk]
          · simp
      have hinj : Function.Injective (fun j : Fin N => (R j).val) := Fin.val_injective.comp R.injective
      rw [← card_range (R i).val, ← hbij, card_image_of_injective _ hinj]
    have hi : i.val = (univ.filter (fun j : Fin N => j < i)).card := by
      have hbij : (univ.filter (fun j : Fin N => j < i)).image Fin.val = range i.val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; exact ⟨⟨k, lt_trans hk i.isLt⟩, hk, rfl⟩
      rw [← card_range i.val, ← hbij, card_image_of_injective _ Fin.val_injective]
    -- Partition `{j | R j < R i}` and `{j | j < i}` along their intersection `{j | j < i ∧ R j < R i}`
    have hpart1 : (univ.filter (fun j : Fin N => R j < R i)) =
        (univ.filter (fun j : Fin N => j < i ∧ R j < R i)) ∪
        (univ.filter (fun j : Fin N => i < j ∧ R j < R i)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hlt
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inl ⟨h, hlt⟩
        · exact False.elim (lt_irrefl _ hlt)
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj1 : Disjoint (univ.filter (fun j : Fin N => j < i ∧ R j < R i))
        (univ.filter (fun j : Fin N => i < j ∧ R j < R i)) := by
      rw [disjoint_left]; intro j h1 h2
      simp only [mem_filter] at h1 h2; exact (lt_asymm h1.2.1 h2.2.1)
    have hpart2 : (univ.filter (fun j : Fin N => j < i)) =
        (univ.filter (fun j : Fin N => j < i ∧ R j < R i)) ∪
        (univ.filter (fun j : Fin N => j < i ∧ R i < R j)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hlt
        have hne : R j ≠ R i := fun h => hlt.ne (R.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hlt, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj2 : Disjoint (univ.filter (fun j : Fin N => j < i ∧ R j < R i))
        (univ.filter (fun j : Fin N => j < i ∧ R i < R j)) := by
      rw [disjoint_left]; intro j h1 h2
      simp only [mem_filter] at h1 h2; exact (lt_asymm h1.2.2 h2.2.2)
    have hc1 : (R i).val = (univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card +
        (univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card := by
      rw [hRi, hpart1, card_union_of_disjoint hdisj1]
    have hc2 : i.val = (univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card +
        (univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card := by
      rw [hi, hpart2, card_union_of_disjoint hdisj2]
    have hdiff : (R i : ℝ) - (i : ℝ) =
        ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) -
        ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := by
      have h1R : ((R i).val : ℝ) = ((univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card : ℝ) +
          ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) := by exact_mod_cast hc1
      have h2R : (i.val : ℝ) = ((univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card : ℝ) +
          ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := by exact_mod_cast hc2
      linarith
    rw [hdiff]
    have ha : (0 : ℝ) ≤ ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  calc ∑ i : Fin N, |(R i : ℝ) - (i : ℝ)|
      ≤ ∑ i : Fin N, (((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) +
          ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ)) :=
        sum_le_sum (fun i _ => hpt i)
    _ = (∑ i : Fin N, ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ)) +
        (∑ i : Fin N, ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ)) := sum_add_distrib
    _ = 2 * ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        have h1 : (∑ i : Fin N, ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ)) =
            ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          push_cast; apply sum_congr rfl; intro i _
          rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
        have h2 : (∑ i : Fin N, ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ)) =
            ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          push_cast
          have : ∑ i : Fin N, ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) =
              ∑ i : Fin N, ∑ j : Fin N, if j < i ∧ R i < R j then (1 : ℝ) else 0 := by
            apply sum_congr rfl; intro i _
            rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
          rw [this, sum_comm]
        rw [h1, h2]; ring

end Sec_QuadIdentity

section Sec_DiscreteCubic

/-- Elementary odd sum: `∑_{m ∈ range n} (2 m + 1) = n²`. -/
lemma sum_range_odd (n : ℕ) :
    ∑ m ∈ range n, (2 * (m : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Elementary cubic telescoping: `∑_{k ∈ range n} (k + 1/2)² = n³ / 3 - n / 12`. -/
lemma sum_half_sq (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1 / 2) ^ 2 = (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]; push_cast; ring

/-- Elementary linear midpoint sum: `∑_{z ∈ Ioc y M} (z - 1/2) = (M² - y²) / 2` for `y ≤ M`. -/
lemma sum_Ioc_midpoint (y M : ℕ) (h : y ≤ M) :
    ∑ z ∈ Ioc y M, ((z : ℝ) - 1 / 2) = ((M : ℝ) ^ 2 - (y : ℝ) ^ 2) / 2 := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have hset : Ioc y (M + 1) = insert (M + 1) (Ioc y M) := by
      ext z; simp only [mem_Ioc, mem_insert]; omega
    rw [hset, sum_insert (by simp), ih]; push_cast; ring

/-- Exact midpoint-square telescoping over `Ioc K M`:
`∑_{z ∈ Ioc K M} (z - 1/2 - a)² = ((M - a)³ - (K - a)³) / 3 - (M - K) / 12` for `K ≤ M`. -/
lemma sum_Ioc_midpoint_sq (K M : ℕ) (h : K ≤ M) (a : ℝ) :
    ∑ z ∈ Ioc K M, ((z : ℝ) - 1 / 2 - a) ^ 2 =
      (((M : ℝ) - a) ^ 3 - ((K : ℝ) - a) ^ 3) / 3 - ((M : ℝ) - (K : ℝ)) / 12 := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have hset : Ioc K (M + 1) = insert (M + 1) (Ioc K M) := by
      ext z; simp only [mem_Ioc, mem_insert]; omega
    rw [hset, sum_insert (by simp), ih]; push_cast; ring

/-- Exact discrete cubic count-discrepancy identity for any monotone `y : Fin N → ℕ`
with `∀ i, y i ≤ M`:
`∑_{z=0}^M (cnt(z) - (z - 1/2)/p)² = W_discr p y + (M - p N)³/(3 p²) + p N / 12 - M / (12 p²) + 1 / (4 p²)`. -/
theorem discrete_cubic_identity {N M : ℕ} (p : ℝ) (hp : p ≠ 0)
    (y : Fin N → ℕ) (hy : Monotone y) (hle : ∀ i, y i ≤ M) :
    let cnt (z : ℕ) : ℕ := (univ.filter (fun i : Fin N => y i < z)).card
    ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
      W_discr p (fun i => (y i : ℝ)) +
      ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) +
      p * (N : ℝ) / 12 - (M : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) := by
  intro cnt
  -- Step 1: `∑_{z=0}^M (cnt z)² = ∑_i (2 i + 1) * (M - y i)`
  have hcnt_sq (z : ℕ) : ((cnt z : ℕ) : ℝ) ^ 2 =
      ∑ i : Fin N, if y i < z then 2 * (i : ℝ) + 1 else 0 := by
    let k := cnt z
    have hset : univ.filter (fun i : Fin N => y i < z) = univ.filter (fun i : Fin N => i.val < k) := by
      -- Since `y` is monotone, `{i | y i < z}` is an initial segment of `Fin N` of cardinality `k`.
      have hdown : ∀ a b : Fin N, b ∈ univ.filter (fun i : Fin N => y i < z) → a ≤ b →
          a ∈ univ.filter (fun i : Fin N => y i < z) := by
        intro a b hb hab
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        exact lt_of_le_of_lt (hy hab) hb
      ext a
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        have hsub : univ.filter (fun i : Fin N => i ≤ a) ⊆ univ.filter (fun i : Fin N => y i < z) :=
          fun i hi => hdown i a (mem_filter.mpr ⟨mem_univ _, ha⟩) (mem_filter.mp hi).2
        have hc : a.val + 1 ≤ k := by
          have hcard : (univ.filter (fun i : Fin N => i ≤ a)).card = a.val + 1 := by
            have hbij : (univ.filter (fun i : Fin N => i ≤ a)).image Fin.val = range (a.val + 1) := by
              ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact Nat.lt_succ_of_le hi
              · intro hm; exact ⟨⟨m, by omega⟩, Nat.le_of_lt_succ hm, rfl⟩
            rw [← card_range (a.val + 1), ← hbij, card_image_of_injective _ Fin.val_injective]
          rw [← hcard]; exact card_le_card hsub
        omega
      · intro hak
        by_contra hnot
        have hsub : univ.filter (fun i : Fin N => y i < z) ⊆ univ.filter (fun i : Fin N => i.val < a.val) := by
          intro i hi
          rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          by_contra! hle'
          have := hdown a i hi hle'
          exact hnot (mem_filter.mp this).2
        have hc : k ≤ a.val := by
          have hcard : (univ.filter (fun i : Fin N => i.val < a.val)).card = a.val := by
            have hbij : (univ.filter (fun i : Fin N => i.val < a.val)).image Fin.val = range a.val := by
              ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hm; exact ⟨⟨m, lt_trans hm a.isLt⟩, hm, rfl⟩
            calc (univ.filter (fun i : Fin N => i.val < a.val)).card
                = ((univ.filter (fun i : Fin N => i.val < a.val)).image Fin.val).card :=
                    (card_image_of_injective _ Fin.val_injective).symm
              _ = (range a.val).card := by rw [hbij]
              _ = a.val := card_range a.val
          rw [← hcard]; exact card_le_card hsub
        omega
    rw [← sum_filter, hset]
    have hbij : (univ.filter (fun i : Fin N => i.val < k)).image Fin.val = range k := by
      have hk_le : k ≤ N := by
        calc k = (univ.filter (fun i : Fin N => y i < z)).card := rfl
          _ ≤ univ.card := card_le_card (filter_subset _ _)
          _ = N := card_fin N
      ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hk_le⟩, hm, rfl⟩
    have hsum_eq : ∑ i ∈ univ.filter (fun i : Fin N => i.val < k), (2 * (i : ℝ) + 1) =
        ∑ m ∈ range k, (2 * (m : ℝ) + 1) := by
      rw [← hbij, sum_image (fun a _ b _ h => Fin.val_injective h)]
    rw [hsum_eq, sum_range_odd k]
  have hS1 : ∑ z ∈ range (M + 1), ((cnt z : ℝ) ^ 2) =
      (N : ℝ) ^ 2 * (M : ℝ) - 2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ) := by
    simp_rw [hcnt_sq]
    rw [sum_comm]
    have hinner (i : Fin N) : ∑ z ∈ range (M + 1), (if y i < z then 2 * (i : ℝ) + 1 else 0) =
        (2 * (i : ℝ) + 1) * ((M : ℝ) - (y i : ℝ)) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : ((range (M + 1)).filter (fun z => y i < z)).card = M - y i := by
        have hset : (range (M + 1)).filter (fun z => y i < z) = Ioc (y i) M := by
          ext z; simp only [mem_filter, mem_range, mem_Ioc]; omega
        rw [hset, Nat.card_Ioc]
      rw [hcard]
      have hcast : ((M - y i : ℕ) : ℝ) = (M : ℝ) - (y i : ℝ) := Nat.cast_sub (hle i)
      rw [hcast]; ring
    simp_rw [hinner]
    have hsum_odd : ∑ i : Fin N, (2 * (i : ℝ) + 1) = (N : ℝ) ^ 2 := by
      have hbij : (univ : Finset (Fin N)).image Fin.val = range N := by
        ext m; simp only [mem_image, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨i, rfl⟩; exact i.isLt
        · intro hm; exact ⟨⟨m, hm⟩, rfl⟩
      have : ∑ i : Fin N, (2 * (i : ℝ) + 1) = ∑ m ∈ range N, (2 * (m : ℝ) + 1) := by
        rw [← hbij, sum_image (fun a _ b _ h => Fin.val_injective h)]
      rw [this, sum_range_odd N]
    have hrew : ∑ i : Fin N, (2 * (i : ℝ) + 1) * ((M : ℝ) - (y i : ℝ)) =
        (∑ i : Fin N, (2 * (i : ℝ) + 1)) * (M : ℝ) -
        2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ) := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [hrew, hsum_odd]
  -- Step 2: `∑_{z=0}^M (z - 1/2) * cnt z = (N * M² - ∑ (y i)²) / 2`
  have hS2 : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (cnt z : ℝ) =
      ((N : ℝ) * (M : ℝ) ^ 2 - ∑ i : Fin N, (y i : ℝ) ^ 2) / 2 := by
    have hcnt_sum (z : ℕ) : (cnt z : ℝ) = ∑ i : Fin N, if y i < z then (1 : ℝ) else 0 := by
      dsimp [cnt]; rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
    simp_rw [hcnt_sum, mul_sum]
    rw [sum_comm]
    have hinner (i : Fin N) : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (if y i < z then (1 : ℝ) else 0) =
        ((M : ℝ) ^ 2 - (y i : ℝ) ^ 2) / 2 := by
      have h1 : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (if y i < z then (1 : ℝ) else 0) =
          ∑ z ∈ (range (M + 1)).filter (fun z => y i < z), ((z : ℝ) - 1 / 2) := by
        rw [sum_filter]; apply sum_congr rfl; intro z _; split_ifs <;> ring
      have hset : (range (M + 1)).filter (fun z => y i < z) = Ioc (y i) M := by
        ext z; simp only [mem_filter, mem_range, mem_Ioc]; omega
      rw [h1, hset, sum_Ioc_midpoint (y i) M (hle i)]
    simp_rw [hinner]
    rw [← sum_div, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
  -- Step 3: `∑_{z=0}^M (z - 1/2)² = M³ / 3 - M / 12 + 1 / 4`
  have hS3 : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) ^ 2 =
      (M : ℝ) ^ 3 / 3 - (M : ℝ) / 12 + 1 / 4 := by
    rw [sum_range_succ']
    have hshift : ∑ k ∈ range M, (((k + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 =
        ∑ k ∈ range M, ((k : ℝ) + 1 / 2) ^ 2 := by
      apply sum_congr rfl; intro k _; push_cast; ring
    rw [hshift, sum_half_sq]; push_cast; ring
  -- Step 4: expand LHS and compare with `W_discr`
  have hW_mon : W_discr p (fun i => (y i : ℝ)) =
      (1 / p) * (∑ i : Fin N, (y i : ℝ) ^ 2) - 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ)) +
      p * ((N : ℝ) ^ 3 / 3 - (N : ℝ) / 12) := by
    rw [W_discr_eq_sorted p hp (fun i => (y i : ℝ)) (Equiv.refl (Fin N)) (fun _ _ h => Nat.cast_le.mpr (hy h))]
    have hexp : ∑ i : Fin N, ((y i : ℝ) - p * ((i : ℝ) + 1 / 2)) ^ 2 =
        (∑ i : Fin N, (y i : ℝ) ^ 2) - 2 * p * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ)) +
        p ^ 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) := by
      have : ∀ i : Fin N, ((y i : ℝ) - p * ((i : ℝ) + 1 / 2)) ^ 2 =
          (y i : ℝ) ^ 2 - 2 * p * (((i : ℝ) + 1 / 2) * (y i : ℝ)) + p ^ 2 * ((i : ℝ) + 1 / 2) ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hsum_b : ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 = (N : ℝ) ^ 3 / 3 - (N : ℝ) / 12 := by
      have hbij : (univ : Finset (Fin N)).image Fin.val = range N := by
        ext m; simp only [mem_image, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨i, rfl⟩; exact i.isLt
        · intro hm; exact ⟨⟨m, hm⟩, rfl⟩
      rw [show ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 = ∑ m ∈ range N, ((m : ℝ) + 1 / 2) ^ 2 by
        rw [← hbij, sum_image (fun a _ b _ h => Fin.val_injective h)], sum_half_sq]
    simp only [Equiv.refl_apply]
    rw [hexp, hsum_b]; field_simp; try ring
  have hLHS : ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
      (∑ z ∈ range (M + 1), (cnt z : ℝ) ^ 2) -
      (2 / p) * (∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (cnt z : ℝ)) +
      (1 / p ^ 2) * (∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) ^ 2) := by
    have : ∀ z : ℕ, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
        (cnt z : ℝ) ^ 2 - (2 / p) * (((z : ℝ) - 1 / 2) * (cnt z : ℝ)) +
        (1 / p ^ 2) * ((z : ℝ) - 1 / 2) ^ 2 := fun _ => by field_simp; try ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hLHS, hS1, hS2, hS3, hW_mon]
  field_simp; try ring

/-- UNCONDITIONAL discrete lower bound on `W_discr p y`: for ANY `y : Fin N → ℕ`
(NOT necessarily monotone — we sort it!), ANY `p ≥ 1`, and ANY `T ≤ ⌊p N⌋₊ + 1`,
`∑_{z < T} (cnt_y(z) - (z - 1/2)/p)² ≤ W_discr p y + p * N / 12 + 1`. -/
theorem discrete_sum_le_W {N T : ℕ} (p : ℝ) (hp : 1 ≤ p) (y : Fin N → ℕ)
    (hT : (T : ℝ) ≤ p * (N : ℝ) + 1) :
    let cnt (z : ℕ) : ℕ := (univ.filter (fun i : Fin N => y i < z)).card
    ∑ z ∈ range T, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≤
      W_discr p (fun i => (y i : ℝ)) + p * (N : ℝ) / 12 + 1 := by
  intro cnt
  -- Sort `y` into monotone `ys := y ∘ σ`
  let σ := Tuple.sort y
  let ys : Fin N → ℕ := y ∘ σ
  have hys_mono : Monotone ys := Tuple.monotone_sort y
  have hcnt_eq (z : ℕ) : cnt z = (univ.filter (fun i : Fin N => ys i < z)).card := by
    dsimp [cnt, ys]
    have hbij : (univ.filter (fun i : Fin N => y (σ i) < z)).image σ =
        univ.filter (fun i : Fin N => y i < z) := by
      ext j; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
    rw [← hbij, card_image_of_injective _ σ.injective]
  have hW_eq : W_discr p (fun i => (y i : ℝ)) = W_discr p (fun i => (ys i : ℝ)) := by
    rw [W_discr_eq_sorted p (by linarith) (fun i => (y i : ℝ)) σ
          (fun _ _ h => Nat.cast_le.mpr (hys_mono h)),
        W_discr_eq_sorted p (by linarith) (fun i => (ys i : ℝ)) (Equiv.refl (Fin N))
          (fun _ _ h => Nat.cast_le.mpr (hys_mono h))]
    rfl
  let K : ℕ := ⌊p * (N : ℝ)⌋₊ + 1
  have hpN_nn : 0 ≤ p * (N : ℝ) := by positivity
  have hK_gt : p * (N : ℝ) < (K : ℝ) := by
    dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ p * (N : ℝ) + 1 := by
    dsimp [K]; push_cast; linarith [Nat.floor_le hpN_nn]
  have hT_le_K : T ≤ K + 1 := by
    have h1 : (T : ℝ) < (K : ℝ) + 1 := by linarith
    exact_mod_cast h1.le
  let M : ℕ := max (univ.sup ys) K
  have hleM : ∀ i : Fin N, ys i ≤ M := fun i => le_trans (le_sup (mem_univ i)) (le_max_left _ _)
  have hKM : K ≤ M := le_max_right _ _
  have hid := discrete_cubic_identity p (by linarith) ys hys_mono hleM
  -- Split `range (M + 1)` into `range (K + 1)` and `Ioc K M`
  have hsplit : ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
      (∑ z ∈ range (K + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2) +
      (∑ z ∈ Ioc K M, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2) := by
    have hpart : range (M + 1) = range (K + 1) ∪ Ioc K M := by
      ext z; simp only [mem_range, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (range (K + 1)) (Ioc K M) := by
      rw [disjoint_left]; intro z h1 h2; simp only [mem_range, mem_Ioc] at h1 h2; omega
    rw [hpart, sum_union hdisj]
  -- Lower bound tail `∑_{z ∈ Ioc K M}` using `cnt z ≤ N` and `(z - 1/2)/p ≥ N`!
  have htail : ∑ z ∈ Ioc K M, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≥
      (((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / (3 * p ^ 2) -
      ((M : ℝ) - (K : ℝ)) / (12 * p ^ 2) := by
    have hpt (z : ℕ) (hz : z ∈ Ioc K M) :
        (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 ≤ ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 := by
      have hzK : K + 1 ≤ z := (mem_Ioc.mp hz).1
      have hzR : (K : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzK
      have hcnt_le : (cnt z : ℝ) ≤ (N : ℝ) := by
        have : cnt z ≤ N := by
          calc cnt z ≤ univ.card := card_le_card (filter_subset _ _)
            _ = N := card_fin N
        exact_mod_cast this
      have hpos : 0 ≤ ((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p := by
        apply div_nonneg _ (by linarith); linarith
      have hle' : ((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p ≤ ((z : ℝ) - 1 / 2) / p - (cnt z : ℝ) := by
        have h1 : ((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p = ((z : ℝ) - 1 / 2) / p - (N : ℝ) := by
          field_simp
        linarith
      have hsq : (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 ≤
          (((z : ℝ) - 1 / 2) / p - (cnt z : ℝ)) ^ 2 := by
        nlinarith [hpos, hle']
      linarith [show ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
          (((z : ℝ) - 1 / 2) / p - (cnt z : ℝ)) ^ 2 by ring]
    have h1 : ∑ z ∈ Ioc K M, (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 ≤
        ∑ z ∈ Ioc K M, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 :=
      sum_le_sum hpt
    have h2 : ∑ z ∈ Ioc K M, (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 =
        (1 / p ^ 2) * ∑ z ∈ Ioc K M, ((z : ℝ) - 1 / 2 - p * (N : ℝ)) ^ 2 := by
      rw [mul_sum]; apply sum_congr rfl; intro z _; field_simp
    rw [h2, sum_Ioc_midpoint_sq K M hKM (p * (N : ℝ))] at h1
    have hrew : (1 / p ^ 2) * ((((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / 3 -
        ((M : ℝ) - (K : ℝ)) / 12) =
        (((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / (3 * p ^ 2) -
        ((M : ℝ) - (K : ℝ)) / (12 * p ^ 2) := by
      have hpne : p ≠ 0 := by linarith
      field_simp
    linarith
  -- Combine `hid`, `hsplit`, `htail` — `M` cancels completely!
  have hK_bd : ∑ z ∈ range (K + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≤
      W_discr p (fun i => (ys i : ℝ)) +
      ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) +
      p * (N : ℝ) / 12 - (K : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) := by
    have hid' : ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
        W_discr p (fun i => (ys i : ℝ)) +
        ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) +
        p * (N : ℝ) / 12 - (M : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) := by
      simpa only [← hcnt_eq] using hid
    have hcancel : ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) -
        (((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / (3 * p ^ 2) =
        ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) := by ring
    have hcancel2 : - ((M : ℝ) / (12 * p ^ 2)) + ((M : ℝ) - (K : ℝ)) / (12 * p ^ 2) =
        - ((K : ℝ) / (12 * p ^ 2)) := by ring
    linarith [hid', hsplit, htail, hcancel, hcancel2]
  -- Bound the small constant terms using `0 < K - p N ≤ 1` and `1 ≤ p`
  have hsmall : ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) - (K : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) ≤ 1 := by
    have hp2 : (1 : ℝ) ≤ p ^ 2 := by nlinarith
    have hcub : ((K : ℝ) - p * (N : ℝ)) ^ 3 ≤ 1 := by
      have h0 : 0 ≤ (K : ℝ) - p * (N : ℝ) := by linarith
      have h1 : (K : ℝ) - p * (N : ℝ) ≤ 1 := by linarith
      nlinarith [sq_nonneg ((K : ℝ) - p * (N : ℝ))]
    have h1 : ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : 0 ≤ (K : ℝ) / (12 * p ^ 2) := by positivity
    have h3 : 1 / (4 * p ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hsub : ∑ z ∈ range T, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≤
      ∑ z ∈ range (K + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hT_le_K)
    intro _ _ _; exact sq_nonneg _
  rw [hW_eq]
  linarith

/-- Upper bound on `W_discr p y` from discrete count sum when `M ≥ max (y_{N-1}) (p N)`. -/
theorem W_le_discrete_sum {N M : ℕ} (p : ℝ) (hp : 1 ≤ p)
    (y : Fin N → ℕ) (hy : Monotone y) (hle : ∀ i, y i ≤ M) (hMpN : p * (N : ℝ) ≤ (M : ℝ)) :
    let cnt (z : ℕ) : ℕ := (univ.filter (fun i : Fin N => y i < z)).card
    W_discr p (fun i => (y i : ℝ)) ≤
      (∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2) + (M : ℝ) / (12 * p ^ 2) := by
  intro cnt
  have hid := discrete_cubic_identity p (by linarith) y hy hle
  have hcub : 0 ≤ ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) := by
    apply div_nonneg (pow_nonneg (by linarith) 3) (by positivity)
  have h1 : 0 ≤ p * (N : ℝ) / 12 := by positivity
  have h2 : 0 ≤ 1 / (4 * p ^ 2) := by positivity
  linarith

end Sec_DiscreteCubic

end OMA.NoTwoOnes
