import Mathlib

namespace WilsonDual
open Finset
open scoped RealInnerProductSpace

/-- A multiple of the circumference cannot hide in this short interval. -/
theorem short_multiple {L n : ℤ} (hL : 5 ≤ L)
    (h : -4 ≤ L*n ∧ L*n ≤ 4) : n = 0 := by
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have hg : n ≤ -1 := by omega
    nlinarith
  · exact hn
  · have hg : 1 ≤ n := by omega
    nlinarith

/-- Third-coordinate equations for the two parallel outer offsets.
The centre is given modulo L. -/
theorem outer_offsets {L c a b m n : ℤ} (hL : 5 ≤ L)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hu : c + a = 1 + L*m) (hv : c + b = -1 + L*n) :
    a = 1 ∧ b = -1 ∧ c = L*m ∧ m = n := by
  have hm : m - n = 0 := short_multiple hL (by constructor <;> nlinarith)
  have he : m = n := by omega
  subst n
  omega

/-- The two projected coordinates fix the first signs of the clovers. -/
theorem first_sign {L c s m n : ℤ} (hL : 5 ≤ L)
    (hs : s = 1 ∨ s = -1)
    (ht : c = L*m) (hu : c + (s-1)/2 = L*n) :
    s = 1 := by
  rcases hs with h|h
  · exact h
  · subst s
    norm_num at hu
    have he : m - n = 0 := short_multiple hL (by constructor <;> nlinarith)
    have ht' : m = n := by omega
    subst n
    omega

/-- Multiplicative density change controlled by the action's second difference. -/
theorem density_square (u v w B : ℝ) (h : u+w-2*v ≤ B) :
    (Real.exp (-v))^2 / Real.exp (-w) ≤ Real.exp B * Real.exp (-u) := by
  rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  linarith

/-- No termwise variance comparison is used. -/
theorem dual_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (R Y : ι → H) (d C : ℝ)
    (hdiag : ∀ i ∈ s, ∀ j ∈ s, i = j → ⟪R i, Y j⟫ = d)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪R i, Y j⟫ = 0)
    (hb : ‖∑ i ∈ s, a i • R i‖^2 ≤ C * ∑ i ∈ s, (a i)^2) :
    d^2 * (∑ i ∈ s, (a i)^2) ≤ C * ‖∑ i ∈ s, a i • Y i‖^2 := by
  classical
  have hi : ⟪∑ i ∈ s, a i • R i, ∑ i ∈ s, a i • Y i⟫ =
      d * ∑ i ∈ s, (a i)^2 := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [real_inner_smul_left, real_inner_smul_right, hdiag i hi i hi rfl]
      ring
    · intro j hj hji
      rw [real_inner_smul_left, real_inner_smul_right, hoff i hi j hj (Ne.symm hji)]
      ring
  have hcs := abs_real_inner_le_norm (∑ i ∈ s, a i • R i) (∑ i ∈ s, a i • Y i)
  rw [hi] at hcs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, mul_pow] at hsq
  have h0 : 0 ≤ ∑ i ∈ s, (a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h0.eq_or_lt with he|he
  · have hz : (∑ i ∈ s, a i • Y i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h := Finset.single_le_sum (f := fun j => (a j)^2)
        (fun j _ => sq_nonneg (a j)) hi
      have ha : a i = 0 := by nlinarith
      simp [ha]
    simp only [← he, hz, norm_zero]
    ring_nf
    exact le_rfl
  · apply le_of_mul_le_mul_right _ he
    nlinarith only [hsq, mul_le_mul_of_nonneg_right hb
      (sq_nonneg ‖∑ i ∈ s, a i • Y i‖)]

end WilsonDual
#print axioms WilsonDual.short_multiple
#print axioms WilsonDual.outer_offsets
#print axioms WilsonDual.first_sign
#print axioms WilsonDual.density_square
#print axioms WilsonDual.dual_lower
