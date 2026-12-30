import Mathlib

namespace WilsonCube
open Finset
open scoped Classical

/-- Control the full sum including overlapping cubes. The near relation is
    symmetric and includes all pairs not covered by the far estimate. -/
theorem pair_bound {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (sym : ∀ i j, R i j ↔ R j i)
    (K : ℕ) (deg : ∀ i, (univ.filter (R i)).card ≤ K)
    (B : ι → ι → ℝ) (a w : ι → ℝ) (ε : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) (he : 0 ≤ ε)
    (near : ∀ i j, R i j → 2 * B i j ≤ a i + a j)
    (far : ∀ i j, ¬ R i j → B i j ≤ ε * (w i * w j)) :
    ∑ i, ∑ j, B i j ≤ K * ∑ i, a i + ε * (∑ i, w i)^2 := by
  let c : ι → ι → ℝ := fun i j => if R i j then a i else 0
  have row : ∑ i, ∑ j, c i j ≤ K * ∑ i, a i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold c
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg i) (ha i)
  have col : ∑ i, ∑ j, c j i ≤ K * ∑ i, a i := by
    rw [sum_comm]
    exact row
  have entry (i j : ι) :
      2 * B i j ≤ c i j + c j i + 2 * (ε * (w i * w j)) := by
    by_cases h : R i j
    · have h' := (sym i j).mp h
      simp only [c, if_pos h, if_pos h']
      exact (near i j h).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (mul_nonneg he (mul_nonneg (hw i) (hw j)))))
    · have h' := mt (sym i j).mpr h
      simp only [c, if_neg h, if_neg h', zero_add]
      exact mul_le_mul_of_nonneg_left (far i j h) (by norm_num)
  have t := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => entry i j))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at t
  rw [sq]
  linarith

/-- Absorb the holonomy projection using only the difference of
    the full and active block forms. All normalizations are explicit. -/
theorem absorb {v h p q r N δ ξ γ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 < r) (hn : N ≤ r)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (active : γ * (v - h) ≤ p)
    (pairing : 2*r*h ≤ N*q + r*(1+δ)*h + 2*r*ξ*v) :
    γ * (1-δ-2*ξ) * v ≤ p + q := by
  have cost : (1-δ)*h ≤ q + 2*ξ*v := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [pairing, mul_le_mul_of_nonneg_right hn hq]
  have A := mul_le_mul_of_nonneg_left active (sub_nonneg.mpr hd')
  have B := mul_le_mul_of_nonneg_left cost hg
  linarith only [A, B, mul_nonneg hd hp, mul_le_of_le_one_left hq hg']

end WilsonCube
#print axioms WilsonCube.pair_bound
#print axioms WilsonCube.absorb
