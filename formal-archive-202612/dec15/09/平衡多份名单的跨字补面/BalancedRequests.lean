import Mathlib.Tactic
open Finset

namespace Erdos564BalancedRequests

/-- Nonnegative weighted gain always has one of the two orientations. -/
theorem orientation {I : Type*} (S : Finset I) (w g : I → ℝ) :
    (0 ≤ ∑ i ∈ S, w i * g i) ∨ (0 ≤ ∑ i ∈ S, w i * (-g i)) := by
  simp only [mul_neg, sum_neg_distrib]
  rw [neg_nonneg]
  exact le_total _ _

theorem update {I : Type*} (S : Finset I) (w g : I → ℝ)
    (h : 0 ≤ ∑ i ∈ S, w i * g i) :
    ∑ i ∈ S, w i * (1-g i/2) ≤ ∑ i ∈ S, w i := by
  simp_rw [mul_sub, mul_one, ← mul_div_assoc]
  rw [sum_sub_distrib, ← sum_div]
  linarith

/-- Version with an integral power-of-two budget, avoiding rounded log terms. -/
theorem balance (P N b : ℕ)
    (h : (1/2 : ℝ)^P * (3/2 : ℝ)^N ≤ (2 : ℝ)^b) :
    N ≤ 2*P+2*b := by
  have he : (3/2 : ℝ)^N ≤ (2 : ℝ)^(P+b) := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^P)] at h
    rwa [pow_add]
  have hs : (2 : ℝ)^N ≤ ((3/2 : ℝ)^N)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hm : (2 : ℝ)^N ≤ (2 : ℝ)^((P+b)*2) := by
    rw [pow_mul]
    exact hs.trans (pow_le_pow_left₀ (by positivity) he 2)
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hm
  omega

/-- Per prefix. Count same-word, diagonal, oriented and reversed failures. -/
theorem prefix_bound (same diag plus minus b e budget : ℕ)
    (hl : same ≤ budget) (he : diag + plus ≤ e)
    (bal : minus ≤ 2*plus + 2*b) :
    same + diag + plus + minus ≤ budget + 3*e + 2*b := by
  omega

theorem interiors {P : ℕ → ℕ → Prop} (D K : ℕ)
    (base : ∀ j, 1 ≤ j → j+2 ≤ K → P 0 j)
    (next : ∀ h j, h < D → h+2 ≤ j → j+h+3 ≤ K →
       P h (j-1) → P h (j+1) → P (h+1) j)
    (h j : ℕ) (hd : h ≤ D) (lo : h+1 ≤ j) (hi : j+h+2 ≤ K) :
    P h j := by
  induction h generalizing j with
  | zero => exact base j lo hi
  | succ h ih =>
    apply next h j (by omega) (by omega) (by omega)
    · exact ih (j-1) (by omega) (by omega) (by omega)
    · exact ih (j+1) (by omega) (by omega) (by omega)

#print axioms orientation
#print axioms update
#print axioms balance
#print axioms prefix_bound
#print axioms interiors
end Erdos564BalancedRequests
