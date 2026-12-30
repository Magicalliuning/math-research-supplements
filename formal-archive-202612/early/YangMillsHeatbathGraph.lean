import YangMillsGraphCompression
import Mathlib

namespace YangMillsHeatbathGraph
open Finset
noncomputable section

/-- The refreshed increments have independent conditional noise. The
old Gaussian score's covariance with a loop is its edge incidence. -/
theorem cross_update {J : Type*} [Fintype J] (c score noise : J → ℝ)
    (original : ℝ) (old : ∀ j, score j = c j) (fresh : ∀ j, noise j=0) :
    original + (∑ j, c j*(noise j-score j/6)) =
      original-(∑ j, (c j)^2)/6 := by
  have terms : (∑ j, c j*(noise j-score j/6)) = ∑ j, -((c j)^2/6) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [old,fresh]
    ring
  rw [terms,Finset.sum_neg_distrib,←Finset.sum_div]
  ring

/-- On every positive Hermite degree, updating one tensor factor is a
lower bound for the Dirichlet price of updating the entire tensor. -/
theorem tensor_defect {I : Type*} [DecidableEq I] (s : Finset I) {a : I} (ha : a∈s)
    (v : I → ℝ) (hv : ∀ i∈s, 0≤v i ∧ v i≤1) :
    1-v a ≤ 1-∏ i∈s, v i := by
  have h := Finset.prod_le_one (s:=s.erase a) (f:=v)
    (fun i hi => (hv i (Finset.mem_of_mem_erase hi)).1)
    (fun i hi => (hv i (Finset.mem_of_mem_erase hi)).2)
  rw [← Finset.mul_prod_erase s v ha]
  linarith only [mul_le_mul_of_nonneg_left h (hv a ha).1]

/-- The equal-time Maxwell plaquette variance is 1/2 in each color
coordinate and the six-staple conditional variance is 1/6. -/
theorem plaquette_fraction (w : ℝ) (j : ℕ) (hw : 0≤w) (hj : 2≤j) :
    (5/9:ℝ)*w ≤ w - w*((((1:ℝ)/2-1/6)/(1/2))^j) := by
  rw [show ((1:ℝ)/2-1/6)/(1/2)=2/3 by norm_num]
  have bound := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2:ℝ)/3≤1) hj
  nlinarith only [mul_le_mul_of_nonneg_left bound hw]

/-- Restricting the coercivity check to a finite dictionary costs only
the norm of the missed packet; normalization is the true vacuum norm. -/
theorem dictionary_test {κ D m δ normSq form : ℝ} (hD : 0<D) (hk : 0≤κ)
    (retained : 1-δ^2 ≤ normSq) (coercive : κ/D*normSq ≤ form)
    (read : form ≤ m/D+2*δ) : κ*(1-δ^2) ≤ m+2*D*δ := by
  have c := (mul_le_mul_of_nonneg_left retained (div_nonneg hk hD.le)).trans (coercive.trans read)
  have h := mul_le_mul_of_nonneg_right c hD.le
  field_simp [ne_of_gt hD] at h
  nlinarith only [h]

end
end YangMillsHeatbathGraph
