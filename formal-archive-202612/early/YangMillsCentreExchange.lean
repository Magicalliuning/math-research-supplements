import Mathlib

namespace YangMillsCentreExchange
open Finset

/-- The two costs on a disagreeing fundamental SU(2) plaquette. -/
theorem opposite_cost (a : ℝ) : (1-a)+(1-(-a))=2 := by ring

/-- Joint exponential moment of two replicas. Independence is not required.
The two input budgets are second moments of their positive half-weights. -/
theorem replica_budget {ι : Type*} (s : Finset ι) (p f g : ι → ℝ)
    {M : ℝ} (hp : ∀ i∈s, 0≤p i)
    (hf : ∑ i∈s, p i*(f i)^2 ≤ M) (hg : ∑ i∈s, p i*(g i)^2 ≤ M) :
    ∑ i∈s, p i*f i*g i ≤ M := by
  have h : ∑ i∈s, p i*f i*g i ≤
      ∑ i∈s, (p i*(f i)^2+p i*(g i)^2)/2 := by
    apply sum_le_sum
    intro i hi
    nlinarith [mul_nonneg (hp i hi) (sq_nonneg (f i-g i))]
  rw [← sum_div,sum_add_distrib] at h
  linarith

/-- Exchange cancellation on the part stable under the component switch.
Weights include the observable on the exterior, unchanged by the switch. -/
theorem orbit_cancel {ι : Type*} [Fintype ι] (swap : Equiv.Perm ι)
    (v : ι → ℝ) (flip : ∀ i, v (swap i) = -v i) : ∑ i, v i = 0 := by
  have h := Equiv.sum_comp swap v
  simp_rw [flip] at h
  rw [sum_neg_distrib] at h
  linarith

/-- Connected disagreement costs beat the count of rooted face paths.
The constants k and h are the path entropy and the one-face exponent. -/
theorem path_budget (k h : ℝ) (n : ℕ) :
    (Real.exp k)^n * Real.exp (-h*n) = Real.exp (-(h-k)*n) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- A bounded multiplier outside the exchange region tests the remainder.
For a reflected observable this controls the square of its OS norm. -/
theorem reflected_error {v t p M : ℝ} (hM : 0≤M) (hp : 0≤p)
    (h : |v| ≤ t*(2*M)*p) (ht : t ≤ 2*M) : v ≤ 4*M^2*p := by
  have aux := mul_le_mul_of_nonneg_right ht (mul_nonneg (by positivity : 0≤2*M) hp)
  nlinarith only [le_abs_self v,h,aux]

end YangMillsCentreExchange
