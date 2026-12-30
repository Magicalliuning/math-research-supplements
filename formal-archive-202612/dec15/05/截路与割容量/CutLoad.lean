import Mathlib

/-! Local checks for the cut and preimage argument. -/
namespace CutLoad

/-- The weight per restored edge is controlled by the logarithmic capacity. -/
theorem cap (q z : ℝ) (hq : 0 < q) (h1 : q ≤ 1) (hz : 0 ≤ z) :
    Real.log (1 + z/q) ≤ Real.log (1+z) / q := by
  have H : 0 < 1 + z/q := by positivity
  have I : 0 < 1 + z := by positivity
  have a := Real.log_le_sub_one_of_pos (div_pos H I)
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr I)
  rw [Real.log_div H.ne' I.ne'] at a
  rw [Real.log_inv] at b
  have c := add_le_add (mul_le_mul_of_nonneg_left a hq.le)
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1))
  have zero : q * ((1+z/q)/(1+z)-1) + (1-q)*((1+z)⁻¹-1) = 0 := by
    field_simp
    ring
  rw [zero] at c
  rw [le_div_iff₀ hq]
  linarith only [c]

/-- Count of equal independent packets after rounding down at the destinations. -/
theorem packets {ι : Type*} [Fintype ι] (m x : ι → ℝ) (n a : ℝ)
    (ha : 0 < a) (hn : (Fintype.card ι : ℝ) ≤ n)
    (hm : ∀ i, x i ≤ a/2 * (m i+1)) (hx : a*n ≤ ∑ i, x i) :
    n ≤ ∑ i, m i := by
  have h := hx.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  apply le_of_mul_le_mul_left _ ha
  nlinarith [mul_le_mul_of_nonneg_left hn ha.le]

/-- Negative Rayleigh difference implies a larger disconnection probability
    when an auxiliary edge is restored, in the cross-multiplied formula. -/
theorem reversal (Z E F EF z : ℝ) (hz : 0 < z) (h : E*F < Z*EF) :
    E*(Z+z*F) < Z*(E+z*EF) := by
  nlinarith only [mul_lt_mul_of_pos_left h hz]

/-- Two-terminal parallel reduction and the n-block disconnection identity. -/
theorem parallel (q A : ℝ) (ha : 1 < A) (hq : 0 < q) :
    (1-q/(A-(1-q))) / (q/(A-(1-q))) = (A-1)/q := by
  have H : 0 < A-(1-q) := by linarith
  field_simp
  ring

/-- A nonnegative allocation cannot lower the total load required
    on the neighbourhood of any chosen set of sources. -/
theorem capacity {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ)
    (s : ι → ℝ) (t : κ → ℝ) (c L : ℝ)
    (rows : ∀ i, ∑ j, f i j = c*s i)
    (cols : ∀ j, ∑ i, f i j ≤ L*t j) :
    c*(∑ i, s i) ≤ L*(∑ j, t j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_congr rfl (fun i _ => rows i),
    Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => cols j)

/-- Residual three-point estimate from the two adjacent-edge comparisons. -/
theorem residual (h p T A B : ℝ)
    (h₁ : h*(T-(T+A)*p) ≤ B) (h₂ : h*(T-(T+B)*p) ≤ A) :
    2*h*(1-p)*T ≤ (1+h*p)*(A+B) := by
  linarith only [h₁,h₂]

#print axioms cap
#print axioms packets
#print axioms reversal
#print axioms parallel
#print axioms capacity
#print axioms residual
end CutLoad
