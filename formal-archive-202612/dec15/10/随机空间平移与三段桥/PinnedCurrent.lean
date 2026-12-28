import Mathlib

namespace PinnedCurrent

/-- Polynomial identities behind the replacement of an adjacent edge.
    No commutation of the surrounding two factors is required. -/
theorem slide {R : Type*} [Semiring R] (a b m j : R)
    (hb : Commute b j) (hm : Commute b m) (hj : Commute j m) :
    (a*j)*(b*m) = (a*m)*(b*j) := by
  simp only [mul_assoc]
  rw [← mul_assoc j, ← hb.eq, mul_assoc b, hj.eq, ← mul_assoc b m, hm.eq, mul_assoc]

theorem budget_step (w left right r a old new err : ℝ) (ha : 0 ≤ a)
    (h : new ≤ old - w*a + r*(left+right)*a + err)
    (hw : r*(left+right) ≤ w) :
    new ≤ old + err := by
  linarith [mul_le_mul_of_nonneg_right hw ha]

theorem endpoint_step {t r a old new err : ℝ}
    (h : new ≤ old - a + r*t*a + err)
    (hw : r*(1/t+t) = 1) :
    new + (r/t)*a ≤ old + err := by
  have hw' : r/t + r*t = 1 := by simpa [mul_add, div_eq_mul_inv] using hw
  linarith [congrArg (fun z : ℝ => z*a) hw']

theorem sweep {r a old new err : ℝ} (hr : 0 ≤ r) (hs : 2*r ≤ 1)
    (h₁ : new ≤ old - (1-2*r)*a + err)
    (h₂ : new ≤ 2*r*a + err) :
    new ≤ 2*r*old + err := by
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*r by positivity),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs)]

theorem negative_pair {d last rem pos cost error : ℝ}
    (hp : 0 ≤ pos) (h₁ : -d = last + rem)
    (h₂ : |last - pos| ≤ error) (h₃ : |rem| ≤ cost) :
    d ≤ cost + error := by
  linarith [(abs_le.mp h₂).1, (abs_le.mp h₃).1]

theorem weight_floor {e c : ℝ} (he : 0 ≤ e) (hu : 2*e < 1)
    (hc : -1 ≤ c) (n : ℕ) :
    (1-2*e)^n ≤ (1-e+e*c)^n := by
  exact pow_le_pow_left₀ (by linarith) (by nlinarith) n

theorem accumulated (fuel cost err : ℕ → ℝ) (c : ℝ)
    (hstep : ∀ i : ℕ, fuel (i+1) + c*cost i ≤ fuel i + err i)
    (k : ℕ) :
    fuel k + c * (∑ i ∈ Finset.range k, cost i) ≤
        fuel 0 + (∑ i ∈ Finset.range k, err i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    linarith [hstep k]

#print axioms accumulated
#print axioms slide
#print axioms budget_step
#print axioms endpoint_step
#print axioms sweep
#print axioms negative_pair
#print axioms weight_floor
end PinnedCurrent
