import Mathlib

namespace MovingProbe

noncomputable def ramp (x : ℝ) := x / (1+x)
noncomputable def window (x : ℝ) := x / (1+x)^2

theorem advance (a x y : ℝ) (ha : 1 < a) (hx : 0 ≤ x) (hy : a*x ≤ y) :
    (a-1) * window x ≤ a * (ramp y - ramp x) := by
  have h : 0 < a := by linarith
  have hy0 : 0 ≤ y := (mul_nonneg h.le hx).trans hy
  have h1 : 0 < 1+x := by positivity
  have h2 : 0 < 1+y := by positivity
  have he : ramp y - ramp x = (y-x) / ((1+y)*(1+x)) := by
    unfold ramp
    field_simp
    ring
  rw [he]
  unfold window
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ a+x by positivity),
    mul_nonneg (sq_nonneg (a-1)) hx]

theorem budget (a : ℝ) (ha : 1 < a) (x : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, a * x j ≤ x (j+1)) (N : ℕ) :
    (a-1) * ∑ j ∈ Finset.range N, window (x j) ≤ a := by
  have h : 0 < a := by linarith
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range N, a * (ramp (x (j+1)) - ramp (x j)) :=
      Finset.sum_le_sum fun j _ => advance a _ _ ha (hx j) (hy j)
    _ = a * (ramp (x N) - ramp (x 0)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => ramp (x j))]
    _ ≤ a := by
      have h0 : 0 ≤ ramp (x 0) := div_nonneg (hx 0) (by linarith [hx 0])
      have hn : ramp (x N) ≤ 1 := (div_le_iff₀ (by linarith [hx N] : 0 < 1 + x N)).mpr
        (by linarith)
      exact mul_le_of_le_one_right h.le (by linarith)

theorem reciprocal (t : ℝ) (ht : 0 < t) :
    1 / (window t)^2 ≤ 16 * (1 / t^2 + t^2) := by
  unfold window
  field_simp
  rcases le_total t 1 with h | h
  · have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+t) (show 1+t ≤ 2 by linarith) 4
    nlinarith [show 0 ≤ t^4 by positivity]
  · have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+t) (show 1+t ≤ 2*t by linarith) 4
    nlinarith

theorem band_cost (p c b r : ℝ) (hc : 0 < c) (hb : 0 < b)
    (hp : b ≤ p) (hu : p ≤ c*(r + b/(2*c))) : b/(2*c) ≤ r := by
  have h : c * (b / (2*c)) = b/2 := by field_simp
  rw [mul_add, h] at hu
  apply (div_le_iff₀ (by positivity : 0 < 2*c)).mpr
  nlinarith

end MovingProbe
#print axioms MovingProbe.advance
#print axioms MovingProbe.budget
#print axioms MovingProbe.reciprocal
#print axioms MovingProbe.band_cost
