import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Clip
noncomputable section
set_option maxHeartbeats 500000
-- R is a separation in the mark coordinate.  M measures the far endpoint.
theorem low {p M R : ℝ} (p0 : 0 < p) (r0 : 0 ≤ R) :
    M^2 - max 0 (M^2-(max 0 (p-R))^2) ≥ min 1 (M^2/p^2)*(max 0 (p-R))^2 := by
  have h : 0 ≤ max 0 (p-R) := le_max_left _ _
  have g : max 0 (p-R) ≤ p := max_le p0.le (by linarith)
  have a : 0 ≤ M^2/p^2 := by positivity
  have b : (max 0 (p-R))^2 ≤ p^2 := by nlinarith
  have c : M^2/p^2*p^2 = M^2 := div_mul_cancel₀ _ (by positivity)
  have d := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (M^2/p^2)) (sq_nonneg (max 0 (p-R)))
  have e := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (M^2/p^2)) (sq_nonneg (max 0 (p-R)))
  rcases le_total (M^2-(max 0 (p-R))^2) 0 with h0|h0
  · rw [max_eq_left h0]
    linarith only [d,c,mul_le_mul_of_nonneg_left b a]
  · rw [max_eq_right h0]
    linarith only [e]

theorem tail {p M R L : ℝ} (p0 : 0 < p) (m0 : 0 ≤ M) (r0 : 0 ≤ R) (rp : R ≤ p)
    (l0 : 0 ≤ L) :
    max 0 ((min M (p+L))^2-(p-R)^2) ≤
    min 1 (M^2/p^2)*((p+L)^2-(p-R)^2) := by
  have d0 : 0 ≤ (p+L)^2-(p-R)^2 := by nlinarith
  have f : 0 ≤ M^2/p^2 := by positivity
  refine max_le (mul_nonneg (le_min (by norm_num) f) d0) ?_
  rcases le_total p M with h|h
  · have w : 1 ≤ M^2/p^2 := by rw [le_div_iff₀ (by positivity : 0 < p^2)]; nlinarith
    rw [min_eq_left w,one_mul]
    have a : 0 ≤ min M (p+L) := le_min m0 (by positivity)
    nlinarith only [a,min_le_right M (p+L)]
  · have w : M^2/p^2 ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < p^2)]; nlinarith
    rw [min_eq_right w, min_eq_left (show M ≤ p+L by linarith)]
    linarith only [div_mul_cancel₀ (M^2) (show p^2 ≠ 0 by positivity),
      mul_le_mul_of_nonneg_right w (sq_nonneg (p-R)),
      mul_le_mul_of_nonneg_left (show p^2 ≤ (p+L)^2 by nlinarith) f]

theorem margin {p M L D : ℝ} (p0 : 0 < p) (pu : p ≤ 27) (mu : M^2 ≤ 28^2)
    (mg : 0.0001 ≤ L-D) :
    min 1 (M^2/p^2) * (L-D) ≥ M^2/10000000 := by
  have a : M^2/784 ≤ min 1 (M^2/p^2) := by
    refine le_min (by linarith) ?_
    rw [le_div_iff₀ (by positivity : 0 < p^2)]
    nlinarith only [mul_le_mul_of_nonneg_right (show p^2 ≤ 784 by nlinarith) (sq_nonneg M)]
  linarith only [mul_le_mul a mg (by norm_num : (0:ℝ) ≤ 0.0001)
    (le_trans (by positivity) a),sq_nonneg M]

theorem monotone {q p z : ℝ} (hp : 0 < p) (hq : p ≤ q) (hz : 0 ≤ z) :
    q*(max 0 (p-z))^2 ≤ p*(max 0 (q-z))^2 := by
  rcases le_total p z with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    simpa using mul_nonneg hp.le (sq_nonneg (max 0 (q-z)))
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr (h.trans hq))]
    linarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ p*q-z^2 by nlinarith)]

theorem spread {a b c : ℝ} (s : a+b+c=1) :
    (a*b+a*c+b*c)*(0.0108:ℝ) ≤ 0.06^2 := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),
    congrArg (fun x : ℝ => x^2) s]

#print axioms low
#print axioms tail
#print axioms margin
#print axioms monotone
#print axioms spread
end
end Clip
