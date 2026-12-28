import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Chord

theorem weights {q u v : ℝ} (h : 0 ≤ q) (k : q ≤ 1)
    (hu : u < 15/100) (hv : v < 15/100) :
    q*u+(1-q)*v < 15/100 := by
  by_cases z : q = 0
  · simpa [z] using hv
  · have hq : 0 < q := lt_of_le_of_ne h (Ne.symm z)
    nlinarith [mul_pos hq (sub_pos.mpr hu),
      mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hv.le)]

theorem obtuse {q x y c : ℝ} (h : 0 < q) (k : q < 1)
    (hx : 0 < x) (hy : 0 < y)
    (u : q*x - (1-q)*c*y < x/3) (v : (1-q)*y - q*c*x < y/3) :
    0 < c ∧ x*y < 3*c^2*x*y + c*(x^2+y^2) := by
  have hc : 0 < c := by
    by_contra! hn
    have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k.le)
      (mul_nonpos_of_nonpos_of_nonneg hn hy.le)
    have b := mul_nonpos_of_nonneg_of_nonpos h.le
      (mul_nonpos_of_nonpos_of_nonneg hn hx.le)
    rcases le_total q (1/2) with l|l
    · nlinarith [mul_nonneg (sub_nonneg.mpr l) hy.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr l) hx.le]
  have a := mul_pos (sub_pos.mpr u) (add_pos hy (mul_pos hc hx))
  have b := mul_pos (sub_pos.mpr v) (add_pos hx (mul_pos hc hy))
  exact ⟨hc, by linarith only [a,b]⟩

theorem cosineBound {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (r : x^2+y^2 ≤ (224/100)*x*y)
    (hc : 0 < c) (p : x*y < 3*c^2*x*y + c*(x^2+y^2)) : 31/100 < c := by
  by_contra! e
  have a := mul_le_mul_of_nonneg_right e (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have b := mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self hc.le e) (mul_pos hx hy).le
  linarith only [a,b,r,p,mul_pos hx hy]

theorem otherSide {q x y c : ℝ} (h : 0 < q) (k : q < 1)
    (hx : 0 < x) (hy : 0 < y) (r : y < 2*x)
    (u : q*x - (1-q)*c*y ≤ 0) (v : (1-q)*y - q*c*x < y/3) :
    1/2 < c := by
  by_contra! e
  have a := mul_le_mul_of_nonneg_right e (mul_pos (sub_pos.mpr k) hy).le
  have b := mul_le_mul_of_nonneg_right e (mul_pos h hx).le
  have w : q < 1/2 := by
    have l := mul_lt_mul_of_pos_left r (sub_pos.mpr k)
    by_contra! s
    nlinarith [mul_nonneg (sub_nonneg.mpr s) hx.le]
  nlinarith [mul_pos (sub_pos.mpr w) hy]
#print axioms weights
#print axioms obtuse
#print axioms cosineBound
#print axioms otherSide
end Chord
