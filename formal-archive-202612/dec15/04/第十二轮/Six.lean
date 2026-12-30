import Mathlib

namespace Six04
open Finset
set_option maxHeartbeats 450000

theorem parity_residual (T Q m v d b : ℝ)
    (hm : m = 5/4*Q-T^2/2) (hv : 8*v=d) (hb : b=T^2-m-2*v) :
    4*b=6*T^2-5*Q-d := by linarith

theorem determinant (r s t a b c x y z : ℝ) :
    r*s*t + 2*(a*b*c-a*x*y-b*y*z-c*x*z)
      -r*(b^2+x^2)-s*(c^2+y^2)-t*(a^2+z^2)
    = (r*s*t+2*a*b*c-r*b^2-s*c^2-t*a^2)
      -(r*x^2+s*y^2+t*z^2+2*(a*x*y+b*y*z+c*z*x)) := by ring

theorem wedge_square (x y z : ℝ) :
    ((x+y+z)^2-(x^2+y^2+z^2))^2/4-2*(x+y+z)*(x*y*z)
      = (x*y)^2+(x*z)^2+(y*z)^2 := by ring

theorem dispersion (r s Q : ℝ) (hp : 0 ≤ r*s)
    (h : 5*Q=4*(r^2+s^2)+2*(r+s)^2) :
    (2*(r+s))^2/5 ≤ Q ∧ Q ≤ 3*(2*(r+s))^2/10 := by
  constructor <;> nlinarith [sq_nonneg (r-s)]

theorem five_same (h k : ℝ) (he : k*((5*h-k)/4)^2=0) : k=0 ∨ k=5*h := by
  rcases mul_eq_zero.mp he with h0 | h0
  · exact Or.inl h0
  · right
    have hh : (5*h-k)/4=0 := sq_eq_zero_iff.mp h0
    linarith

theorem constant5 :
    (5:ℝ)*(5-2+8*Real.sin (Real.pi/(2*5))^2)/16=5*(6-Real.sqrt 5)/16 ∧
    1 < 5*(6-Real.sqrt 5)/16 := by
  rw [Real.sin_sq_eq_half_sub, show 2*(Real.pi/(2*5))=Real.pi/5 by ring,
    Real.cos_pi_div_five]
  constructor
  · ring
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem global_defect (B L W D k : ℝ) (hk : 0 ≤ k)
    (h1 : 36*B ≤ 31*L) (h2 : L ≤ 288*W) (h3 : k*W ≤ D) :
    k/248*B ≤ D := by
  have hi : B ≤ 248*W := by linarith
  linarith [mul_le_mul_of_nonneg_left hi hk]

theorem sum_test {ι : Type} [Fintype ι] (b f : ι → ℝ)
    (h : ∀ i, 0 ≤ b i) (hz : ∑ i, b i = 0) (hs : 0 ≤ ∑ i, f i) :
    ∑ i, ((b i)^2/4-2*f i) ≤ 0 := by
  have he : ∀ i, b i=0 := by
    intro i
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hz i (mem_univ i)
  simp [he, ← mul_sum]
  linarith

#print axioms parity_residual
#print axioms determinant
#print axioms wedge_square
#print axioms dispersion
#print axioms five_same
#print axioms constant5
#print axioms global_defect
#print axioms sum_test
end Six04
