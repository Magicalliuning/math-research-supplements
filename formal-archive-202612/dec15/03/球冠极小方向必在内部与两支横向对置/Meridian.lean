import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Meridian

theorem trim :
    (12/5:ℝ) < 10*(66/100:ℝ)^2 - 1 - 5*(66/100:ℝ)^4 ∧
    (39/100:ℝ)^2+(224/1000:ℝ)^2 < 1/4 ∧
    (4/5:ℝ)*(1+(39/100:ℝ)^2+(224/1000:ℝ)^2) <
      (998/1000-(224/1000:ℝ)*(6/100))^2 ∧
    (998/1000:ℝ)^2+(6/100:ℝ)^2 < 1 := by norm_num

theorem weight (l r : ℝ) :
    (r^3-l^3)/3 - ((l+r)/2)*((r^2-l^2)/2) = (r-l)^3/12 := by ring

theorem gap (t : ℝ) (ht : 39/100 ≤ t) :
    11 * (119/100) * (5/2) * (332/100) * t <
      (49/10)*(8*t-146/1000)^2 := by
  nlinarith [sq_nonneg (t-39/100)]

theorem scaled (A a d t z W : ℝ) :
    ((a*t*A) * (1+z) - d*(W-t*A*z)) =
    A*t*(a+(a+d)*z)-d*W := by ring

theorem mean :
    (11/12:ℝ) < 2*((5/2:ℝ)^2+3*(5/2)+9)/(9*(5/2+3)) ∧
    2*((5/2:ℝ)^2+3*(5/2)+9)/(9*(5/2+3)) < 92/100 ∧
    (394/100:ℝ) - 3*(11/12) = 119/100 ∧ (306/100:ℝ)-2*(4/5) = 146/100 := by
  norm_num

theorem collision (s h : ℝ) (hs : 0 ≤ s) (hd : s ≤ 6/100)
    (hh : h ≤ 224/1000) : s*h ≤ 6/100*(224/1000) := by
  nlinarith

theorem cone (r m k d e : ℝ) (hr : -1 ≤ r) (hm : 0 ≤ m) (hk : 0 < k)
    (h : k*(d+e) = (1+r)*m) (he : e ≤ 224/1000) : -(224/1000) ≤ d := by
  have h1 : 0 ≤ k*(d+e) := h.symm ▸ mul_nonneg (by linarith : 0 ≤ 1+r) hm
  linarith [(nonneg_of_mul_nonneg_right h1 hk)]

theorem shear (U a d t k c : ℝ) (hc : c*t = k+d) :
    -U*d - d*(-U) - c*(-U*t - t*(-U)) = 0 ∧
    a*k - d*(-a) - c*(0-t*(-a)) = 0 := by
  constructor
  · ring
  · linarith [congrArg (fun n : ℝ => a*n) hc]

theorem outsidePlane :
    let U : ℝ := 5/2
    let t : ℝ := 2/5
    let d : ℝ := 1/10
    let c : ℝ := 3/4
    (-U*d - c*(-U*t-t*(-U))) ≠ 0 ∧
    -U*d-d*(-U)-c*(-U*t-t*(-U)) = 0 ∧
    12/5*(1/5)-d*(-12/5)-c*(0-t*(-12/5)) = 0 := by norm_num

#print axioms shear
#print axioms outsidePlane
#print axioms trim
#print axioms weight
#print axioms gap
#print axioms scaled
#print axioms mean
#print axioms collision
#print axioms cone
end Meridian
