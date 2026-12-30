import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Trunk
noncomputable def J (z c : ℝ) := c*z^2/2 + (c-4)*z^3/3-z^4
noncomputable def H (z : ℝ) := z^2/2+z^3/3
noncomputable def G (z : ℝ) := (121/100)*z^2/2+(121/100-2)*z^3/3-z^4/2
noncomputable def L (t : ℝ) := (27+27*t+9*t^2+t^3)/27
noncomputable def W (z : ℝ) := 6*z^2+8*z^3+3*z^4

theorem chord (x : ℝ) :
    (4*(1/3:ℝ)^3+3*(1/3:ℝ)^4) - (4*(-1:ℝ)^3+3*(-1:ℝ)^4) = 32/27 ∧
    W (1/3) = W (-1) ∧
    1-W (x/3) = (1-x)*L x := by
  unfold L W
  constructor
  · norm_num
  constructor <;> ring

theorem scaled (x c : ℝ) :
    18*c*3000*x^2+4*(3*c-12000)*x^3-12*x^4 =
     12*3000^4*J (x/3000) (c/1000) := by
  unfold J
  ring

theorem depth (t : ℝ) (ht : 17/20 ≤ t) : L (17/20) ≤ L t := by
  have h2 : (17/20:ℝ)^2 ≤ t^2 := by nlinarith
  have h3 : (17/20:ℝ)^3 ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ t)]
  unfold L
  linarith

theorem radial (p r s t u : ℝ) (hp : 0 < p) (_hr : 0 ≤ r)
    (hs : 0 < s) (ht : t < 1) (hu : 0 ≤ u)
    (h : p ≤ r ∨ s*(1-t)*(p-r)^2 ≤ u*p) :
    s*((1-t)*p-2*(1-t)*r) ≤ u := by
  rcases h with h | h
  · have hh : (1-t)*(p-2*r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hh]
  · apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_nonneg (mul_nonneg hs.le (show 0 ≤ 1-t by linarith)) (sq_nonneg r)]

theorem costs :
    (27/64-17/60:ℝ) < (11/100)*(27/64+17/20) ∧
    0 < L (17/20) ∧
    48*(H (27/64)-H (1/3))/L (17/20)+2*(1-17/20)/(1+17/60) < 1282/1000 ∧
    48*(G (27/64)-G (1/3))/L (17/20)+2*(1-17/20)*(121/100-2*17/60)/(1+17/60) < 623/1000 ∧
    (81/4:ℝ)*(G (27/64)-G (1/3)) < 421/1000 := by
  unfold L H G
  norm_num

theorem bootstrap (m v : ℝ) (hv : 67*m/100 ≤ v)
    (h : v ≤ (1282/1000)*(1+11*m/100)) :
    m < 25/10 ∧ m-2*(17/20) < 121/100 := by constructor <;> linarith

theorem two (w t d s : ℝ) (hl : 1 ≤ t) (hd : d < 1)
    (hs : t*(t-d)+s^2 ≤ w*s) (hw : 0 ≤ w) :
    0 < s ∧ s ≤ w ∧ 4*(1-d) ≤ w^2 := by
  have ht : 1-d ≤ t*(t-d) := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ t+1-d by linarith)]
  have hh : 0 < w*s := by nlinarith
  have hs' : 0 < s := pos_of_mul_pos_right hh hw
  refine ⟨hs',?_,?_⟩
  · apply le_of_mul_le_mul_right _ hs'
    nlinarith
  · nlinarith [sq_nonneg (w-2*s)]

theorem tilted (w k d : ℝ) (hw : 0 < w) (hu : w ≤ 5/2)
    (hk : w*k = 1-d) (hd : d < 1) (h : 4*(1-d) ≤ w^2) :
    0 < k ∧ k ≤ 625/1000 ∧ 4*k ≤ w := by
  have hx : 4*k ≤ w := by
    apply le_of_mul_le_mul_left _ hw
    nlinarith
  have hp : 0 < k := pos_of_mul_pos_right (show 0 < w*k by linarith) hw.le
  exact ⟨hp,by linarith,hx⟩

theorem terminal (w d : ℝ) (hw : 0 ≤ w) (hu : w ≤ 63/100)
    (h : 4*(1-d) ≤ w^2) :
    9/10 < d ∧ w^2 < 27/64 := by constructor <;> nlinarith

theorem regress :
    (1 - 10*(195/1000:ℝ)^2+5*(195/1000:ℝ)^4) >
       (5*(195/1000:ℝ)-10*(195/1000:ℝ)^3+(195/1000:ℝ)^5)/2 ∧
    (421/1000:ℝ)*(81/64) < 63/100 ∧
    (67/100:ℝ)*(81/64) < 17/20 ∧
    (814/1000:ℝ)*3 < 5/2 ∧
    (1/2:ℝ)+6/100 < 998/1000 ∧
    (866026:ℝ)^2 > 3*1000000^2/4 ∧
    (3/8:ℝ)^2+27/64 = (3/4:ℝ)^2 ∧
    (3/8:ℝ)*(3/4)+27/64*2/3 = (3/4:ℝ)^2 := by norm_num
#print axioms chord
#print axioms scaled
#print axioms depth
#print axioms radial
#print axioms costs
#print axioms bootstrap
#print axioms two
#print axioms tilted
#print axioms terminal
#print axioms regress
end Trunk
