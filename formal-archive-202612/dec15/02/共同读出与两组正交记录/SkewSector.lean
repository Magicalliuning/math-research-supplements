import Mathlib
namespace SkewSector

theorem forced (t u h a b m : ℝ) (ht : t < 1) (hh : 0 < h)
    (he : t*(-h*b)*(1-(1-t)*u)-(1-t)*h*m = -h*b)
    (ha : h*a=(1-u)*h*b) :
    a=(1-u)*b ∧ m=(1+t*u)*b := by
  constructor
  · apply mul_left_cancel₀ hh.ne'
    linear_combination ha
  · have hp : 0 < (1-t)*h := by exact mul_pos (by linarith) hh
    apply mul_left_cancel₀ hp.ne'
    linear_combination -he

theorem normal (u h t : ℝ) (hs : h^2=u*(1-u)) :
    (1-u)*(1-(1-t)*u)+(1-t)*h^2 = 1-u ∧
    -(1-t)*h*(1-u)-(1-(1-t)*(1-u))*h = -h ∧
    t*(1-t)*h^2+(1+t*u)*(1-(1-t)*(1-u)) = t+u := by
  rw [hs]
  constructor
  · ring
  constructor <;> ring

theorem energies (t u h : ℝ) (hs : h^2=u*(1-u)) :
    (t*(1-u))^2+2*(t*h)^2+(1+t*u)^2 = 1+t^2+2*t*u ∧
    (1-u)^2+2*h^2+(t+u)^2 = 1+t^2+2*t*u ∧
    t*(1-u)^2+2*t*h^2+(1+t*u)*(t+u) = 2*t+(1+t^2)*u := by
  simp only [mul_pow,hs]
  constructor
  · ring
  constructor <;> ring

theorem paired (t c z : ℝ) (hz : z^2=1-c^2) :
    ((Real.sqrt 3*(1+t)*(1+c)+(1-t)*z)^2+
     (Real.sqrt 3*(1+t)*(1-c)+(1-t)*z)^2)/4 =
      3*(1+t)^2-(1+4*t+t^2)*z^2+Real.sqrt 3*(1-t^2)*z := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((1+t)^2*(1+c^2)/2)*hr + (3/2*(1+t)^2)*hz

theorem difference (t z : ℝ) (ht : 0 ≤ t) :
   let l := (2-t-t^2)/4
   2*(1+t^2+2*t*(1-z^2))-2*t*(2*t+(1+t^2)*(1-z^2)) -
    l*(3*(1+t)^2-(1+4*t+t^2)*z^2+Real.sqrt 3*(1-t^2)*z) =
    l*((1+t)^2*(2-3*t)/(2+t)+(2+t-2*t^2+t^3)/(2+t)*z^2-Real.sqrt 3*(1-t^2)*z) := by
  dsimp
  have hp : 0 < 2+t := by linarith
  field_simp
  ring

theorem margin (t z : ℝ) (hl : 48/125 ≤ t) (hu : t ≤ 77/200) (hz : 0 ≤ z) :
    (2-t-t^2)/4*((1+t)^2*(2-3*t)/(2+t)+(2+t-2*t^2+t^3)/(2+t)*z^2-
      Real.sqrt 3*(1-t^2)*z) ≥ 9/500 := by
  have hp : 0 < 2+t := by linarith
  have ha : 67/100 ≤ (1+t)^2*(2-3*t)/(2+t) := by
    rw [le_div_iff₀ hp]
    have h1 : (173/125:ℝ)^2 ≤ (1+t)^2 := by nlinarith
    have h2 : (169:ℝ)/200 ≤ 2-3*t := by linarith
    linarith only [mul_le_mul h1 h2 (by norm_num) (sq_nonneg _),hu]
  have hb : 89/100 ≤ (2+t-2*t^2+t^3)/(2+t) := by
    rw [le_div_iff₀ hp]
    have h3 : (48/125:ℝ)^3 ≤ t^3 := by gcongr
    nlinarith
  have hc : Real.sqrt 3*(1-t^2) ≤ 37/25 := by
    have hr : Real.sqrt 3 ≤ 1733/1000 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
    have h4 : 0 ≤ 1-t^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hr h4]
  have h5 : 1/20 ≤ (1+t)^2*(2-3*t)/(2+t)+(2+t-2*t^2+t^3)/(2+t)*z^2-
      Real.sqrt 3*(1-t^2)*z := by
    nlinarith only [ha,mul_le_mul_of_nonneg_right hb (sq_nonneg z),
      mul_le_mul_of_nonneg_right hc hz,sq_nonneg (89*z-74)]
  have h6 : 9/25 ≤ (2-t-t^2)/4 := by nlinarith
  exact le_trans (by norm_num : (9:ℝ)/500 ≤ 9/25*(1/20)) (mul_le_mul h6 h5 (by norm_num) (by linarith))

theorem pay (t u : ℝ) (hl : 48/125 ≤ t) (hu : t ≤ 77/200) (hh : u ≤ 1) :
    2*(1+t^2+2*t*u)/250 ≤ (9:ℝ)/500 ∧
      2*t^2*u*(1-u)/5 ≤ (9:ℝ)/500 := by
  constructor
  · nlinarith
  · have hx : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (2*u-1)]
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg t)]

#print axioms forced
#print axioms normal
#print axioms energies
#print axioms paired
#print axioms difference
#print axioms margin
#print axioms pay
end SkewSector
