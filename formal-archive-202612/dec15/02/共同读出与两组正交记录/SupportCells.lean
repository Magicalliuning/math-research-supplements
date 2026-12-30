import Mathlib
namespace SupportCells

theorem marked (x y t : ℝ) :
    x^2+y^2-2*t*x*y =
    (1-t^2)*(x^2+y^2)-2*t*(1-t)*x*y+t^2*(x-y)^2 := by ring

theorem one (x y t : ℝ) :
    x^2+y^2-2*t*x*y = (1-t^2)*y^2+(x-t*y)^2 := by ring

theorem neither (x y t : ℝ) :
    x^2+y^2-2*t*x*y = (1-t)*(x^2+y^2)+t*(x-y)^2 := by ring

theorem balance (t g S j : ℝ) :
    let m := (2-t-t^2)/4
    (1-t^2)*g-m*(2*g-S)-2*t*(1-t)*j =
      (m+t*(1-t)/2)*S-2*t*(1-t)*(j-(g-S)/4) := by
  dsimp
  ring

theorem residual (x y : ℝ) :
    (x-y)^2-91/100*x^2+91/9*y^2=(3/10*x-10/3*y)^2 := by ring

theorem joint (t : ℝ) (hl : 3/8 ≤ t) (hu : t ≤ 77/200) :
    let m := (2-t-t^2)/4
    (1-t)*(91/100*(1-t/2)^2-3*t/2) ≥ 1/125 ∧
    m+t*(1-t)/2-91/18*(1-t)*t^2 ≥ 1/100 := by
  dsimp
  constructor
  · have h : 3/200 ≤ 91/100*(1-t/2)^2-3*t/2 := by nlinarith
    exact le_trans (by norm_num : (1:ℝ)/125 ≤ (123/200)*(3/200)) (mul_le_mul (by linarith) h (by norm_num) (by linarith))
  · have h : (1-t)*t^2 ≤ 5/8*(77/200)^2 := by
      apply mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (by norm_num)
    nlinarith

theorem deduction (t g S j u R F : ℝ) (hl : 3/8 ≤ t) (hu : t ≤ 77/200)
    (hs : 0 ≤ S) (hj : j-(g-S)/4 ≤ 3/4*u) (he : 0 ≤ u)
    (hr : 91/100*(1-t/2)^2*u-91/18*t^2*S ≤ R)
    (hf : (1-t^2)*g-((2-t-t^2)/4)*(2*g-S)-2*t*(1-t)*j+(1-t)*R ≤ F) :
    u/125+S/100 ≤ F := by
  have hp := joint t hl hu
  dsimp at hp
  have h1 := mul_le_mul_of_nonneg_right hp.1 he
  have h2 := mul_le_mul_of_nonneg_right hp.2 hs
  have h3 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-t by linarith)
  have h4 := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*t*(1-t) by nlinarith)
  linarith only [h1,h2,h3,h4,hf,balance t g S j]

#print axioms marked
#print axioms one
#print axioms neither
#print axioms balance
#print axioms residual
#print axioms joint
#print axioms deduction
end SupportCells
