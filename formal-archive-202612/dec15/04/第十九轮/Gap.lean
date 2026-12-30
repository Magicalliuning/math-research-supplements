import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Gap04
set_option maxHeartbeats 450000
theorem incidence (p P : ℝ) :
    (p^2+p+1-p)*(p^6*P-2*p^4+2*p^2-1) - (p^2+1)*(p+1)*(p-1)
      = (p^2+1)*(p^6*P-2*p^4+p^2) := by ring

theorem force_coefficients (p a b c d : ℝ)
    (he : (p*a+c)+(p*b+d)=0) (hs : 2*(p*a+c)+(p*b+d)=0) :
    c= -p*a ∧ d= -p*b := by constructor <;> linarith

theorem central_parseval (p : ℝ) :
  (p-1)^4+(p-1)*(p-1)^2 = p*(p-1)^3 := by ring

theorem per_term (s x y : ℝ) :
  (2*s*x+s^2*y)^2 = 4*s^2*x^2+4*s^3*x*y+s^4*y^2 := by ring

theorem deficit (p w C : ℝ) (hp : 5 ≤ p)
    (hw : w*(2*p-1)^2=p^2*(p-1)^3)
    (hc : C ≤ -6*w) : C < -(3/2)*(p-1)^3 := by
  have h1 : 0 < (p-1)^3 := by exact pow_pos (by linarith) _
  have h2 : 0 < (2*p-1)^2 := by exact pow_pos (by linarith) _
  have ht : (2*p-1)^2 < 4*p^2 := by nlinarith
  have hu := mul_lt_mul_of_pos_right ht h1
  have hl : (p-1)^3 < 4*w := by
    apply lt_of_mul_lt_mul_right _ h2.le
    linarith
  linarith

theorem local_sign (p t c b d : ℝ) (hp : 5 ≤ p)
    (ht : 0 < t) (ht1 : t ≤ 1) (ht2 : 8*p^2*t ≤ 1)
    (hc : c < -(3/2)*(p-1)^3) (hb : b ≤ 8*p*(p-1)^4) (hd : d ≤ 4*p*(p-1)^4) :
    c + b*t + d*t^2 < 0 := by
  have hpos : 0 < p-1 := by linarith
  have hb' := mul_le_mul_of_nonneg_right hb ht.le
  have hd' := mul_le_mul_of_nonneg_right hd (sq_nonneg t)
  have hu : t^2 ≤ t := by nlinarith
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*p*(p-1)^4 by
    have : 0 ≤ p := by linarith
    positivity)
  have hw : 8*p*(p-1)*t ≤ 1 := by nlinarith
  have hx := mul_le_mul_of_nonneg_right hw (pow_pos hpos 3).le
  linarith

theorem global_sign (p : ℝ) (hp : 5 ≤ p) :
    2*(4/5)^2*p^3 < (19/10)^2*(p-1)^3 := by
  have hl : (4/5)*p ≤ p-1 := by linarith
  have hz : 0 < p := by linarith
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ 4/5*p) hl 3
  linarith [pow_pos hz 3]

theorem root_bound (p : ℝ) (hp : 5 ≤ p) :
    16*p^4 ≤ 9*(2*p-1)*p^3 := by
  have h : 0 ≤ 2*p-9 := by linarith
  have hz : 0 < p := by linarith
  linarith [mul_nonneg (pow_pos hz 3).le h]

end Gap04
#print axioms Gap04.incidence
#print axioms Gap04.force_coefficients
#print axioms Gap04.central_parseval
#print axioms Gap04.per_term
#print axioms Gap04.deficit
#print axioms Gap04.local_sign
#print axioms Gap04.global_sign
#print axioms Gap04.root_bound
