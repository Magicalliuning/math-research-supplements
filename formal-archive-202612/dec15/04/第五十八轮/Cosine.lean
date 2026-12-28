import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Cosine58

theorem branch (phi x y z : ℝ) (hy : 0 ≤ y) (hz : -(y/4) ≤ z)
    (hp : 809/500 ≤ phi) (hu : phi ≤ 3) :
    19/250*y^2 ≤ 3/250*(x+2*y+2*z)^2 + 89/5000*(x-phi*y+(phi-1)*z)^2 := by
  let a := x+2*y+2*z
  let b := x-phi*y+(phi-1)*z
  have h : 1309/400*y ≤ a-b := by
    dsimp [a,b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z+y/4 by linarith),
      mul_nonneg (sub_nonneg.mpr hp) hy]
  have hl := pow_le_pow_left₀ (show 0 ≤ 1309/400*y by linarith) h 2
  change 19/250*y^2 ≤ 3/250*a^2+89/5000*b^2
  nlinarith [sq_nonneg (60*a+89*b), sq_nonneg y]

theorem readout (b x : ℝ) (hu : b ≤ 1/20)
    (he : (x-b/26)^2 ≤ 7/26*24*b*(1-b/26)) : -(4/7) ≤ x ∧ x ≤ 4/7 := by
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (x-b/26+4/7), sq_nonneg b]
  · by_contra! h
    nlinarith [sq_nonneg (x-b/26-(4/7-1/520)), sq_nonneg b]

theorem convert (t x : ℝ) (hl : 1/26 ≤ t) (hu : t ≤ 20/519)
    (hx : -(4/7) ≤ x) (hy : x ≤ 4/7) :
    2/125 ≤ t*(1-x) ∧ t*(1-x) ≤ 1/16 ∧ (1+24*t)/25 ≤ 77/1000 := by
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hy)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)]
  · linarith

theorem epsilon (t b : ℝ) (hl : 1/26 ≤ t) (hu : t ≤ 20/519) (hb : b ≤ 1/20) :
    24*b*t^2/25 ≤ 72/1000000 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg t), pow_le_pow_left₀
    (show 0 ≤ t by linarith) hu 2]

theorem sigma (t a s : ℝ) (hl : 1/26 ≤ t) (hu : t ≤ 20/519)
    (ha : 0 ≤ a) (hb : a ≤ 1/16)
    (hs : (1-t)^2/25+2*t*a-72/1000000 ≤ s)
    (hs' : s ≤ (1-t)^2/25+2*t*a+72/1000000) :
    369/10000+a/13 ≤ s ∧ s ≤ 42/1000 := by
  constructor
  · nlinarith [sq_nonneg (t-20/519),mul_nonneg (sub_nonneg.mpr hl) ha]
  · nlinarith [pow_le_pow_left₀ (show 0 ≤ 1-t by linarith)
      (show 1-t ≤ 1-1/26 by linarith) 2, mul_nonneg (sub_nonneg.mpr hu) ha]

theorem xi (x : ℝ) (hx : x^2 ≤ 72/1000000*(42/1000)) :
    x ≤ 174/100000 := by
  by_contra! h
  nlinarith [sq_nonneg (x-174/100000)]

theorem flat_line (a : ℝ) (ha : 2/125 ≤ a) :
    1/50000 < 219/100*(369/10000+a/13)+38/250*a-77/1000*(1+3*a)-522/100000 := by
  linarith

theorem binary_error : (2/25-49/625+2/25000)*(1/25+1/25000)
    + 25*(1/25+1/25000)/625+1/25000 < (172/100000 : ℝ) := by norm_num

theorem binary_line (a : ℝ) (ha : 0 ≤ a) :
    1/50000 < 219/100*(24/625+a/25-(2+1/25)/25000)
        +38/250*a-49/625*(1+3*a)-3*(172/100000) := by linarith

#print axioms branch
#print axioms readout
#print axioms convert
#print axioms epsilon
#print axioms sigma
#print axioms xi
#print axioms flat_line
#print axioms binary_error
#print axioms binary_line
end Cosine58
