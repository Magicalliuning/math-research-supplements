import Mathlib
namespace TwoWayPrice

theorem charge (g alpha q : ℝ) (hg : 952/1000 < g) (ha : alpha ≤ 17/4)
    (pos : 0 ≤ q) (test : (2+g/2)^2 ≤ q*alpha) : 144/100 < q := by
  nlinarith [mul_le_mul_of_nonneg_left ha pos, sq_nonneg (g-952/1000)]

theorem test_split (s γ δ τ D ε x y : ℝ)
    (stage : s = 1+4*γ+τ) (prod : s*τ = 2) :
    (2*(s+ε)-D)*y^2 + D*x^2 + (s+ε)*(τ*x)^2 -
    (2*y^2+4*x*(τ*x)+γ*((x+y)^2+4*y^2)-δ/2*(x-y)^2) =
    ε*(2*y^2+τ^2*x^2)+(D-2*(γ+τ))*(x^2-y^2)+(γ+δ/2)*(x-y)^2 := by
  linear_combination (2*y^2)*stage + (τ*x^2)*prod

theorem contact (d L : ℝ)
    (test : ∀ x y : ℝ, 0 ≤ d*(x^2-y^2)+L*(x-y)^2) : d = 0 := by
  have h' := test ((-1-L+d)/2) ((-1-L-d)/2)
  nlinarith only [h', sq_nonneg d]

theorem gap (s γ δ τ g alpha base D ε A : ℝ)
    (hγ : 952/1000 < γ) (hu : γ < 954/1000)
    (ht : τ^2 ≤ 15/100) (ht' : τ < 385/1000) (hd : δ < 31/100)
    (hg : γ ≤ g) (ha : alpha ≤ s-g) (hb : 144/100 < base)
    (eqn : D = base + (s+ε-alpha+g) - A)
    (he : 0 ≤ ε)
    (test : 0 ≤ ε*(2+τ^2/4)-3/4*(D-2*(γ+τ))+(γ+δ/2)/4) :
    666/1000 < (D-2*(γ+τ)) - ε + A ∧
      (A ≤ 0 → 172/1000 < ε) := by
  have hq : 666/1000 < (D-2*(γ+τ)) - ε + A := by linarith
  refine ⟨hq, fun hA => ?_⟩
  linarith only [hq,hA,test,mul_le_mul_of_nonneg_left ht he,hd,hu]

#print axioms charge
#print axioms test_split
#print axioms contact
#print axioms gap
end TwoWayPrice
