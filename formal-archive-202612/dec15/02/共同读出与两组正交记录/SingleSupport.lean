import Mathlib
namespace SingleSupport

theorem stationary (a b : ℝ) (h : ∀ z : ℝ, 0 ≤ a*z^2-2*b*z) : b = 0 := by
  have ha : 0 ≤ a := by linarith [h 1, h (-1)]
  have hp : 0 < 1+a := by linarith
  have k := h (b/(1+a))
  field_simp at k
  nlinarith [mul_nonneg ha (sq_nonneg b)]

theorem forced (s t k h : ℝ) (ht : s*t=2)
    (ha : (2+k)*(1-t)/2+h=0) (hi : k/2+h=0) :
    k=s-2 ∧ h=-(s-2)/2 ∧ (2-k)*(1-t)/2-h=2*(1-t) := by
  have hn : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have he : k=s-2 := by
    apply mul_right_cancel₀ hn
    linear_combination -2*ha+2*hi-ht
  exact ⟨he, by linarith, by linarith⟩

theorem range (s t d δ : ℝ) (hs : 519704/100000 < s)
    (hS : s < 519705/100000) (ht : s*t=2)
    (hd : (s-1)*d=8) (hδ : (s^2-1)*δ=8) :
    t < 385/1000 ∧ 1906/1000 < d ∧ δ < 308/1000 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith
  · by_contra! h
    have e : 26 < s^2-1 := by nlinarith
    nlinarith

theorem swap (s t d δ l : ℝ) (hS : s < 519705/100000)
    (ht : t < 385/1000) (hd : 1906/1000 < d)
    (hδ : δ < 308/1000) (hl : l ≤ -1/10) :
    s-d+(s-d+l+δ/2)*(93/100)^2+s*(27/100)^2-
    2*((d+2*(1-t))*93/100+(1+t)*27/100) < -1/100 := by linarith

theorem spread (s d δ l : ℝ) (hs : 519704/100000 < s)
    (hS : s < 519705/100000) (hd : 1906/1000 < d)
    (hδ : δ < 308/1000) (hl : -1/10 ≤ l) :
    s*(1+(83/100)^2+(53/100)^2+(24/100)^2+2*(15/100)^2)-
    d*(1/4+(53/100)^2+(24/100)^2)-l*((83/100)^2+2*(15/100)^2)-
    2*((2+3*(s-2)/4)*83/100+(d/2+(s-2)/4)*53/100+
    (s-2)/4*(24/100+2*15/100))+
    δ/2*((83/100-2*15/100+1/2)^2+1/4) < -1/20 := by
  linarith

#print axioms stationary
#print axioms forced
#print axioms range
#print axioms swap
#print axioms spread
end SingleSupport
