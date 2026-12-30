import Mathlib
namespace WrongSupport
theorem rates (t : ℝ) (hl : 48/125 ≤ t) (hu : t ≤ 77/200) :
    let m := (2-t-t^2)/4
    let v := t*(1+t)/2
    let k := m+t*(1-t)
    v+2*m=1 ∧ v+k<1 ∧ 0 < m ∧ m < 37/100 ∧ 11*v+4*t < 6 := by
  dsimp
  exact ⟨by ring,by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem signs (t : ℝ) (hl : 48/125 ≤ t) :
    2*(3/2:ℝ)*(1+1/t) ≤ 11 ∧ 3/2+1/(44*t) < 2 := by
  have h : 0 < t := by linarith
  exact ⟨by field_simp; linarith, by field_simp; linarith⟩

theorem extra (A b : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) :
    (77/200)*(4*(10*A+2*b)+2*(8*A+b))+
      (37/100)*(2*(10/7))*(10*A+2*b)+2*A ≤ 35*A+7*b := by
  linarith

theorem rate_sum (A b : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) :
    2*(10/7)*(16*A+35*A+7*b)*b+b^2 ≤ 150*A*b+24*b^2 := by
  nlinarith [mul_nonneg hA hb]

theorem absorb (q q₀ A b : ℝ) (he : A^2=2000*q₀)
    (hl : q₀-150*A*b-24*b^2 ≤ q) :
    q₀/2-22500024*b^2 ≤ q ∧ -11250024*b^2 ≤ q := by
  constructor
  · nlinarith only [hl,he,sq_nonneg (A-300000*b)]
  · nlinarith only [hl,he,sq_nonneg (A-150000*b)]

theorem opposite (v h : ℝ) (hv : 0 < v) (h₁ : h=v) (h₂ : h= -v) : False := by
  linarith

#print axioms rates
#print axioms signs
#print axioms extra
#print axioms rate_sum
#print axioms absorb
#print axioms opposite
end WrongSupport
