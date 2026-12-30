import Mathlib

/-! Local identities for joint rotations. These lemmas do not formalize the
    Subspace Theorem, the sequence field or the complete OEIS statement. -/
namespace A402459.JointCuts

theorem quotientCost (m S b T k w : ℝ)
    (h : 0 ≤ m*S - w + m*(b*T-S) - (m*T-k) - (b-1)*T*m) :
    w ≤ k := by linarith

theorem secondCost (m b b' S S' C C' t r l T W k j j' : ℝ)
    (hb : b = C * (t+1)) (hb' : b' = C' * (t-r+1)) :
    m*(t+1)*S + m*l*C*j - (m*(t-r+1)*S' + m*l*C'*j' + b'*W)
      + m*(t+1)*(C*T-S) - (t-r+1)*((m*T-k)*C'-m*S') - (b-b')*m*T
    = m*l*(C*j-C'*j')-b'*(W-k) := by
  rw [hb, hb']
  ring

theorem hyperbola (x y : ℚ) (Q : ℚ) (h : y^2 = x^2 + Q/2) :
    (y-x)^2 * (y+x)^2 = Q^2 / 4 ∧
    (y-x)^2 + (y+x)^2 = 4*x^2 + Q ∧
    (y+x)^2 - (y-x)^2 = 4*x*y := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (y^2 - x^2 + Q/2) * h
  · linear_combination 2 * h
  · ring

theorem twoBranches {k : Type*} [Field k]
    (a b c u v : k) (hne : u ≠ v) (h1 : a+b*u = c) (h2 : a+b*v = c) :
    b = 0 ∧ a = c := by
  have hp : b*(u-v) = 0 := by linear_combination h1 - h2
  have hb := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hne)
  exact ⟨hb, by simpa [hb] using h1⟩

theorem unequalCosts (D C H T p q : ℝ) (hC : D ≤ 2*C) :
    (T-(p+q)/2)*D+H ≤ (T-max p q)*D+H+ |p-q| * C := by
  rcases le_total p q with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hC)]
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hC)]

theorem jointCost (D D' m a h h' k W T : ℝ)
    (h0 : 0 ≤ -D'*W + (m*T*D+a*h) - ((m*T-k)*D'+a*h') - m*T*(D-D')) :
    D'*(W-k) ≤ a*(h-h') := by linarith

theorem largePower (m gap : ℝ) (hg : 0 < gap)
    (h : ∀ k : ℕ, (k:ℝ)*gap ≤ m/2) : False := by
  obtain ⟨k, hk⟩ := exists_nat_gt (m/2/gap)
  exact (not_le.mpr ((div_lt_iff₀ hg).mp hk)) (h k)

theorem oddExponent (u j : ℕ) (h : Odd j) (hpos : 2*u ≤ j) :
    2*u < j := by obtain ⟨k,hk⟩ := h; omega

theorem localCancellation (s p g : ℤ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : 2*p ≤ 2*g+s) : p ≤ g := by omega

theorem widthRestriction (m δ g₁ g₂ s₁ s₂ : ℝ)
    (hm : 0 < m) (hh : 2*g₂+s₂ ≤ 2*m*(1-δ)) (hl : 0 ≤ 2*g₁+s₁) :
    δ ≤ 1-(s₂-s₁)/(2*m)-(g₂-g₁)/m := by
  field_simp
  linarith

#print axioms quotientCost
#print axioms secondCost
#print axioms hyperbola
#print axioms twoBranches
#print axioms unequalCosts
#print axioms jointCost
#print axioms largePower
#print axioms oddExponent
#print axioms localCancellation
#print axioms widthRestriction

end A402459.JointCuts
