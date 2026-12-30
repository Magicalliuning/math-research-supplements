import Mathlib

/-!
Local lemmas for the moving-prime bound.  No formalization of the global
subspace argument, asymptotic statements, or the OEIS conjecture.
-/
namespace A402459.Cross

/-- At odd length the two rational neighbours of the half power
    are both coprime to either odd factor. -/
theorem odd_cross {Z d e : ℤ} (h : 2*d*e + 1 = 3*Z^2) (hd : Odd d) :
    IsCoprime d (Z-1) ∧ IsCoprime d (Z+1) := by
  obtain ⟨k,hk⟩ := hd
  constructor
  · refine ⟨1 - 2*k*e, 3*k*(Z+1), ?_⟩
    linear_combination hk - k * h
  · refine ⟨1 - 2*k*e, 3*k*(Z-1), ?_⟩
    linear_combination hk - k * h

theorem layer (a u t A : ℝ) (hu : 0 ≤ u) (hu' : u ≤ a/2) :
    A * u ≤ a/2 * max (A-t) 0 + u*t := by
  have h₁ := mul_le_mul_of_nonneg_right hu' (le_max_right (A-t) 0)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (A-t) 0) hu
  linarith only [h₁,h₂]

/-- The full two-layer valuation inequality (8), before taking ceilings. -/
theorem two_layers (a b t A B : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) :
    ((A+B)*b + (A-B)*min b (a-b))/2 ≤
      a*((max (A-t) 0 + max (B-t) 0)/2) + b*t := by
  have ha : 0 ≤ a := hb.trans hba
  rcases le_total b (a-b) with h | h
  · rw [min_eq_left h]
    have h₁ := layer a b t A hb (by linarith)
    have h₂ := layer a 0 t B le_rfl (by linarith)
    linarith only [h₁,h₂]
  · rw [min_eq_right h]
    have h₁ := layer a (a/2) t A (by linarith) le_rfl
    have h₂ := layer a (b-a/2) t B (by linarith) (by linarith)
    linarith only [h₁,h₂]

/-- A local error bound for replacing the complementary exponent.
    Here f is the actual order of the second factor. -/
theorem complement_error (a d f u : ℤ) (ha : 0 ≤ a)
    (hf : 0 ≤ f) (he : |d + f - a| ≤ u) :
    |min (min d a) (a - min d a) - min (min d a) f| ≤ u := by
  rw [abs_le] at he ⊢
  omega

/-- Exact square completion underlying the choice of A and B. -/
theorem optimum (q u v A B : ℝ) :
    2*q * ((A+B)*u + (A-B)*v - q*(A^2+B^2)/2) =
      2*(u^2+v^2) - (q*A-u-v)^2 - (q*B-u+v)^2 := by
  ring

/-- Difference between the centred and uncentred local costs. -/
theorem centering (g c q h : ℝ) :
    (g - q*h/2)^2 + c^2 = g^2 + c^2 - q*h*g + q^2*h^2/4 := by ring

/-- The exact gain when splitting a block, with denominators cleared. -/
theorem splitting (x y q r : ℝ) :
    q*r*(x+y)^2 ≤ (q+r)*(r*x^2+q*y^2) := by
  nlinarith only [sq_nonneg (r*x - q*y)]

/-- The even family uses a whole-factor partition on the sixth root grid. -/
theorem even_blocks {R : Type*} [CommRing R] (X : R) :
    ((X^4-1)*(X^2+X+1)) * ((X^2-X+1)*(X^4-X^2+1)) =
      X^12-1 := by ring

/-- The folded digit test in (14) after clearing the factor d. -/
theorem folded {R : Type*} [CommRing R] {Q d e x : R}
    (hq : Q = 2*d*e) (hx : e = d + 2*x) (k : R) :
    (Q - 2*d^2)^2 - 16*k*d^2 = 16*d^2*(x^2-k) := by
  rw [hq, hx]
  ring

#print axioms folded
#print axioms odd_cross
#print axioms layer
#print axioms two_layers
#print axioms complement_error
#print axioms optimum
#print axioms centering
#print axioms splitting
#print axioms even_blocks
end A402459.Cross
