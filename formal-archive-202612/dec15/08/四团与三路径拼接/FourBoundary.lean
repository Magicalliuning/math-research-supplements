import Std

namespace FourBoundary

/-- v1,v2,v3 are indicator costs for the base face. u1,u2,u3 denote
    purchases incident to x. qi is the excess paid on sector i including ui. -/
theorem cover (a b c x y z q₁ q₂ q₃ : Nat)
    (face : 1 ≤ a+b+c)
    (f₁ : 1 ≤ a+y+z) (f₂ : 1 ≤ b+x+z) (f₃ : 1 ≤ c+x+y)
    (extra₁ : x ≤ q₁+b) (extra₁' : x ≤ q₁+c)
    (extra₂ : y ≤ q₂+c) (extra₂' : y ≤ q₂+a)
    (extra₃ : z ≤ q₃+a) (extra₃' : z ≤ q₃+b)
    (path₁ : 1 ≤ q₁+a+b) (path₂ : 1 ≤ q₂+b+c) (path₃ : 1 ≤ q₃+c+a) :
    3 ≤ a+b+c+q₁+q₂+q₃ := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> omega

/-- Face packings leave just a star. Otherwise each extra triangle in a
    sector consumes two distinct base labels. Baselines may differ. -/
theorem pack (f n₁ n₂ n₃ d₁ d₂ d₃ t₁ t₂ t₃ : Nat)
    (face : f ≤ 1) (star : f = 1 → n₁ ≤ d₁ ∧ n₂ ≤ d₂ ∧ n₃ ≤ d₃)
    (labels : t₁+t₂+t₃ ≤ 3)
    (a : 2*n₁ ≤ 2*d₁+t₁) (b : 2*n₂ ≤ 2*d₂+t₂) (c : 2*n₃ ≤ 2*d₃+t₃) :
    f+n₁+n₂+n₃ ≤ d₁+d₂+d₃+1 := by
  by_cases hf : f = 1
  · obtain ⟨_,_,_⟩ := star hf
    omega
  · omega

/-- A complementary four-cycle has a gain outside sector i.
    Inputs ci are the realised packing counts on the three sectors.
    If the opposite pair in sector i gains, its witnesses can be
    combined with those other two realised counts. -/
theorem passive_opposites (a b c i j k pair : Nat)
    (cycle : a+b+c+1 ≤ i+j+k) (inactive : i ≤ a)
    (together : pair+j+k ≤ a+b+c+1) : pair ≤ a := by omega

/-- Every two surviving indices force an expensive path somewhere. -/
theorem extract (a b c p q r : Nat)
    (cycle : 2*(a+b+c)+1 ≤ p+q+r)
    (star : r ≤ 2*c) : 2*a+1 ≤ p ∨ 2*b+1 ≤ q := by omega

theorem exact_gap (d tau nu : Nat)
    (cost : tau = 6*d+3) (rank : nu = 3*d+1) :
    tau = 2*nu+1 ∧ 2*nu < tau := by omega

#print axioms cover
#print axioms pack
#print axioms passive_opposites
#print axioms extract
#print axioms exact_gap
end FourBoundary
