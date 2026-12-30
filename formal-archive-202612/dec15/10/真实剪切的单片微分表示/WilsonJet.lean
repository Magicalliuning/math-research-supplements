import Mathlib

namespace WilsonJet

/-- Product rule for the two unintegrated, spatially split slice weights. -/
theorem log_cross (p q u v s t h : ℝ) :
    p*q*((u-s)*(v-t)) =
      (p*(u*v-h/2))*q + p*(q*(s*t-h/2)) -
      (p*u)*(q*t) - (p*v)*(q*s) + h*p*q := by ring

/-- Haar integrations of the four second-order terms, including both mixed terms. -/
theorem haar_sum {a b c d h β : ℝ} (hp : 0 < β)
    (h1 : a = -c) (h2 : b = -d) (h3 : c = -b) :
    (a+b-c-d+β*h)/(16*β) = b/(4*β) + h/16 := by
  have ha : a = b := by linarith
  rw [ha, h3, show d = -b by linarith]
  field_simp
  ring

/-- The double commutator is multiplication, independent of the potential. -/
theorem double_comm {R : Type*} [CommRing R] (D E : R → R)
    (hD : ∀ x y, D (x*y) = D x * y + x * D y)
    (ha : ∀ x y, D (x+y) = D x + D y)
    (hE : ∀ x y, E (x*y) = E x * y + x * E y)
    (c V f g h : R) :
    let L := fun w => c * D (E w) + V * w
    L (f*(g*h)) - f*L (g*h) - g*L (f*h) + (g*f)*L h =
       c*(E f * D g + D f * E g)*h := by
  dsimp only
  simp only [hD,hE,ha]
  ring

/-- At a separated pair, locality plus a nonzero test rules out a pullback. -/
theorem separated_flip {X : Type*} (U : Set X) (x y : X)
    (hx : x ∉ U) (L M : (X → ℝ) → X → ℝ)
    (localM : ∀ f : X → ℝ, Function.support f ⊆ U → Function.support (M f) ⊆ U)
    (w : X → ℝ) (hw : Function.support w ⊆ U) (hy : L w y ≠ 0) :
    ¬ ∀ f, M f x = L f y := by
  intro e
  exact hx (localM w hw (show M w x ≠ 0 by rw [e]; exact hy))

#print axioms log_cross
#print axioms haar_sum
#print axioms double_comm
#print axioms separated_flip
end WilsonJet
