import SerreUniformity.GraphBridge
import SerreUniformity.PrimeLeading

/-!
# Isolating the class-number input as a statement on integer triples

Only the prime discriminants congruent to three modulo eight and larger
than 324 occur in this input. With the usual sign convention for the
boundary of the reduced region, there must be two different reduced
positive integral forms in this range.
-/
open scoped AddSubgroup Classical
namespace SerreUniformity

def IsReducedTriple (d : ℕ) (x : ℤ × ℤ × ℤ) : Prop :=
  0 < x.1 ∧ |x.2.1| ≤ x.1 ∧ x.1 ≤ x.2.2 ∧
  (|x.2.1| = x.1 → 0 ≤ x.2.1) ∧
  x.2.1 ^ 2 - 4 * x.1 * x.2.2 = -(d : ℤ)

def TwoReducedForms : Prop :=
  ∀ d : ℕ, d.Prime → d % 8 = 3 → 324 < d →
    ∃ x y, IsReducedTriple d x ∧ IsReducedTriple d y ∧ x ≠ y

theorem reduced_unique_of_small_forms {d : ℕ} (hp : d.Prime)
    (h8 : d % 8 = 3) (hd : 28 < d) (h : SmallFormObstruction d)
    (x : ℤ × ℤ × ℤ) (hx : IsReducedTriple d x) :
    x = (1, 1, ((d : ℤ) + 1) / 4) := by
  obtain ⟨a, b, c⟩ := x
  change 0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ (|b| = a → 0 ≤ b) ∧
    b ^ 2 - 4 * a * c = -(d : ℤ) at hx
  obtain ⟨ha, hb, hc, hs, he⟩ := hx
  have ha1 := one_of_prime_discriminant hp hd h ha hb hc he
  subst a
  rcases reduced_form_of_a_eq_one hb hs he with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
  · omega
  · have : c = ((d : ℤ) + 1) / 4 := by omega
    rw [this]

theorem bound_of_two_forms (two : TwoReducedForms)
    (h : ∀ d, IntegralCMOrder d → SmallFormObstruction d)
    (d : ℕ) (ho : IntegralCMOrder d) (hp : d.Prime) (h8 : d % 8 = 3) :
    d ≤ 324 := by
  by_contra! hgt
  obtain ⟨x, y, hx, hy, hne⟩ := two d hp h8 hgt
  have eq := reduced_unique_of_small_forms hp h8 (by omega) (h d ho)
  exact hne ((eq x hx).trans (eq y hy).symm)

theorem uniformity_of_two_forms (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (eqns : GraphEquations) (two : TwoReducedForms) :
    SerreUniformityStatement := by
  have orbits := neighbors_of_prime_fibers (fibers_of_graphs eqns) equal_invariants_same_orbit
  exact uniformity_of_graph_equations B geom eqns
    (bound_of_two_forms two (obstruction_of_neighbors orbits))

#print axioms uniformity_of_two_forms
end SerreUniformity
