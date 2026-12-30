import SerreUniformity.MonicInput
import SerreUniformity.NumeratorInput
import SerreUniformity.PrimeFormBound
import BakerHeegnerStark.ModularForms.ModularPolynomial.Monic

/-!
# Modular equation input to the CM list reduction

Specialization of the general theorem on monic modular polynomials by
Frankie Wang. The numerical bound for prime discriminants and geometric
uniformity remain separate inputs.
-/
open scoped AddSubgroup Classical
namespace SerreUniformity

theorem monic_input : MonicModularPolynomials := by
  intro n hn
  exact BakerHeegnerStark.exists_monic_integer_modularPolynomial hn

theorem graph_equations : GraphEquations :=
  automatic_graphs numerator_input (bounded_equations_of_monic monic_input)

theorem uniformity_of_prime_bound (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (bound : ∀ d : ℕ, IntegralCMOrder d → d.Prime → d % 8 = 3 → d ≤ 324) :
    SerreUniformityStatement :=
  uniformity_of_graph_equations B geom graph_equations bound

theorem uniformity_of_geometric_and_forms (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (two : TwoReducedForms) :
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p :=
  uniformity_of_two_forms B geom graph_equations two

theorem rational_cm_of_two_forms (two : TwoReducedForms) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E.HasComplexMultiplication → E.j ∈ cmJInvariants := by
  have ho := neighbors_of_prime_fibers (fibers_of_graphs graph_equations)
    equal_invariants_same_orbit
  have hs := obstruction_of_neighbors ho
  exact listed_of_cm (list_of_three_inputs (division_of_graphs graph_equations)
    hs (bound_of_two_forms two hs))

#print axioms uniformity_of_geometric_and_forms
#print axioms rational_cm_of_two_forms
#print axioms graph_equations
#print axioms uniformity_of_prime_bound
end SerreUniformity
