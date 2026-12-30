import SerreUniformity.NumeratorInput
import SerreUniformity.MonicInput
import SerreUniformity.PrimeFormBound

open scoped AddSubgroup Classical
namespace SerreUniformity

/-- The three inputs use the geometric version of uniformity, a monic
modular polynomial product and an integer consequence of the
class-number-one theorem. -/
theorem uniformity_of_standard_inputs (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (monic : MonicModularPolynomials) (two : TwoReducedForms) :
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p :=
  uniformity_of_two_forms B geom
    (automatic_graphs numerator_input (bounded_equations_of_monic monic)) two

#print axioms uniformity_of_standard_inputs
end SerreUniformity
