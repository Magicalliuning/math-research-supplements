import Ratio
import CheckedLogarithms

/-!
# Iizuka–Konomi, Theorem 1.1 and Corollary 1.3

The logarithm premise is supplied at universe zero by OpenAI's F382.
-/

noncomputable section
open NumberField NumberField.Units RegulatorRelations
namespace GaloisRegulators

theorem logarithms : LogarithmTheorem :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms.{0}

variable (K₁ K₂ : IntermediateField ℚ ℂ) [NumberField K₁] [NumberField K₂]
  [IsGalois ℚ K₁] [IsGalois ℚ K₂]

theorem galois_pair_regulators_algebraicIndependent_iff :
    (0 < rank K₁ ∧ 0 < rank K₂ ∧ maximalRealPart K₁ ≠ maximalRealPart K₂) ↔
      AlgebraicIndependent ℚ ![regulator K₁, regulator K₂] :=
  pair_of_logarithms K₁ K₂ logarithms

theorem galois_pair_regulator_ratio_transcendental_iff :
    maximalRealPart K₁ ≠ maximalRealPart K₂ ↔
      Transcendental ℚ (regulator K₁ / regulator K₂) :=
  ratio_of_logarithms K₁ K₂ logarithms

theorem galois_pair_regulator_ratio_irrational_iff :
    maximalRealPart K₁ ≠ maximalRealPart K₂ ↔
      Irrational (regulator K₁ / regulator K₂) :=
  irrational_of_logarithms K₁ K₂ logarithms

end GaloisRegulators
