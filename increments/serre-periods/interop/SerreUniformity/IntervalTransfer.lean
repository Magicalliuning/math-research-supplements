import SerreUniformity.CMTransfer
import SatoTateElliptic.PeriodInput

/-!
# Applying the rational non-CM transfer to interval statistics

This file reads D04's actual shared period and interval definitions.
It only assumes a model-to-period implication and a geometric interval
theorem. It makes no assumption of a classification of rational CM points.
-/

open Filter Topology
namespace SerreUniformity

theorem transfer_intervals
    (ModelCM : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Prop)
    (periods : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      ModelCM E → SatoTateElliptic.PeriodCM E)
    (geometric : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ModelCM E →
      ∀ {a b : ℝ}, a ≤ b →
        Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
          ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b))) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬SatoTateConjecture.HasCM E →
      ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
        Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
          ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  intro E _ hj a b _ hab _
  exact transfer_nonCM ModelCM
    (fun W _ => ∀ {s t : ℝ}, s ≤ t →
      Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval W s t N : ℝ) /
        ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure s t)))
    periods geometric E hj hab

#print axioms transfer_intervals
end SerreUniformity
