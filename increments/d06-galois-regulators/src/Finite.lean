import Unconditional

/-! # A finite test using only ranks and subgroups fixing the embedded real parts -/
noncomputable section
open scoped Classical NumberField
open NumberField NumberField.Units
namespace GaloisRegulators

/-- Counts of embeddings and unit logarithms disappear from the test. The common field
may be any finite Galois overfield, including the compositum of the family. -/
theorem finite_galois_regulators_iff
    {ι : Type} [Fintype ι]
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (K : ι → IntermediateField ℚ ℂ) [∀ i, NumberField (K i)] [∀ i, IsGalois ℚ (K i)]
    (hle : ∀ i, K i ≤ L) :
    AlgebraicIndependent ℚ (fun i => regulator (K i)) ↔
    LinearIndependent ℚ (fun i (g : L ≃ₐ[ℚ] L) =>
      if g ∈ ((maximalRealPart (K i)).comap L.val).fixingSubgroup
      then (rank (K i) : ℚ) else -1) := by
  let e := fun i => contains_of_le L (K i) (hle i)
  rw [family_test L K e logarithms]
  apply iff_of_eq
  congr 1
  funext i g
  exact weights_iff L (K i) (e i) g

#check finite_galois_regulators_iff
#print axioms finite_galois_regulators_iff

end GaloisRegulators
