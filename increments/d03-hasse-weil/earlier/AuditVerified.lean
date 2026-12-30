module

public import HasseWeilElliptic.AnalyticHelper

@[expose] public section

#print axioms HasseWeilBridge.prod_one_sub_eq_of_count_eq
#print axioms HasseWeilBridge.powerSum_eq_of_prod_one_sub_eq
#print axioms HasseWeilBridge.exists_analytic_of_completed

section EmbeddingCheck
open NumberField
theorem numberField_embedding_check {K : Type*} [Field K] [NumberField K] :
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k),
      Nonempty (K ≃+* k) := by
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ :=
    IsAlgClosed.lift (R := ℚ) (S := K) (M := AlgebraicClosure ℚ)
  let k : IntermediateField ℚ (AlgebraicClosure ℚ) := f.fieldRange
  let eAlg : K ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  haveI : Module.Finite ℚ k := Module.Finite.equiv eAlg.toLinearEquiv
  haveI : NumberField k := ⟨⟩
  exact ⟨k, inferInstance, ⟨eAlg.toRingEquiv⟩⟩

#print axioms numberField_embedding_check
end EmbeddingCheck
