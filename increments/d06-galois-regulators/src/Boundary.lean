import Defs
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A boundary check on Theorem 1.1

The rational field paired with a Galois field containing √2 disproves
the version omitting the positive-rank assumptions. Only Mathlib is needed.
-/
noncomputable section
open scoped Classical NumberField
open NumberField NumberField.InfinitePlace NumberField.Units
namespace GaloisRegulators

theorem regulator_of_zero_rank (K : Type) [Field K] [NumberField K] (h : rank K = 0) :
    regulator K = 1 := by
  have hem : IsEmpty (Fin (rank K)) := by rw [h]; infer_instance
  letI : IsEmpty {v : InfinitePlace K // v ≠ dirichletUnitTheorem.w₀} :=
    ⟨fun x => hem.false ((equivFinRank K).symm x)⟩
  rw [regulator_eq_det', Matrix.det_isEmpty, abs_one]

theorem rank_hypotheses_essential :
    ∃ (K D : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : NumberField D),
      IsGalois ℚ K ∧ IsGalois ℚ D ∧ maximalRealPart K ≠ maximalRealPart D ∧
      rank K = 0 ∧ regulator K = 1 ∧
      ¬ AlgebraicIndependent ℚ ![regulator K, regulator D] := by
  let K : IntermediateField ℚ ℂ := ⊥
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hr : rank K = 0 := by
    have ht := card_add_two_mul_card_eq_rank K
    rw [show Module.finrank ℚ K = 1 from IntermediateField.finrank_bot] at ht
    rw [rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  let z : ℂ := (Real.sqrt 2 : ℝ)
  have hz : z ^ 2 = 2 := by
    rw [show z = ((Real.sqrt 2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hint : IsIntegral ℚ z := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [hz]
    simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 : ℚ)))
  let E := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hint
  let D := IntermediateField.normalClosure ℚ E ℂ
  let : NumberField D := NumberField.of_module_finite ℚ D
  let : IsNormalClosure ℚ E D :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (L := ℂ) (fun _ => IsAlgClosed.splits _)
  let : Normal ℚ D := IsNormalClosure.normal (K := E)
  have he : maximalRealPart K ≠ maximalRealPart D := by
    have hmem : z ∈ maximalRealPart D :=
      ⟨IntermediateField.le_normalClosure E
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton z)), Complex.ofReal_im _⟩
    intro h
    rw [← h] at hmem
    obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hmem.1
    apply irrational_sqrt_two
    refine ⟨q, Complex.ofReal_injective ?_⟩
    push_cast
    simpa using hq
  have hreg := regulator_of_zero_rank K hr
  refine ⟨K, D, inferInstance, inferInstance, inferInstanceAs (IsGalois ℚ K),
    (show IsGalois ℚ D from ⟨⟩), he, hr, hreg, ?_⟩
  intro h
  have ht : Transcendental ℚ (regulator K) := h.transcendental 0
  rw [hreg] at ht
  exact ht isAlgebraic_one

#print axioms rank_hypotheses_essential
end GaloisRegulators
