import Pair
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rationality and transcendence of the ratio, including rank zero

Equal real parts give a rational ratio without any logarithm input.
For the converse we use the full quotient test with its logarithm input.
-/
noncomputable section
open scoped Classical NumberField
open NumberField NumberField.Units RegulatorRelations

namespace GaloisRegulators

variable (A D : IntermediateField ℚ ℂ) [NumberField A] [NumberField D]
  [IsGalois ℚ A] [IsGalois ℚ D]

theorem plain_pair :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (F : Fin 2 → Type) (_ : ∀ i, Field (F i)) (_ : ∀ i, NumberField (F i))
      (e : ∀ i, Contains L (F i)),
      mon F (plain 0) = regulator A ∧ mon F (plain 1) = regulator D ∧
      (counts L F e (plain 0) = counts L F e (plain 1) ↔
        maximalRealPart A = maximalRealPart D) := by
  let P : Fin 2 → IntermediateField ℚ ℂ := ![A,D]
  let : ∀ i, NumberField (P i) := by
    intro i; fin_cases i
    · exact (inferInstance : NumberField A)
    · exact (inferInstance : NumberField D)
  let : ∀ i, Normal ℚ (P i) := by
    intro i; fin_cases i
    · exact (inferInstance : Normal ℚ A)
    · exact (inferInstance : Normal ℚ D)
  let M := A ⊔ D
  let : NumberField M := NumberField.of_module_finite ℚ M
  let : IsGalois ℚ M := ⟨⟩
  have he (i : Fin 2) : Contains M (P i) := by
    apply contains_of_le
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  refine ⟨M, inferInstance, fun i => ↥(P i), fun i => inferInstanceAs (Field (P i)),
    fun i => inferInstanceAs (NumberField (P i)), he, ?_, ?_, ?_⟩
  · change mon (fun i => ↥(P i)) (plain 0) = regulator (P 0)
    simp [mon, plain, Pi.single_apply, apply_ite]
  · change mon (fun i => ↥(P i)) (plain 1) = regulator (P 1)
    simp [mon, plain, Pi.single_apply, apply_ite]
  · rw [← vector_counts, ← vector_counts]
    exact plain_eq_iff M P he 0 1

theorem rational_of_real_eq (h : maximalRealPart A = maximalRealPart D) :
    ∃ q : ℚ, regulator A / regulator D = (q : ℝ) := by
  obtain ⟨L, _, F, _, _, e, ha, hd, he⟩ := plain_pair A D
  obtain ⟨q,hq⟩ := quotient_rational L F e (he.mpr h)
  rw [ha, hd] at hq
  exact ⟨q, (div_eq_iff (regulator_ne_zero D)).mpr hq⟩

theorem ratio_of_logarithms (law : LogarithmTheorem) :
    maximalRealPart A ≠ maximalRealPart D ↔
    Transcendental ℚ (regulator A / regulator D) := by
  constructor
  · intro h hq
    obtain ⟨L, _, F, _, _, e, ha, hd, he⟩ := plain_pair A D
    apply h
    apply he.mp
    apply (quotient_test L F e law _ _).mp
    have halg : IsAlgebraic ℚ ((regulator A / regulator D : ℝ) : ℂ) :=
      (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr hq
    refine ⟨⟨_, halg.isIntegral⟩, ?_⟩
    rw [ha, hd]
    change (regulator A : ℂ) = ((regulator A / regulator D : ℝ) : ℂ) * (regulator D : ℂ)
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (regulator_ne_zero D)]
  · intro h he
    obtain ⟨q,hq⟩ := rational_of_real_eq A D he
    rw [hq] at h
    exact h (isAlgebraic_algebraMap q)

theorem irrational_of_logarithms (law : LogarithmTheorem) :
    maximalRealPart A ≠ maximalRealPart D ↔ Irrational (regulator A / regulator D) := by
  constructor
  · intro h
    exact ((ratio_of_logarithms A D law).mp h).irrational
  · intro h he
    obtain ⟨q,hq⟩ := rational_of_real_eq A D he
    exact h ⟨q,hq.symm⟩

end GaloisRegulators
