import Separation
import Mathlib.Tactic.FinCases

/-! # The Galois-pair criterion, isolated from the complex logarithm theorem -/

noncomputable section
open scoped Classical NumberField
open NumberField NumberField.Units
open RegulatorRelations RegulatorRelations.Permutations

namespace GaloisRegulators
variable (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
  {ι : Type} [Fintype ι] (K : ι → IntermediateField ℚ ℂ)
  [∀ i, NumberField (K i)] [∀ i, Normal ℚ (K i)]
  (e : ∀ i, Contains L (K i))

omit [NumberField L] [IsGalois ℚ L] [∀ i, Normal ℚ (K i)] in
theorem on_plain (i : ι) (g : L ≃ₐ[ℚ] L) :
    vector L (fun i => ↥(K i)) e (plain i) (some (promote L g)) =
    weights L (K i) (e i) g := by
  simp [vector, plain, weights, Pi.single_apply, apply_ite]

theorem plain_eq_iff (i j : ι) :
    vector L (fun i => ↥(K i)) e (plain i) = vector L (fun i => ↥(K i)) e (plain j) ↔
      maximalRealPart (K i) = maximalRealPart (K j) := by
  constructor
  · intro h
    apply real_eq_of_weights_eq L _ _ (e i) (e j)
    funext g
    rw [← on_plain L K e, ← on_plain L K e, h]
  intro he
  have h := weights_eq_of_real_eq L _ _ (e i) (e j) he
  funext t
  cases t with
  | none => rfl
  | some σ =>
    rw [← promote_transit L σ, on_plain, on_plain, h]

omit [Fintype ι] in
theorem real_independence_iff (x : ι → ℝ) :
    AlgebraicIndependent ℚ x ↔
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (x i : ℂ)) := by
  rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    (algebraMap ℝ ℂ).injective]
  exact ⟨fun h => h.algebraicClosure, fun h =>
    h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective⟩

/-- For every finite family, it suffices to use ordinary Galois automorphisms of L. -/
theorem family_test (law : LogarithmTheorem) :
    AlgebraicIndependent ℚ (fun i => regulator (K i)) ↔
      LinearIndependent ℚ (fun i => weights L (K i) (e i)) := by
  rw [real_independence_iff, regulator_rank L (fun i => ↥(K i)) e law,
    Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  have he (a : ι → ℚ) (g : L ≃ₐ[ℚ] L) :
      (∑ i, a i • vector L (fun i => ↥(K i)) e (plain i)) (some (promote L g)) =
      (∑ i, a i • weights L (K i) (e i)) g := by
    simp only [Finset.sum_apply, Pi.smul_apply, on_plain]
  constructor
  · intro h a ha
    apply h a
    funext t
    cases t with
    | none => simp [Finset.sum_apply, vector, plain]
    | some σ => rw [← promote_transit L σ, he, ha]; rfl
  intro h a ha
  apply h a
  funext g
  rw [← he, ha]
  rfl

variable (B : Fin 2 → IntermediateField ℚ ℂ)
  [∀ i, NumberField (B i)] [∀ i, Normal ℚ (B i)]
  (b : ∀ i, Contains L (B i))

include b in
theorem criterion_fin_two (law : LogarithmTheorem) :
    (0 < rank (B 0) ∧ 0 < rank (B 1) ∧ maximalRealPart (B 0) ≠ maximalRealPart (B 1)) ↔
      AlgebraicIndependent ℚ (fun i => regulator (B i)) := by
  rw [family_test L B b law]
  constructor
  · rintro ⟨h0,h1,hne⟩
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hr : a 0 = 0 ∧ a 1 = 0 := by
      apply two_weights L _ _ (b 0) (b 1) h0 h1 hne
      intro g
      simpa only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun ha g
    fin_cases i
    · exact hr.1
    · exact hr.2
  intro hi
  refine ⟨Nat.pos_of_ne_zero (fun h => hi.ne_zero 0 ((weights_zero_iff L _ (b 0)).mpr h)),
    Nat.pos_of_ne_zero (fun h => hi.ne_zero 1 ((weights_zero_iff L _ (b 1)).mpr h)), ?_⟩
  intro he
  exact (show (0 : Fin 2) ≠ 1 by decide)
    (hi.injective (weights_eq_of_real_eq L _ _ (b 0) (b 1) he))

variable (A D : IntermediateField ℚ ℂ) [NumberField A] [NumberField D]
  [IsGalois ℚ A] [IsGalois ℚ D]

theorem pair_of_logarithms (law : LogarithmTheorem) :
    (0 < rank A ∧ 0 < rank D ∧ maximalRealPart A ≠ maximalRealPart D) ↔
      AlgebraicIndependent ℚ ![regulator A, regulator D] := by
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
  have hu : (fun i => regulator (P i)) = ![regulator A, regulator D] := by
    funext i
    fin_cases i <;> rfl
  rw [← hu]
  exact criterion_fin_two M P he law

end GaloisRegulators
