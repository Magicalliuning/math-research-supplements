import Rank

noncomputable section
namespace Paired
open Module Submodule Finset
open scoped RealInnerProductSpace Classical
variable {I : Type} [Fintype I]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem fst_rank {J : Type} (X : J → E × E) :
    finrank ℝ (span ℝ (Set.range (fun i => (X i).1))) ≤
    finrank ℝ (span ℝ (Set.range X)) := by
  have q := finrank_map_le (LinearMap.fst ℝ E E) (span ℝ (Set.range X))
  rw [map_span, ← Set.range_comp] at q
  exact q

/-- A diagonal pairing for the form (+,-) has nonzero part independent
and a totally isotropic zero part. Count the latter twice. -/
theorem sharp_bound (X : I → E × E) (P : I → Prop)
    (off : ∀ i j, i ≠ j → pairTest (X i) (-1) (X j) = 0)
    (zz : ∀ i, P i ↔ pairTest (X i) (-1) (X i) = 0) :
    Fintype.card I - Fintype.card {i // P i} +
      2 * finrank ℝ (span ℝ (Set.range (fun i : {i // P i} => (X i.val).1))) ≤
    2 * finrank ℝ E := by
  let Y := fun i : {i // ¬ P i} => X i.val
  let Z := fun i : {i // P i} => X i.val
  let U := span ℝ (Set.range Y)
  let T := span ℝ (Set.range Z)
  let S := span ℝ (Set.range (fun i => (Z i).1))
  let W := span ℝ (Set.range (fun i => ((Z i).1,(0:E))))
  let F := fun i => pairTest (Y i) (-1)
  have test (i j) (ne : i ≠ j) : F i (Y j) = 0 :=
    off _ _ (fun e => ne (Subtype.ext e))
  have nd (i) : F i (Y i) ≠ 0 := fun q => i.property ((zz i.val).mpr q)
  have li : LinearIndependent ℝ Y := by
    apply Fintype.linearIndependent_iff.mpr
    intro b eq i
    exact extract_coeff Y F test b i (by rw [eq,map_zero]) (nd i)
  have dis : Disjoint U T := by
    apply Submodule.disjoint_def.mpr
    intro w hw tw
    obtain ⟨b,hb⟩ := (mem_span_range_iff_exists_fun ℝ).mp hw
    have zero (i) : b i = 0 := by
      apply extract_coeff Y F test b i _ (nd i)
      rw [hb]
      have sub : T ≤ LinearMap.ker (F i) := by
        apply span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact off i.val j.val (fun e => i.property (e.symm ▸ j.property))
      exact sub tw
    rw [← hb]
    simp [zero]
  have vanish (i : {i // P i}) (j : I) : pairTest (Z i) (-1) (X j) = 0 := by
    by_cases e : i.val = j
    · subst j; exact (zz _).mp i.property
    exact off _ _ e
  have dis' : Disjoint (U ⊔ T) W := by
    apply Submodule.disjoint_def.mpr
    intro w hw wn
    have sub (i) : U ⊔ T ≤ LinearMap.ker (pairTest (Z i) (-1)) := by
      apply sup_le
      · apply span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact vanish _ _
      · apply span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact vanish _ _
    have zero : w.2 = 0 := by
      have q : W ≤ LinearMap.ker (LinearMap.snd ℝ E E) := by
        apply span_le.mpr
        rintro _ ⟨j,rfl⟩; rfl
      exact q wn
    have annih : W ≤ LinearMap.ker ((innerₗ E w.1).comp (LinearMap.fst ℝ E E)) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ⟪w.1,(Z i).1⟫ = 0
      have q : ⟪(Z i).1,w.1⟫ + -1 * ⟪(Z i).2,w.2⟫ = 0 := sub i hw
      rw [zero, inner_zero_right, mul_zero, add_zero,real_inner_comm] at q
      exact q
    have q : ⟪w.1,w.1⟫ = 0 := annih wn
    exact Prod.ext (inner_self_eq_zero.mp q) zero
  have hU : finrank ℝ U = Fintype.card I - Fintype.card {i // P i} :=
    (finrank_span_eq_card li).trans (Fintype.card_subtype_compl P)
  have hT : finrank ℝ S ≤ finrank ℝ T := fst_rank Z
  have hW : finrank ℝ S ≤ finrank ℝ W := fst_rank (fun i => ((Z i).1,(0:E)))
  have one := finrank_sup_add_finrank_inf_eq U T
  have two := finrank_sup_add_finrank_inf_eq (U ⊔ T) W
  rw [Submodule.finrank_eq_zero.mpr dis.eq_bot,add_zero] at one
  rw [Submodule.finrank_eq_zero.mpr dis'.eq_bot,add_zero] at two
  have dim := (U ⊔ T ⊔ W).finrank_le
  rw [finrank_prod] at dim
  change Fintype.card I - Fintype.card {i // P i} + 2 * finrank ℝ S ≤ _
  omega

def affineDim (x : I → E) (P : I → Prop) (k : I) :=
  finrank ℝ (span ℝ (Set.range (fun i : {i // P i} => x i.val - x k)))

theorem gram_bound (x y : I → E) (c : I → ℝ) (P : I → Prop) (pc : ∀ i, P i ↔ c i = 0)
    (p : ∀ i j, i ≠ j → dist2 y i j - dist2 x i j = c i + c j)
    (k : I) (pk : P k) :
    Fintype.card I - Fintype.card {i // P i} + 2 * affineDim x P k ≤ 2 * finrank ℝ E := by
  let X (i : I) := (x i - x k, y i - y k)
  have r (i) : ‖y i - y k‖^2 - ‖x i - x k‖^2 = c i := by
    by_cases ik : i = k
    · subst i; simp [(pc k).mp pk]
    simpa [dist2,(pc k).mp pk] using p i k ik
  apply sharp_bound X P
  · intro i j ij
    have q := p i j ij
    rw [dist2,dist2,← sub_sub_sub_cancel_right (y i) (y j) (y k),
      ← sub_sub_sub_cancel_right (x i) (x j) (x k),norm_sub_sq_real (y i-y k) (y j-y k),norm_sub_sq_real (x i-x k) (x j-x k)] at q
    change ⟪x i-x k,x j-x k⟫ + -1 * ⟪y i-y k,y j-y k⟫ = 0
    linarith [r i,r j]
  · intro i
    rw [pc, ← r]
    change _ ↔ ⟪x i-x k,x i-x k⟫ + -1 * ⟪y i-y k,y i-y k⟫ = 0
    simp only [real_inner_self_eq_norm_sq]
    constructor <;> intro u <;> linarith
end Paired
