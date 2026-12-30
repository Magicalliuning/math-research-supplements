import TwoSystems

/-!
# Two arbitrary levels separated by a support cut

No prescribed order between the ranks is needed. For the inequality
the proof gives the full rank of the ordinary rational incidence map.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q : Finset α} {a b d : ℕ}

def rankCoeff (d r : ℕ) (S : Finset α) : ℚ :=
  ((r-S.card).choose (d-S.card) : ℚ)

theorem two_systems_uniform (ha : d ≤ a) (hb : d ≤ b)
    (he : ∀ A ∈ F, ¬ A ⊆ Q → A.card = a)
    (hi : ∀ A ∈ F, A ⊆ Q → A.card = b) :
    TwoSystems d F Q (rankCoeff d a) (rankCoeff d b) :=
  ⟨uniform_coherent ha (fun A h => he A (mem_filter.mp h).1 (mem_filter.mp h).2),
    uniform_coherent hb (fun A h => hi A (mem_filter.mp h).1 (mem_filter.mp h).2)⟩

variable [Fintype α]

theorem separated_rank (hv : F.vcDim ≤ d) (ha : d ≤ a) (hb : d ≤ b)
    (he : ∀ A ∈ F, ¬ A ⊆ Q → A.card = a)
    (hi : ∀ A ∈ F, A ⊆ Q → A.card = b) :
    Function.Injective (VCShadow.incidence d F) := by
  intro μ ν heq
  let ρ := μ - ν
  have hz : VCShadow.incidence d F ρ = 0 := by unfold ρ;rw [map_sub,heq,sub_self]
  have h1 := (two_systems_uniform ha hb he hi).transfer
  have hrow (A : F) (S : Finset α) (hS : S.card ≤ d) :
      moment (row d F A.val) S =
        if S ⊆ A.val then (if A.val ⊆ Q then rankCoeff d b S else rankCoeff d a S) else 0 := by
    have hh (U : shadow d F) :
        (if S ⊆ U.val then row d F A.val U else 0) =
        (if S ⊆ U.val ∧ U.val ⊆ A.val then (1:ℚ) else 0) := by
      by_cases hs : S ⊆ U.val <;> simp [hs,row]
    unfold moment
    simp_rw [hh]
    by_cases hs : S ⊆ A.val
    · have hhA : InHull F A.val := ⟨_,A.property,Subset.rfl⟩
      rw [if_pos hs,← sum_filter,sum_const,nsmul_eq_mul,mul_one,fibre_card hhA hs d hS]
      by_cases hq : A.val ⊆ Q
      · rw [if_pos hq,hi _ A.property hq];rfl
      rw [if_neg hq,he _ A.property hq];rfl
    rw [if_neg hs]
    exact sum_eq_zero fun _ _ => if_neg fun h => hs (h.1.trans h.2)
  have hlin := cut_independent (v := fun A : F => row d F A.val) hv h1.left h1.right hrow
  have hsum := (incidence_as_sum d ρ).symm.trans hz
  exact sub_eq_zero.mp (show ρ = 0 from funext (Fintype.linearIndependent_iff.mp hlin ρ hsum))

theorem two_levels_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (ha : d ≤ a) (hb : d ≤ b)
    (he : ∀ A ∈ F, ¬ A ⊆ Q → A.card = a)
    (hi : ∀ A ∈ F, A ⊆ Q → A.card = b) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) :=
  (two_systems_uniform ha hb he hi).classify hd hne hac hv hl

theorem separate_supports (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (hr : ∀ A ∈ F, A.card = a ∨ A.card = b)
    (hsep : ∀ A ∈ F, A.card = a → ¬ A ⊆ usedPoints (F.filter (fun B => B.card = b))) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases ha : d ≤ a
  · by_cases hb : d ≤ b
    · let Q := usedPoints (F.filter fun B => B.card = b)
      apply two_levels_shadow (Q := Q) hd hne hac hv hl ha hb
      · intro A hA hn
        exact (hr _ hA).resolve_right (fun hh => hn (in_used (mem_filter.mpr ⟨hA,hh⟩)))
      intro A hA hsub
      exact (hr _ hA).resolve_left (fun he => hsep A hA he hsub)
    exact uniform_shadow hd hne hac hv hl (r := a) fun A hA =>
      (hr _ hA).resolve_right (by have := hl A hA;omega)
  exact uniform_shadow hd hne hac hv hl (r := b) fun A hA =>
    (hr _ hA).resolve_left (by have := hl A hA;omega)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.separated_rank
#print axioms VCShadow.FieldProof.two_levels_shadow
#print axioms VCShadow.FieldProof.separate_supports
