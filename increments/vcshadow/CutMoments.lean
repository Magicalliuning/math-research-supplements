import TraceTransfer

/-!
# Separating two systems of inclusion moments at a support cut

For each low test the coefficients multiplying the two groups can be
different. Either coefficient may depend on the test. The only
restriction on a coefficient is nonvanishing.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {a b : Finset α → K} {Q S : Finset α} {d : ℕ} {μ : F → K}

def part (Q : Finset α) (μ : F → K) (A : F) : K :=
  if A.val ⊆ Q then μ A else 0

def splitWeight (Q : Finset α) (u v : K) (μ : F → K) (A : F) : K :=
  μ A * (if A.val ⊆ Q then v else u)

theorem split_moment (Q : Finset α) (u v : K) (μ : F → K) (S : Finset α) :
    moment (splitWeight Q u v μ) S =
      (moment μ S - moment (part Q μ) S) * u + moment (part Q μ) S * v := by
  unfold moment splitWeight part
  rw [← sum_sub_distrib,sum_mul,sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun A _ => by
    by_cases hs : S ⊆ A.val <;> by_cases hh : A.val ⊆ Q <;> simp [hs,hh])

theorem part_off (hn : ¬ S ⊆ Q) (μ : F → K) : moment (part Q μ) S = 0 := by
  refine sum_eq_zero ?_
  intro A _
  by_cases hs : S ⊆ A.val
  · exact (if_pos hs).trans (if_neg (fun hh => hn (hs.trans hh)))
  exact if_neg hs

variable [Fintype α]

theorem split_cell (Q : Finset α) (u v : K) (μ : F → K) (S : Finset α) :
    cell (splitWeight Q u v μ) S (univ \ Q) = moment (part Q μ) S * v := by
  unfold cell moment splitWeight part
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro A _
  have he : Disjoint (univ \ Q) A.val ↔ A.val ⊆ Q := by
    constructor
    · intro hd i hi
      by_contra hn
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ _,hn⟩) hi
    exact fun hh => disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (hh hj)
  by_cases hs : S ⊆ A.val <;> by_cases hh : A.val ⊆ Q <;> simp [he,hs,hh]

theorem cut_zero (hv : F.vcDim ≤ d)
    (ha : ∀ T : Finset α, T.card ≤ d → a T ≠ 0)
    (hb : ∀ T : Finset α, T.card ≤ d → b T ≠ 0)
    (hz : ∀ T : Finset α, T.card ≤ d → moment (splitWeight Q (a T) (b T) μ) T = 0)
    (hs : S.card ≤ d) :
    moment μ S = 0 ∧ moment (part Q μ) S = 0 := by
  have hoff (U : Finset α) (hu : U.card ≤ d) (hn : ¬ U ⊆ Q) : moment μ U = 0 := by
    have he := hz U hu
    rw [split_moment,part_off hn,sub_zero,zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (ha U hu)
  generalize hc : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hsq : S ⊆ Q
    · let τ := splitWeight Q (a S) (b S) μ
      let X := S ∪ (univ \ Q)
      have hlow (U : Finset α) (hu : U ⊆ X) (ht : U.card ≤ d) : moment τ U = 0 := by
        by_cases huq : U ⊆ Q
        · have hus : U ⊆ S := fun _ hi => (mem_union.mp (hu hi)).resolve_right
            (fun hh => (mem_sdiff.mp hh).2 (huq hi))
          by_cases he : U = S
          · subst U
            exact hz S hs
          have hlt := card_lt_card (show U ⊂ S from ⟨hus,fun hh => he (Subset.antisymm hus hh)⟩)
          obtain ⟨h1,h2⟩ := ih U.card (by omega) ht rfl
          rw [show τ = splitWeight Q (a S) (b S) μ from rfl,split_moment,h1,h2,
            sub_self,zero_mul,zero_mul,add_zero]
        rw [show τ = splitWeight Q (a S) (b S) μ from rfl,split_moment,hoff _ ht huq,
          part_off huq,sub_self,zero_mul,zero_mul,add_zero]
      have hall (U : Finset α) (hu : U ⊆ X) :=
        moments_vanish_on hv U (fun T hT => hlow T (hT.trans hu))
      have hd : Disjoint S (univ \ Q) := disjoint_of_subset_left hsq disjoint_sdiff
      have hcell : cell τ S (univ \ Q) = 0 := by
        rw [cell_formula τ _ _ hd (fun U hu _ => hall U hu),hall X Subset.rfl,mul_zero]
      have hpart : moment (part Q μ) S = 0 :=
        (mul_eq_zero.mp ((split_cell Q (a S) (b S) μ S).symm.trans hcell)).resolve_right (hb S hs)
      have he := hz S hs
      rw [split_moment,hpart,sub_zero,zero_mul,add_zero] at he
      exact ⟨(mul_eq_zero.mp he).resolve_right (ha S hs),hpart⟩
    exact ⟨hoff S hs hsq,part_off hsq μ⟩

theorem cut_injective (hv : F.vcDim ≤ d)
    (ha : ∀ T : Finset α, T.card ≤ d → a T ≠ 0)
    (hb : ∀ T : Finset α, T.card ≤ d → b T ≠ 0)
    (hz : ∀ T : Finset α, T.card ≤ d → moment (splitWeight Q (a T) (b T) μ) T = 0) :
    μ = 0 :=
  low_zero_any hv (fun _ hs => (cut_zero hv ha hb hz hs).1)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.cut_zero
#print axioms VCShadow.FieldProof.cut_injective
