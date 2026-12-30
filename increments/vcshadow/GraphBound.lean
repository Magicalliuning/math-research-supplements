import GraphMap

/-!
# Induced edge costs on five vertices

When the cost is one, every nonempty subset of the specified vertex
set spans strictly fewer edges than vertices.
-/
namespace VCShadow.FiveGraph
open Finset
variable {α : Type*} [DecidableEq α] {W A B X : Finset α}
    {E : Finset (Finset α)}

theorem rebate_le (E : Finset (Finset α)) (S : Finset α) : rebate E S ≤ 1 := by
  unfold rebate
  split <;> decide

theorem rebate_edges (he : E ⊆ W.powersetCard 2) (hw : W.card = 5)
    (hu : ∀ i ∈ W, 1 ≤ degree E i) (ha : A ⊆ W) (hb : (within E A).card ≤ A.card)
    (hs : X ⊆ A) (hne : X.Nonempty) :
    (within E X).card + rebate E A ≤ X.card := by
  have hsub : within E X ⊆ within E A := by
    intro e hm
    obtain ⟨he',hs'⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨he',hs'.trans hs⟩
  have hr := rebate_le E A
  by_cases heq : X = A
  · rw [heq]
    unfold rebate
    split <;> omega
  have hlt := card_lt_card (show X ⊂ A from ⟨hs,fun h => heq (Subset.antisymm hs h)⟩)
  have hle := card_le_card ha
  have heX : within E X ⊆ X.powersetCard 2 := by
    intro e h
    obtain ⟨he',hs'⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨hs',(mem_powersetCard.mp (he he')).2⟩
  have hch := card_le_card heX
  rw [card_powersetCard] at hch
  by_cases h4 : 4 ≤ X.card
  · have hA := eq_of_subset_of_card_le ha (by omega)
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ X from
      fun h => heq (Subset.antisymm hs h))
    obtain ⟨hia,hix⟩ := mem_sdiff.mp hi
    obtain ⟨e,he'⟩ := card_pos.mp (hu i (ha hia))
    obtain ⟨hem,hie⟩ := mem_filter.mp he'
    have heA : e ∈ within E A := mem_filter.mpr
      ⟨hem,hA.symm ▸ (mem_powersetCard.mp (he hem)).1⟩
    have hle' := card_lt_card (show within E X ⊂ within E A from
      ⟨hsub,fun h => hix ((mem_filter.mp (h heA)).2 hie)⟩)
    unfold rebate
    split <;> omega
  have hp := card_pos.mpr hne
  by_cases h3 : X.card = 3
  · rw [h3,show Nat.choose 3 2 = 3 by decide] at hch
    by_cases hlt' : (within E X).card < 3
    · omega
    have hx : X ∈ triplesIn E A := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,h3⟩,?_⟩
      have heq' := eq_of_subset_of_card_le heX
        (by rw [card_powersetCard,h3,show Nat.choose 3 2 = 3 by decide];omega)
      rw [← heq']
      exact filter_subset _ _
    have hpos := card_pos.mpr ⟨X,hx⟩
    unfold rebate
    split <;> omega
  have ht : X.card = 1 ∨ X.card = 2 := by omega
  rcases ht with h | h
  · rw [h,show Nat.choose 1 2 = 0 by decide] at hch
    omega
  rw [h,show Nat.choose 2 2 = 1 by decide] at hch
  omega

theorem Admissible.joint_cost (h : Admissible W A B E) (hw : W.card = 5)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (hl : A.card+2 ≤ (within E A).card + (A ∩ B).card)
    (hr : B.card+2 ≤ (within E B).card + (A ∩ B).card) :
    (triplesIn E W).card ≤ rebate E A + rebate E B ∧
    (∀ X ⊆ A, X.Nonempty → (within E X).card + rebate E A ≤ X.card) ∧
    (∀ Y ⊆ B, Y.Nonempty → (within E Y).card + rebate E B ≤ Y.card) := by
  obtain ⟨_,h1,h2,h3⟩ := h.joint hw ha hb hl hr
  have hd := fun i hi => (h.2.2.2.2 i hi).1
  exact ⟨h3,fun _ hs => rebate_edges h.1 hw hd h.2.2.1 h1 hs,
    fun _ hs => rebate_edges h.1 hw hd h.2.2.2.1 h2 hs⟩

end VCShadow.FiveGraph
#print axioms VCShadow.FiveGraph.Admissible.joint_cost
