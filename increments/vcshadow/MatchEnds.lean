import MatchPath

/-!
# Small certificates at the two ends of an alternating obstruction

At the initial tail one set of at most d points hits all gains.
At the terminal negative member one set of at most d points hits all
losses. In particular both one-element replacement counts are bounded.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G R : Finset (Finset α)}
    {x : α} {d : ℕ} {A B U V : Finset α} {f : Finset α → Finset α}

theorem test_missing (h : ¬ Realized d G U) :
    ∃ T : Finset α, T.card ≤ d ∧ ∀ B ∈ G, T ∩ B ≠ T ∩ U := by
  unfold Realized at h
  push Not at h
  exact h

theorem hits_gains (h : ¬ Realized d (F.nonMemberSubfamily x) U) :
    ∃ Z : Finset α, Z.card ≤ d ∧ Disjoint Z U ∧
      ∀ C ∈ extensions F x U, ∃ z ∈ Z, z ∈ C \ U := by
  obtain ⟨T,hc,ht⟩ := test_missing h
  refine ⟨T \ U,(card_le_card sdiff_subset).trans hc,disjoint_sdiff.symm,?_⟩
  intro C hC
  have hs := (mem_extensions.mp hC).2.2
  have hh := inter_subset_inter (Subset.rfl : T ⊆ T) hs
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ T ∩ C ⊆ T ∩ U from fun he =>
    ht C (mem_filter.mp hC).1 (Subset.antisymm he hh))
  obtain ⟨hz',hn⟩ := mem_sdiff.mp hz
  obtain ⟨hzt,hzC⟩ := mem_inter.mp hz'
  have hzu : z ∉ U := fun hu => hn (mem_inter.mpr ⟨hzt,hu⟩)
  exact ⟨z,mem_sdiff.mpr ⟨hzt,hzu⟩,mem_sdiff.mpr ⟨hzC,hzu⟩⟩

theorem hits_losses (h : ¬ Realized d (F.memberSubfamily x) B) :
    ∃ Z ⊆ B, Z.card ≤ d ∧ ∀ U ∈ F.memberSubfamily x, U ⊆ B →
      ∃ z ∈ Z, z ∈ B \ U := by
  obtain ⟨T,hc,ht⟩ := test_missing h
  refine ⟨T ∩ B,inter_subset_right,(card_le_card inter_subset_left).trans hc,?_⟩
  intro U hU hub
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ T ∩ B ⊆ T ∩ U from fun hs =>
    ht U hU (Subset.antisymm (inter_subset_inter Subset.rfl hub) hs))
  obtain ⟨hz',hn⟩ := mem_sdiff.mp hz
  obtain ⟨hzt,hzB⟩ := mem_inter.mp hz'
  exact ⟨z,hz',mem_sdiff.mpr ⟨hzB,fun hu => hn (mem_inter.mpr ⟨hzt,hu⟩)⟩⟩

def outMoves (F : Finset (Finset α)) (x : α) (U : Finset α) :=
  (usedPoints F).filter fun i => i ∉ U ∧ i ≠ x ∧ insert i U ∈ F

def inMoves (F : Finset (Finset α)) (x : α) (B : Finset α) :=
  B.filter fun i => B.erase i ∈ F.memberSubfamily x

theorem few_out (h : ¬ Realized d (F.nonMemberSubfamily x) U) (hx : x ∉ U) :
    (outMoves F x U).card ≤ d := by
  obtain ⟨Z,hc,_,hh⟩ := hits_gains h
  refine le_trans (card_le_card ?_) hc
  intro i hi
  obtain ⟨_,hn,he,hf⟩ := mem_filter.mp hi
  have hm : insert i U ∈ extensions F x U :=
    mem_extensions.mpr ⟨hf,by simp [he.symm,hx],subset_insert _ _⟩
  obtain ⟨z,hz,hz'⟩ := hh _ hm
  obtain ⟨hj,hzu⟩ := mem_sdiff.mp hz'
  exact ((mem_insert.mp hj).resolve_right hzu) ▸ hz

theorem few_in (h : ¬ Realized d (F.memberSubfamily x) B) :
    (inMoves F x B).card ≤ d := by
  obtain ⟨Z,_,hc,hh⟩ := hits_losses h
  refine le_trans (card_le_card ?_) hc
  intro i hi
  obtain ⟨z,hz,hz'⟩ := hh _ (mem_filter.mp hi).2 (erase_subset _ _)
  obtain ⟨hzb,hn⟩ := mem_sdiff.mp hz'
  have he : z = i := by_contradiction fun h' => hn (mem_erase.mpr ⟨h',hzb⟩)
  exact he ▸ hz

theorem Conflict.sparse_ends (h : Conflict d F x R f) (hm : Matching F x R f) :
    ∃ U ∈ R, ∃ V ∈ R, (outMoves F x U).card ≤ d ∧
      Relation.ReflTransGen (jump R f) U V ∧ (inMoves F x (f V)).card ≤ d := by
  obtain ⟨A,ha,C,hc,hb,hpath,hno⟩ := h
  exact ⟨A,ha,C,hc,few_out hb (mem_memberSubfamily.mp (hm.tails ha)).2,hpath,few_in hno⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.hits_gains
#print axioms VCShadow.Descent.hits_losses
#print axioms VCShadow.Descent.Conflict.sparse_ends
