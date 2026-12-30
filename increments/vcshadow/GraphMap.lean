import GraphProof
import Mathlib.Data.Fintype.EquivFin

/-! Transport the verified graph bounds to any five-element support. -/
namespace VCShadow.FiveGraph
open Finset
variable {α β : Type*}

theorem lift_subset [DecidableEq α] (e : β ↪ α)
    {P : Finset α} {Q : Finset β} (h : P ⊆ Q.map e) :
    ∃ S ⊆ Q, S.map e = P := by
  refine ⟨Q.filter (fun i => e i ∈ P),filter_subset _ _,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hv).2
  intro hi
  obtain ⟨v,hv,rfl⟩ := mem_map.mp (h hi)
  exact mem_map.mpr ⟨v,mem_filter.mpr ⟨hv,hi⟩,rfl⟩

variable [DecidableEq α] {W A B : Finset α} {E : Finset (Finset α)}

theorem within_map (p : V ↪ α) (G : Finset Edge) (U : Edge) :
    (within (G.map (mapEmbedding p).toEmbedding) (U.map p)).card = (within G U).card := by
  rw [within,filter_map,card_map]
  apply congrArg card
  ext e
  simp only [within,mem_filter,Function.comp_apply,show (mapEmbedding p).toEmbedding e = e.map p from rfl,map_subset_map]

theorem tri_map (p : V ↪ α) (G : Finset Edge) (U : Edge) :
    (triplesIn (G.map (mapEmbedding p).toEmbedding) (U.map p)).card = (triplesIn G U).card := by
  rw [triplesIn,powersetCard_map,filter_map,card_map]
  apply congrArg card
  ext e
  simp only [triplesIn,mem_filter,Function.comp_apply,show (mapEmbedding p).toEmbedding e = e.map p from rfl,powersetCard_map,map_subset_map]

theorem degree_map (p : V ↪ α) (G : Finset Edge) (v : V) :
    degree (G.map (mapEmbedding p).toEmbedding) (p v) = degree G v := by
  rw [degree,filter_map,card_map]
  apply congrArg card
  ext e
  simp only [mem_filter,Function.comp_apply,show (mapEmbedding p).toEmbedding e = e.map p from rfl,mem_map' p]

theorem rebate_map (p : V ↪ α) (G : Finset Edge) (U : Edge) :
    rebate (G.map (mapEmbedding p).toEmbedding) (U.map p) = rebate G U := by
  rw [rebate,within_map,card_map,tri_map,rebate]

theorem Admissible.numbered (h : Admissible W A B E) (hw : W.card = 5) :
    ∃ (p : V ↪ α) (G : Finset Edge) (U R : Edge),
      univ.map p = W ∧ G.map (mapEmbedding p).toEmbedding = E ∧
      U.map p = A ∧ R.map p = B ∧ Admissible univ U R G := by
  let p : V ↪ α := (Finset.equivFinOfCardEq hw).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ W))
  have hp : univ.map p = W := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨v,_,rfl⟩ := mem_map.mp hi
      exact ((Finset.equivFinOfCardEq hw).symm v).property
    rw [hw,card_map,card_univ,Fintype.card_fin]
  obtain ⟨hs,hm,ha,hb,hd⟩ := h
  rw [← hp,powersetCard_map] at hs
  rw [← hp] at ha hb
  obtain ⟨G,hg,he⟩ := lift_subset _ hs
  obtain ⟨U,hu,hU⟩ := lift_subset _ ha
  obtain ⟨R,hr,hR⟩ := lift_subset _ hb
  refine ⟨p,G,U,R,hp,he,hU,hR,hg,by rw [← he,card_map] at hm;exact hm,hu,hr,?_⟩
  intro v hv
  have hh := hd (p v) (hp ▸ mem_map_of_mem p hv)
  rw [← he,← hU,← hR,degree_map] at hh
  simpa only [mem_map' p] using hh

theorem Admissible.free (h : Admissible W A B E) (hw : W.card = 5)
    (ha : 4 ≤ A.card) (he : A.card+1 ≤ (within E A).card) :
    E.card ≤ 7 ∧ (triplesIn E W).card ≤ 2 ∧ B.card ≤ 3 := by
  obtain ⟨p,G,U,R,hp,hg,hu,hr,hc⟩ := h.numbered hw
  rw [← hu,card_map] at ha
  rw [← hu,← hg,card_map,within_map] at he
  rw [← hg,← hr,← hp,card_map,card_map,tri_map]
  exact free_bound hc ha he

theorem Admissible.joint (h : Admissible W A B E) (hw : W.card = 5)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (hl : A.card+2 ≤ (within E A).card + (A ∩ B).card)
    (hr : B.card+2 ≤ (within E B).card + (A ∩ B).card) :
    E.card ≤ 6 ∧ (within E A).card ≤ A.card ∧ (within E B).card ≤ B.card ∧
      (triplesIn E W).card ≤ rebate E A + rebate E B := by
  obtain ⟨p,G,U,R,hp,hg,hU,hR,hc⟩ := h.numbered hw
  rw [← hU,card_map] at ha
  rw [← hR,card_map] at hb
  rw [← hU,← hR,← hg,card_map,within_map,← map_inter,card_map] at hl hr
  rw [← hg,← hU,← hR,← hp,card_map,card_map,card_map,within_map,within_map,tri_map,
    rebate_map,rebate_map]
  exact joint_bound hc ha hb hl hr

end VCShadow.FiveGraph
#print axioms VCShadow.FiveGraph.Admissible.free
#print axioms VCShadow.FiveGraph.Admissible.joint
