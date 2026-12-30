import LocalOmissions

/-!
# Deleting any member leaves a connected incidence system

For a minimal tight family, the members other than a specified one
cannot be partitioned into two nonempty families with disjoint shadows.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {d : ℕ}
    {B T : Finset α}

theorem Tight.erase_crossing (ht : Tight d F) (hb : B ∈ F)
    (hg : G ⊂ F.erase B) (hn : G.Nonempty) :
    ∃ T ∈ shadow d G, T ∈ shadow d (F.erase B \ G) := by
  have hm := card_lt_card hg
  have hc := card_sdiff_add_card_eq_card hg.1
  have he := card_erase_add_one hb
  have hsub : G ⊂ F := ⟨hg.1.trans (erase_subset _ _),
    fun hh => notMem_erase _ _ (hg.1 (hh hb))⟩
  have hs : F.erase B \ G ⊂ F := ⟨sdiff_subset.trans (erase_subset _ _),
    fun hh => notMem_erase _ _ (mem_sdiff.mp (hh hb)).1⟩
  have := ht.strict _ hsub hn
  have := ht.strict _ hs (card_pos.mp (by omega))
  have := ht.equal
  have := card_le_card (union_subset (shadow_mono (d := d) hsub.1) (shadow_mono hs.1))
  have := card_union_add_card_inter (shadow d G) (shadow d (F.erase B \ G))
  obtain ⟨S,hS⟩ := card_pos.mp
    (show 0 < (shadow d G ∩ shadow d (F.erase B \ G)).card by omega)
  exact ⟨S,mem_inter.mp hS⟩

namespace Lubell

def fresh (F : Finset (Finset α)) (B S : Finset α) :=
  (usedPoints F \ B).filter fun i => ∃ A ∈ F, S ⊆ A ∧ i ∈ A

theorem fresh_count {S : Finset α} (hb : B ∈ F) (hs : S ⊆ B) (hc : S.card+1 = d) :
    (fresh F B S).card + (gaps d F S).card = (usedPoints F \ B).card := by
  have he : fresh F B S ∪ gaps d F S = usedPoints F \ B := by
    ext i
    have sub : i ∉ B → i ∉ S := fun hn hi => hn (hs hi)
    constructor
    · intro hi
      rcases mem_union.mp hi with h | h
      · exact (mem_filter.mp h).1
      obtain ⟨hiU,hn,hh⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨hiU,fun hiB => hh (mem_shadow.mpr
        ⟨(card_insert_of_notMem hn).trans hc,B,hb,insert_subset_iff.mpr ⟨hiB,hs⟩⟩)⟩
    intro hi
    obtain ⟨hiU,hn⟩ := mem_sdiff.mp hi
    by_cases h : insert i S ∈ shadow d F
    · obtain ⟨_,A,ha,hiA⟩ := mem_shadow.mp h
      obtain ⟨h1,h2⟩ := insert_subset_iff.mp hiA
      exact mem_union_left _ (mem_filter.mpr ⟨hi,A,ha,h2,h1⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hiU,sub hn,h⟩)
  have hd : Disjoint (fresh F B S) (gaps d F S) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨_,A,ha,hS,hiA⟩ := mem_filter.mp hi
    obtain ⟨_,hn,hno⟩ := mem_filter.mp hj
    exact hno (mem_shadow.mpr
      ⟨(card_insert_of_notMem hn).trans hc,A,ha,insert_subset_iff.mpr ⟨hiA,hS⟩⟩)
  exact (card_union_of_disjoint hd).symm.trans (congrArg card he)

theorem narrow_near (hd : 1 ≤ d) (ht : Tight d F) (hb : B ∈ F)
    (hsmall : ∀ S ⊆ B, S.card+1 = d → (fresh F B S).card ≤ 1) :
    ∀ A ∈ F, (A \ B).card ≤ 1 := by
  let G := F.filter (fun A => (A \ B).card ≤ 1)
  have hne : G.Nonempty := ⟨B,mem_filter.mpr ⟨hb,by simp⟩⟩
  intro A ha
  by_contra! hh
  have hs : G ⊂ F := ⟨filter_subset _ _,fun he => hh.not_ge (mem_filter.mp (he ha)).2⟩
  obtain ⟨T,htG,htC⟩ := ht.crossing hs hne
  obtain ⟨hc,X,hX,hTX⟩ := mem_shadow.mp htG
  obtain ⟨_,Y,hY,hTY⟩ := mem_shadow.mp htC
  obtain ⟨hy,hnot⟩ := mem_sdiff.mp hY
  apply hnot
  refine mem_filter.mpr ⟨hy,?_⟩
  have hle := (card_le_card (sdiff_subset_sdiff hTX (Subset.rfl : B ⊆ B))).trans
    (mem_filter.mp hX).2
  have he := card_sdiff_add_card_inter T B
  obtain ⟨S,hS,hsc⟩ := exists_subset_card_eq (show d-1 ≤ (T ∩ B).card by omega)
  have hsub : Y \ B ⊆ fresh F B S := by
    intro i hi
    obtain ⟨hiY,hiB⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨in_used hy hiY,hiB⟩,Y,hy,
      hS.trans (inter_subset_left.trans hTY),hiY⟩
  exact (card_le_card hsub).trans (hsmall S (hS.trans inter_subset_right) (by omega))

end Lubell
end VCShadow
#print axioms VCShadow.Tight.erase_crossing
