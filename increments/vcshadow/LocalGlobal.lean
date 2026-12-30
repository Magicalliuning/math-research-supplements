import LocalSupport

/-!
# A shared shadow face connects ordinary supports

If the common face has no ordinary points, choosing one ordinary
point on either side still gives at least two shadow exchanges.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {k : ℕ} {x y z w : α} {Z A B : Finset α}

omit [Fintype α] in
theorem LocalFrame.across (h : LocalFrame k F Z) (ha : A ∈ F) (hb : B ∈ F)
    (hc : k+1 ≤ (A ∩ B).card)
    (hz : z ∈ A \ Z) (hw : w ∈ B \ Z) (hzb : z ∉ B) (hwa : w ∉ A) :
    Available k F Z z w := by
  obtain ⟨hza,hzZ⟩ := mem_sdiff.mp hz
  obtain ⟨hwb,hwZ⟩ := mem_sdiff.mp hw
  have hzw : z ≠ w := fun he => hzb (he.symm ▸ hwb)
  refine ⟨hzZ,hwZ,?_⟩
  have hsub : (A ∩ B).powersetCard k ⊆ twins z w (shadow (k+1) F) := by
    intro T ht
    obtain ⟨ht',htc⟩ := mem_powersetCard.mp ht
    have hzt : z ∉ T := fun hh => hzb (mem_inter.mp (ht' hh)).2
    have hwt : w ∉ T := fun hh => hwa (mem_inter.mp (ht' hh)).1
    exact (twins_iff (shadow_ac _ _)).mpr ⟨hzt,hwt,
      mem_shadow.mpr ⟨by rw [card_insert_of_notMem hzt,htc],A,ha,
        insert_subset_iff.mpr ⟨hza,ht'.trans inter_subset_left⟩⟩,
      mem_shadow.mpr ⟨by rw [card_insert_of_notMem hwt,htc],B,hb,
        insert_subset_iff.mpr ⟨hwb,ht'.trans inter_subset_right⟩⟩,hzw⟩
  have hk := h.two
  have hh := choose_floor (by omega : 1 ≤ k) (by omega : 1+k ≤ (A ∩ B).card)
  rw [Nat.choose_one_right] at hh
  have := card_le_card hsub
  rw [card_powersetCard] at this
  omega

theorem LocalFrame.propagate (h : LocalFrame k F Z) (p : Available k F Z x y)
    (hz : z ∈ pairSupport F x y) (hzZ : z ∉ Z) (hb : B ∈ F) (hzb : z ∈ B) :
    B ⊆ pairSupport F x y := by
  by_cases he : z = x
  · subst z
    exact h.through p hb hzb
  obtain ⟨q,heq⟩ := h.turn p hzZ hz he
  rw [← heq,pair_comm F x z]
  exact h.through q.symm hb hzb

theorem LocalFrame.connect (h : LocalFrame k F Z) (p : Available k F Z x y)
    (ha : A ∈ F) (hb : B ∈ F) (hc : k+1 ≤ (A ∩ B).card)
    (ha' : A ⊆ pairSupport F x y) : B ⊆ pairSupport F x y := by
  have hk := h.two
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A \ Z).card by
    have := h.sep.outside A ha
    omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (B \ Z).card by
    have := h.sep.outside B hb
    omega)
  obtain ⟨hia,hiz⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hjz⟩ := mem_sdiff.mp hj
  by_cases hib : i ∈ B
  · exact h.propagate p (ha' hia) hiz hb hib
  by_cases hja : j ∈ A
  · exact h.propagate p (ha' hja) hjz hb hjb
  have q := h.across ha hb hc hi hj hib hja
  obtain ⟨_,C,hC,hiC,hjC⟩ := mem_nbr.mp (h.adjacent q)
  have hh := h.propagate p (ha' hia) hiz hC hiC
  exact h.propagate p (hh hjC) hjz hb hjb

theorem LocalFrame.global (h : LocalFrame k F Z) (p : Available k F Z x y) :
    pairSupport F x y = usedPoints F := by
  let W := pairSupport F x y
  have hs : W ⊆ usedPoints F := by
    intro i hi
    obtain ⟨B,hb,_,_,hib⟩ := in_pair.mp hi
    exact in_used hb hib
  refine Subset.antisymm hs ?_
  let G := F.filter (· ⊆ W)
  have hg : G ⊆ F := filter_subset _ _
  have hn : G.Nonempty := by
    obtain ⟨_,B,hb,hxb,_⟩ := mem_nbr.mp (h.adjacent p)
    exact ⟨B,mem_filter.mpr ⟨hb,h.through p hb hxb⟩⟩
  have hall : F ⊆ G := by
    by_contra hno
    obtain ⟨T,ht,ht'⟩ := h.cross ⟨hg,hno⟩ hn
    obtain ⟨hc,B,hb,htb⟩ := mem_shadow.mp ht
    obtain ⟨_,C,hc',htc⟩ := mem_shadow.mp ht'
    obtain ⟨hcf,hcn⟩ := mem_sdiff.mp hc'
    exact hcn (mem_filter.mpr ⟨hcf,h.connect p (hg hb) hcf
      (hc.ge.trans (card_le_card (subset_inter htb htc))) (mem_filter.mp hb).2⟩)
  intro i hi
  obtain ⟨B,hb,hB⟩ := mem_used.mp hi
  exact (mem_filter.mp (hall hb)).2 hB

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LocalFrame.global
