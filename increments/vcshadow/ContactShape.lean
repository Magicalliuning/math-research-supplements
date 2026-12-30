import ContactCount

/-!
# Contact patterns on the two exceptional points

A core point meeting one exceptional point either avoids the other,
or meets both together. The ordinary graph has at most two triangles.
-/
namespace VCShadow.Sections.FanOrder
open Finset FiveGraph
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {t x y z w : α} {W : Finset α}

theorem alone_bounds (h : FanOrder F t x y z w W)
    (he : z ∈ nbr t F) (hn : w ∉ thirds F t z) :
    (petalGraph F t W).card ≤ 7 ∧ (triplesIn (petalGraph F t W) W).card ≤ 2 ∧
    w ∉ nbr t F := by
  have heq := h.seen_only hn
  have hlow := h.contact_size he
  rw [heq] at hlow
  have hle := h.except_count he
  have hzero : nbr w (pointPair F t z) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hi =>
    hn (h.except_used ▸ (mem_filter.mp (nbr_symm.mp hi)).1)
  rw [heq,← pair_count w,hzero,card_empty,zero_add] at hle
  obtain ⟨h1,h2,h3⟩ := h.fits.free h.fan.five hlow
    (hle.trans_le (card_le_card h.except_projection))
  refine ⟨h1,h2,fun hw => ?_⟩
  have hn' : z ∉ thirds F t w := fun hz => hn (h.flip.two_contact hz)
  have hge := h.flip.contact_size hw
  rw [h.flip.seen_only hn'] at hge
  omega

theorem together_sizes (h : FanOrder F t x y z w W) (hw : w ∈ thirds F t z) :
    3 ≤ (contacts F t z W).card ∧
    (contacts F t z W).card + 2 ≤
      (within (petalGraph F t W) (contacts F t z W)).card +
      (contacts F t z W ∩ contacts F t w W).card := by
  obtain ⟨_,_,A,hA,ht,hz,_⟩ := mem_thirds.mp hw
  have he := mem_nbr.mpr ⟨h.z_out.2.1,A,hA,ht,hz⟩
  have hge := h.contact_size he
  have hle := h.except_count he
  have hn : w ∉ contacts F t z W := fun hh => h.flip.z_out.2.2.2.2 (mem_inter.mp hh).1
  rw [h.seen_both hw,card_insert_of_notMem hn] at hge hle
  have := pair_count w (pointPair F t z)
  have := card_le_card h.common_neighbors
  have := card_le_card h.except_projection
  omega

theorem together_bounds (h : FanOrder F t x y z w W) (hw : w ∈ thirds F t z) :
    let E := petalGraph F t W
    let A := contacts F t z W
    let B := contacts F t w W
    (triplesIn E W).card ≤ rebate E A + rebate E B ∧
    (∀ X ⊆ A, X.Nonempty → (within E X).card + rebate E A ≤ X.card) ∧
    (∀ Y ⊆ B, Y.Nonempty → (within E Y).card + rebate E B ≤ Y.card) := by
  obtain ⟨ha,hl⟩ := h.together_sizes hw
  obtain ⟨hb,hr⟩ := h.flip.together_sizes (h.two_contact hw)
  rw [inter_comm] at hr
  exact h.fits.joint_cost h.fan.five ha hb hl hr

theorem triangle_bound (h : FanOrder F t x y z w W) (he : z ∈ nbr t F) :
    (triplesIn (petalGraph F t W) W).card ≤ 2 := by
  by_cases hw : w ∈ thirds F t z
  · exact (h.together_bounds hw).1.trans (Nat.add_le_add (rebate_le _ _) (rebate_le _ _))
  exact (h.alone_bounds he hw).2.1

end VCShadow.Sections.FanOrder
#print axioms VCShadow.Sections.FanOrder.alone_bounds
#print axioms VCShadow.Sections.FanOrder.together_bounds
#print axioms VCShadow.Sections.FanOrder.triangle_bound
