import LocalOutside

/-!
# From exchange faces to common members

Two ordinary points on an exchange support lie on lifts at either
endpoint. Rotating to that pair and lifting back gives a common
member of the original endpoints and a third ordinary point.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {k : ℕ} {x y z w : α} {Z A : Finset α}

theorem LocalFrame.third (h : LocalFrame k F Z) (p : Available k F Z x y) :
    ∃ z ∉ Z, z ≠ x ∧ z ≠ y ∧ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (h.two.trans (h.ordinary p))
  obtain ⟨hu',huz⟩ := mem_sdiff.mp hu
  obtain ⟨hv',hvz⟩ := mem_sdiff.mp hv
  obtain ⟨hx,hy⟩ := h.ends_out x y
  have hux : u ≠ x := fun he => hx (he ▸ hu')
  have huy : u ≠ y := fun he => hy (he ▸ hu')
  have hvx : v ≠ x := fun he => hx (he ▸ hv')
  have hvy : v ≠ y := fun he => hy (he ▸ hv')
  obtain ⟨A,ha,hxa,hua,hva⟩ := h.paired p hu' hv'
  rw [exchange_symm h.ac x y] at hu' hv'
  obtain ⟨B,hb,hyb,hub,hvb⟩ := h.paired p.symm hu' hv'
  have p' := h.available huz hvz (mem_nbr.mpr ⟨huv.symm,A,ha,hua,hva⟩)
  have h1 := h.support huz hvz huv ha hua hva hxa hux.symm hvx.symm
  have h2 := h.support huz hvz huv hb hub hvb hyb huy.symm hvy.symm
  obtain ⟨C,hc,huc,hxc,hyc⟩ := h.paired p' h1 h2
  exact ⟨u,huz,hux,huy,C,hc,hxc,hyc,huc⟩

theorem LocalFrame.adjacent (h : LocalFrame k F Z) (p : Available k F Z x y) :
    y ∈ nbr x F := by
  obtain ⟨_,_,_,_,A,ha,hxa,hya,_⟩ := h.third p
  exact mem_nbr.mpr ⟨p.ne.symm,A,ha,hxa,hya⟩

theorem LocalFrame.from_pair (h : LocalFrame k F Z) (p : Available k F Z x y)
    (hz : z ∈ pairSupport F x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ usedPoints (twins x y F) := by
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  exact h.support p.left p.right p.ne ha hxa hya hza hzx hzy

theorem LocalFrame.back (h : LocalFrame k F Z) (p : Available k F Z x y)
    (hw : w ∈ usedPoints (twins x y F)) : w ∈ pairSupport F x y := by
  obtain ⟨z,hz,hzx,hzy,A,ha,hxa,hya,hza⟩ := h.third p
  by_cases he : w = z
  · exact in_pair.mpr ⟨A,ha,hxa,hya,he.symm ▸ hza⟩
  have hwx : w ≠ x := fun hh => (h.ends_out x y).1 (hh ▸ hw)
  have q := h.available p.left hz (mem_nbr.mpr ⟨hzx,A,ha,hxa,hza⟩)
  have hz' := h.from_pair p (in_pair.mpr ⟨A,ha,hxa,hya,hza⟩) hzx hzy
  have hw' := h.from_pair q (in_pair.mpr (h.paired p hz' hw)) hwx he
  have hy' := h.from_pair q (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) p.ne.symm hzy.symm
  exact in_pair.mpr (h.paired q hy' hw')

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LocalFrame.third
#print axioms VCShadow.FieldProof.LocalFrame.back
