import LocalTurn

/-!
# Moving an exchange support between ordinary points

The local support can be read either from common members or from the
exchange family with its two endpoints restored. It remains unchanged
upon moving to any two distinct ordinary points in that support.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {k : ℕ} {x y z w : α} {Z : Finset α}

theorem LocalFrame.pair_subset (h : LocalFrame k F Z) (p : Available k F Z x y)
    (hz : z ∈ pairSupport F x y) (hn : z ≠ x) :
    pairSupport F x y ⊆ pairSupport F x z := by
  by_cases hzy : z = y
  · subst z;exact Subset.rfl
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  intro w hw
  by_cases hwx : w = x
  · subst w;exact in_pair.mpr ⟨A,ha,hxa,hza,hxa⟩
  by_cases hwy : w = y
  · subst w;exact in_pair.mpr ⟨A,ha,hxa,hza,hya⟩
  exact in_pair.mpr (h.paired p (h.from_pair p hz hn hzy)
    (h.from_pair p hw hwx hwy))

theorem LocalFrame.turn (h : LocalFrame k F Z) (p : Available k F Z x y)
    (hzZ : z ∉ Z) (hz : z ∈ pairSupport F x y) (hn : z ≠ x) :
    Available k F Z x z ∧ pairSupport F x z = pairSupport F x y := by
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  have hz' := h.available p.left hzZ (mem_nbr.mpr ⟨hn,A,ha,hxa,hza⟩)
  exact ⟨hz',Subset.antisymm (h.pair_subset hz'
    (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) (mem_nbr.mp (h.adjacent p)).1)
    (h.pair_subset p hz hn)⟩

theorem LocalFrame.move (h : LocalFrame k F Z) (p : Available k F Z x y)
    (hzZ : z ∉ Z) (hwZ : w ∉ Z) (hz : z ∈ pairSupport F x y) (hw : w ∈ pairSupport F x y) (hn : w ≠ z) :
    Available k F Z z w ∧ pairSupport F z w = pairSupport F x y := by
  by_cases hzx : z = x
  · subst z; exact h.turn p hwZ hw hn
  obtain ⟨hz',he⟩ := h.turn p hzZ hz hzx
  have he' := (pair_comm F z x).trans he
  obtain ⟨hw',he''⟩ := h.turn hz'.symm hwZ (he'.symm ▸ hw) hn
  exact ⟨hw',he''.trans he'⟩

theorem LocalFrame.rank_at (h : LocalFrame k F Z) (p : Available k F Z x y) :
    ∃ s, k < s ∧ (pairSupport F x y).card = s+k+2 ∧
      ∀ S ⊆ ((pairSupport F x y).erase x).erase y, S.card < s →
        ∃ U ∈ twins x y F, U.card = s ∧ S ⊆ U := by
  have hk := h.two
  obtain ⟨s,hs,hq,_,hfill⟩ := (h.near p).fills (by omega)
  have he : ((pairSupport F x y).erase x).erase y = usedPoints (twins x y F) := by
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨hiy,hh⟩ := mem_erase.mp hi
      obtain ⟨hix,hm⟩ := mem_erase.mp hh
      exact h.from_pair p hm hix hiy
    intro i hi
    obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
    obtain ⟨hx',hy',_,_⟩ := twins_lift h.ac ha
    exact mem_erase.mpr ⟨fun hh => hy' (hh ▸ hiA),mem_erase.mpr
      ⟨fun hh => hx' (hh ▸ hiA),h.back p hi⟩⟩
  obtain ⟨hn,B,hb,hxb,hyb⟩ := mem_nbr.mp (h.adjacent p)
  have hx' : x ∈ pairSupport F x y := in_pair.mpr ⟨B,hb,hxb,hyb,hxb⟩
  have hy' : y ∈ (pairSupport F x y).erase x :=
    mem_erase.mpr ⟨hn,in_pair.mpr ⟨B,hb,hxb,hyb,hyb⟩⟩
  have h1 := card_erase_add_one hx'
  have h2 := card_erase_add_one hy'
  rw [he] at h2
  exact ⟨s,hs,by omega,by rw [he];exact hfill⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LocalFrame.move
#print axioms VCShadow.FieldProof.LocalFrame.rank_at
