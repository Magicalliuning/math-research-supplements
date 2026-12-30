import NearOutside

/-!
# Propagation through near-complete exchanges

Every two points of a near-complete exchange support occur together
on a lift. This suffices for the support propagation of SwapClosure.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {k : ℕ} {x y z w : α} {B : Finset α}

structure NearPairs (k : ℕ) (F : Finset (Finset α)) : Prop extends StableFrame k F where
  localShape : ∀ x y, y ∈ nbr x F → NearComplete k (twins x y F)

omit [Fintype α] in
theorem NearPairs.joint (h : NearPairs k F) (hy : y ∈ nbr x F)
    (hz : z ∈ usedPoints (twins x y F)) (hw : w ∈ usedPoints (twins x y F)) :
    ∃ A ∈ F, x ∈ A ∧ z ∈ A ∧ w ∈ A := by
  have hk := h.two
  obtain ⟨s,hs,_,_,hfill⟩ := (h.localShape x y hy).fills (by omega)
  obtain ⟨A,ha,_,hA⟩ := hfill {z,w} (insert_subset_iff.mpr
    ⟨hz,singleton_subset_iff.mpr hw⟩) (card_le_two.trans_lt (by omega))
  exact ⟨_,(twins_lift h.ac ha).2.2.1,mem_insert_self _ _,
    mem_insert_of_mem (hA (mem_insert_self _ _)),
    mem_insert_of_mem (hA (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem NearPairs.from_pair (h : NearPairs k F) (hy : y ∈ nbr x F)
    (hz : z ∈ pairSupport F x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ usedPoints (twins x y F) := by
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  exact h.support (mem_nbr.mp hy).1.symm ha hxa hya hza hzx hzy

theorem NearPairs.back (h : NearPairs k F) (hy : y ∈ nbr x F)
    (hw : w ∈ usedPoints (twins x y F)) : w ∈ pairSupport F x y := by
  obtain ⟨hne,A,ha,hxa,hya⟩ := mem_nbr.mp hy
  have hk := h.two
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun hs => by
    have := (h.large _ ha).trans ((card_le_card hs).trans card_le_two)
    omega)
  obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hzn
  by_cases he : w = z
  · exact in_pair.mpr ⟨A,ha,hxa,hya,he.symm ▸ hza⟩
  have hxw : w ≠ x := by
    obtain ⟨B,hb,hwb⟩ := mem_used.mp hw
    exact fun hh => (twins_lift h.ac hb).1 (hh ▸ hwb)
  have hxz := mem_nbr.mpr ⟨hzn.1,A,ha,hxa,hza⟩
  have hz' := h.from_pair hy (in_pair.mpr ⟨A,ha,hxa,hya,hza⟩) hzn.1 hzn.2
  have hw' := h.from_pair hxz (in_pair.mpr (h.joint hy hz' hw)) hxw he
  have hy' := h.from_pair hxz (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) hne (Ne.symm hzn.2)
  exact in_pair.mpr (h.joint hxz hy' hw')

theorem NearPairs.pair_subset (h : NearPairs k F) (hy : y ∈ nbr x F)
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
  exact in_pair.mpr (h.joint hy (h.from_pair hy hz hn hzy)
    (h.from_pair hy hw hwx hwy))

theorem NearPairs.turn (h : NearPairs k F) (hy : y ∈ nbr x F)
    (hz : z ∈ pairSupport F x y) (hn : z ≠ x) :
    z ∈ nbr x F ∧ pairSupport F x z = pairSupport F x y := by
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  have hz' := mem_nbr.mpr ⟨hn,A,ha,hxa,hza⟩
  exact ⟨hz',Subset.antisymm (h.pair_subset hz'
    (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) (mem_nbr.mp hy).1)
    (h.pair_subset hy hz hn)⟩

theorem NearPairs.move (h : NearPairs k F) (hy : y ∈ nbr x F)
    (hz : z ∈ pairSupport F x y) (hw : w ∈ pairSupport F x y) (hn : w ≠ z) :
    w ∈ nbr z F ∧ pairSupport F z w = pairSupport F x y := by
  by_cases hzx : z = x
  · subst z; exact h.turn hy hw hn
  obtain ⟨hz',he⟩ := h.turn hy hz hzx
  have he' := (pair_comm F z x).trans he
  obtain ⟨hw',he''⟩ := h.turn (nbr_symm.mp hz') (he'.symm ▸ hw) hn
  exact ⟨hw',he''.trans he'⟩

theorem NearPairs.rank_at (h : NearPairs k F) (hy : y ∈ nbr x F) :
    ∃ s, k < s ∧ (pairSupport F x y).card = s+k+2 ∧
      ∀ S ⊆ ((pairSupport F x y).erase x).erase y, S.card < s →
        ∃ U ∈ twins x y F, U.card = s ∧ S ⊆ U := by
  have hk := h.two
  obtain ⟨s,hs,hq,_,hfill⟩ := (h.localShape x y hy).fills (by omega)
  have he : ((pairSupport F x y).erase x).erase y = usedPoints (twins x y F) := by
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨hiy,hh⟩ := mem_erase.mp hi
      obtain ⟨hix,hm⟩ := mem_erase.mp hh
      exact h.from_pair hy hm hix hiy
    intro i hi
    obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
    obtain ⟨hx',hy',_,_⟩ := twins_lift h.ac ha
    exact mem_erase.mpr ⟨fun hh => hy' (hh ▸ hiA),mem_erase.mpr
      ⟨fun hh => hx' (hh ▸ hiA),h.back hy hi⟩⟩
  obtain ⟨hn,B,hb,hxb,hyb⟩ := mem_nbr.mp hy
  have hx' : x ∈ pairSupport F x y := in_pair.mpr ⟨B,hb,hxb,hyb,hxb⟩
  have hy' : y ∈ (pairSupport F x y).erase x :=
    mem_erase.mpr ⟨hn,in_pair.mpr ⟨B,hb,hxb,hyb,hyb⟩⟩
  have h1 := card_erase_add_one hx'
  have h2 := card_erase_add_one hy'
  rw [he] at h2
  exact ⟨s,hs,by omega,by rw [he];exact hfill⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.NearPairs.move
#print axioms VCShadow.FieldProof.NearPairs.rank_at
