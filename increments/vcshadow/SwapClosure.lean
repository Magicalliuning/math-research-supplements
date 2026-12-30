import SwapSections

/-!
# Propagation from exact swaps

For an edge xy, the union of the members containing xy is the support of
the complete swap layer with the endpoints put back. A third point in this
union can replace either endpoint without changing the union.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} {x y z w : α} {B S : Finset α}

def pairSupport (F : Finset (Finset α)) (x y : α) :=
  usedPoints (F.filter fun A => x ∈ A ∧ y ∈ A)

theorem in_pair : z ∈ pairSupport F x y ↔ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A := by
  simp only [pairSupport,mem_used,mem_filter]
  grind

theorem pair_comm (F : Finset (Finset α)) (x y : α) :
    pairSupport F x y = pairSupport F y x := by
  ext i
  simp only [in_pair]
  grind

def ExactAll (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ x y, y ∈ nbr x F → ExactSwap k F x y

theorem ExactSwap.in_support (h : ExactSwap k F x y) (hk : 1 ≤ k)
    (hl : Large (k+1) F) (hz : z ∈ pairSupport F x y)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ usedPoints (twins x y F) := by
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  have hh := shadow_twins_support hk hl (mem_nbr.mp h.edge).1.symm ha hxa hya hza hzx hzy
  rw [← h.allFaces] at hh
  obtain ⟨T,ht,hzt⟩ := mem_used.mp hh
  obtain ⟨_,B,hb,htb⟩ := mem_shadow.mp ht
  exact mem_used.mpr ⟨B,hb,htb hzt⟩

theorem ExactSwap.joint (h : ExactSwap k F x y) (hk : 1 ≤ k) (hac : IsAC F)
    (hz : z ∈ usedPoints (twins x y F)) (hw : w ∈ usedPoints (twins x y F)) :
    ∃ A ∈ F, x ∈ A ∧ z ∈ A ∧ w ∈ A := by
  obtain ⟨s,Q,hs,hq,he⟩ := h.full
  have hsub : usedPoints (twins x y F) ⊆ Q := by
    intro i hi
    obtain ⟨A,ha,hi'⟩ := mem_used.mp hi
    rw [he] at ha
    exact (mem_powersetCard.mp ha).1 hi'
  obtain ⟨A,hA,hAQ,hAc⟩ := exists_subsuperset_card_eq
    (show ({z,w} : Finset α) ⊆ Q from insert_subset_iff.mpr
      ⟨hsub hz,singleton_subset_iff.mpr (hsub hw)⟩)
    (card_le_two.trans (by omega : 2 ≤ s)) (by omega)
  have ha : A ∈ twins x y F := he.symm ▸ mem_powersetCard.mpr ⟨hAQ,hAc⟩
  exact ⟨_,(twins_lift hac ha).2.2.1,mem_insert_self _ _,
    mem_insert_of_mem (hA (mem_insert_self _ _)),
    mem_insert_of_mem (hA (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem ExactAll.back (h : ExactAll k F) (hk : 1 ≤ k) (hac : IsAC F)
    (hl : Large (k+1) F) (hy : y ∈ nbr x F)
    (hw : w ∈ usedPoints (twins x y F)) : w ∈ pairSupport F x y := by
  obtain ⟨hne,A,ha,hxa,hya⟩ := mem_nbr.mp hy
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun hs => by
    have := (hl _ ha).trans ((card_le_card hs).trans card_le_two)
    omega)
  obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hzn
  by_cases he : w = z
  · exact in_pair.mpr ⟨A,ha,hxa,hya,he.symm ▸ hza⟩
  have hxw : w ≠ x := by
    obtain ⟨B,hb,hwb⟩ := mem_used.mp hw
    exact fun hh => (twins_lift hac hb).1 (hh ▸ hwb)
  have hxz := h x z (mem_nbr.mpr ⟨hzn.1,A,ha,hxa,hza⟩)
  have hz' := (h x y hy).in_support hk hl (in_pair.mpr ⟨A,ha,hxa,hya,hza⟩) hzn.1 hzn.2
  have hw' := hxz.in_support hk hl (in_pair.mpr ((h x y hy).joint hk hac hz' hw)) hxw he
  have hy' := hxz.in_support hk hl (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) hne (Ne.symm hzn.2)
  exact in_pair.mpr (hxz.joint hk hac hy' hw')

theorem ExactAll.pair_subset (h : ExactAll k F) (hk : 1 ≤ k) (hac : IsAC F)
    (hl : Large (k+1) F) (hy : y ∈ nbr x F)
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
  have e := h x y hy
  exact in_pair.mpr (e.joint hk hac (e.in_support hk hl hz hn hzy)
    (e.in_support hk hl hw hwx hwy))

theorem ExactAll.turn (h : ExactAll k F) (hk : 1 ≤ k) (hac : IsAC F)
    (hl : Large (k+1) F) (hy : y ∈ nbr x F)
    (hz : z ∈ pairSupport F x y) (hn : z ≠ x) :
    z ∈ nbr x F ∧ pairSupport F x z = pairSupport F x y := by
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  have hz' := mem_nbr.mpr ⟨hn,A,ha,hxa,hza⟩
  exact ⟨hz',Subset.antisymm (h.pair_subset hk hac hl hz'
    (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) (mem_nbr.mp hy).1)
    (h.pair_subset hk hac hl hy hz hn)⟩

theorem ExactAll.move (h : ExactAll k F) (hk : 1 ≤ k) (hac : IsAC F)
    (hl : Large (k+1) F) (hy : y ∈ nbr x F)
    (hz : z ∈ pairSupport F x y) (hw : w ∈ pairSupport F x y) (hn : w ≠ z) :
    w ∈ nbr z F ∧ pairSupport F z w = pairSupport F x y := by
  by_cases hzx : z = x
  · subst z; exact h.turn hk hac hl hy hw hn
  obtain ⟨hz',he⟩ := h.turn hk hac hl hy hz hzx
  have he' := (pair_comm F z x).trans he
  obtain ⟨hw',he''⟩ := h.turn hk hac hl (nbr_symm.mp hz') (he'.symm ▸ hw) hn
  exact ⟨hw',he''.trans he'⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.ExactAll.move
