import FullTwinTrace

/-!
# Exclusion of a full exchange layer at the projection ceiling

If an endpoint occurs in a member, that member has no other point
outside Q. Antichain maximality against the exchange layer forces its
retained size to be m. This makes the projection uniform, leaving no
room for the lower faces in the projected shadow.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {k m : ℕ} {Q A : Finset α} {x y : α}

theorem TopExchange.endpoint (h : TopExchange k m F x y Q)
    (ha : A ∈ F) (hp : x ∈ A ∨ y ∈ A) : (Q ∩ A).card = m := by
  have hmax := (card_le_card (inter_subset_inter h.away (Subset.rfl : A ⊆ A))).trans
    (h.maximum A ha)
  obtain ⟨U,hsu,hu,hc⟩ := exists_subsuperset_card_eq
    (show Q ∩ A ⊆ Q from inter_subset_left) hmax (show m ≤ Q.card by rw [h.size];omega)
  obtain ⟨_,_,hx,hy⟩ := twins_lift h.ac (h.full (mem_powersetCard.mpr ⟨hu,hc⟩))
  have hd := h.outside ha
  have aux (w : α) (hw : w ∈ A) (hn : w ∉ Q) (hf : insert w U ∈ F) :
      (Q ∩ A).card = m := by
    have hwa : w ∈ A \ Q := mem_sdiff.mpr ⟨hw,hn⟩
    have hsub : A ⊆ insert w U := by
      intro i hi
      by_cases hiq : i ∈ Q
      · exact mem_insert_of_mem (hsu (mem_inter.mpr ⟨hiq,hi⟩))
      exact mem_insert.mpr (Or.inl
        (card_le_one.mp hd i (mem_sdiff.mpr ⟨hi,hiq⟩) w hwa))
    have he := h.ac _ ha _ hf hsub
    have hwU : w ∉ U := fun hh => hn (hu hh)
    have hsize := congrArg card he
    rw [card_insert_of_notMem hwU,hc] at hsize
    have hs := card_sdiff_add_card_inter A Q
    rw [inter_comm] at hs
    omega
  exact hp.elim (fun hh => aux x hh h.no_x hx) (fun hh => aux y hh h.no_y hy)

theorem TopExchange.uniform (h : TopExchange k m F x y Q) :
    ∀ U ∈ cut x y F, U.card = m := by
  intro U hu
  rw [cut_as_trace] at hu
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  have hmax := h.maximum A ha
  change (restOf x y ∩ A).card = m
  by_cases hp : x ∈ A ∨ y ∈ A
  · have hs := card_le_card (inter_subset_inter h.away (Subset.rfl : A ⊆ A))
    have he := h.endpoint ha hp
    omega
  push Not at hp
  have hsub : A ⊆ restOf x y :=
    fun _ hi => mem_erase.mpr ⟨fun he => hp.2 (he ▸ hi),
      mem_erase.mpr ⟨fun he => hp.1 (he ▸ hi),mem_univ _⟩⟩
  exact le_antisymm hmax ((h.minimum A ha).trans (card_le_card (subset_inter hsub Subset.rfl)))

theorem TopExchange.impossible (h : TopExchange k m F x y Q) : False := by
  have hm := h.room
  have hv := project_vc (project_vc h.vc x) y
  have hle : (cut x y F).card ≤ (shadow (k+1) (cut x y F)).card :=
    (uniform_coherent (show k+1 ≤ m by omega) h.uniform).transfer.bound hv
  have hsub : shadow (k+1) (cut x y F) ⊆ cut x y (shadow (k+1) F) := by
    intro S hs
    obtain ⟨hc,A,ha,hsa⟩ := mem_shadow.mp hs
    obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
    have hx : x ∉ S := fun hi => notMem_erase _ _ (mem_erase.mp (hsa hi)).2
    have hy : y ∉ S := fun hi => notMem_erase _ _ (hsa hi)
    exact in_cut.mpr ⟨S,mem_shadow.mpr
      ⟨hc,B,hb,hsa.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,
      by rw [erase_eq_of_notMem hx,erase_eq_of_notMem hy]⟩
  have he := eq_of_subset_of_card_le hsub (h.equal.ge.trans hle)
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show k ≤ Q.card by rw [h.size];omega)
  obtain ⟨U,hsu,_,hx,_⟩ := h.lift hs (by omega)
  have hsx : x ∉ S := fun hh => h.no_x (hs hh)
  have hsy : y ∉ S := fun hh => h.no_y (hs hh)
  have hmem : S ∈ cut x y (shadow (k+1) F) :=
    in_cut.mpr ⟨insert x S,mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hsx,hc],_,hx,insert_subset_insert _ hsu⟩,
      by rw [erase_insert hsx,erase_eq_of_notMem hsy]⟩
  rw [← he] at hmem
  have := (mem_shadow.mp hmem).1
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TopExchange.impossible
