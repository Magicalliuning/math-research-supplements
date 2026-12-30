import SparseMinimum

/-!
# Saturation of all pairs when the minimal coordinate set has size m+1

The central trace and the single-point omissions supply m larger rows
through every pair, already saturating the global upper bound.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q R A : Finset α} {m k : ℕ}

theorem TallCore.center_rows (h : TallCore m F Q) (hac : IsAC F) (hq : Q.card = m+1)
    (hm : 2 ≤ m) :
    ∃ H ⊆ upper m F, H.card = m+2 ∧
      ∀ R ⊆ Q, R.card = 2 → m ≤ (H.filter fun A => R ⊆ A).card := by
  classical
  obtain ⟨A,ha,hlarge⟩ := h.high
  have hqa : Q ⊆ A := inter_eq_left.mp
    (eq_of_subset_of_card_le inter_subset_left (by omega : Q.card ≤ (Q ∩ A).card))
  have hA : A ∈ upper m F := upper_iff.mpr ⟨ha,hlarge.trans_le (card_le_card inter_subset_right)⟩
  have hw (x : α) (hx : x ∈ Q) : ∃ B ∈ upper m F, x ∉ B ∧ Q.erase x ⊆ B := by
    obtain ⟨C,hc,B,hb,T,ht,hxt,he,hb'⟩ := h.witness hx
    have hxb : x ∉ B := fun hh => hxt (hb'.subset (mem_inter.mpr ⟨hx,hh⟩))
    have hxc : x ∈ C := (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2
    have htb := hb'.symm.subset.trans inter_subset_right
    have htc := ((subset_insert x T).trans he.symm.subset).trans inter_subset_right
    have hlt := card_lt_card (show T ⊂ B from ⟨htb,fun hbt =>
      hxb ((hac B hb C hc (hbt.trans htc)).symm ▸ hxc)⟩)
    have hte : T = Q.erase x := eq_of_subset_of_card_le
      (subset_erase.mpr ⟨hb'.symm.subset.trans inter_subset_left,hxt⟩)
      (by rw [card_erase_of_mem hx];omega)
    exact ⟨B,upper_iff.mpr ⟨hb,ht.trans_lt hlt⟩,hxb,hte ▸ htb⟩
  choose! f hf hnot hrest using hw
  have hi : Set.InjOn f Q := by
    intro x hx y hy he
    by_contra hn
    exact hnot x hx (he.symm ▸ hrest y hy (mem_erase.mpr ⟨hn,hx⟩))
  have hna : A ∉ Q.image f := by
    intro hh
    obtain ⟨x,hx,he⟩ := mem_image.mp hh
    exact hnot x hx (he.symm ▸ hqa hx)
  let H := insert A (Q.image f)
  have hsz : H.card = m+2 := by
    unfold H
    rw [card_insert_of_notMem hna,card_image_of_injOn hi,hq]
  refine ⟨H,insert_subset_iff.mpr ⟨hA,image_subset_iff.mpr hf⟩,hsz,?_⟩
  intro R hr hc
  have hs : insert A ((Q \ R).image f) ⊆ H.filter (fun U => R ⊆ U) := by
    intro U hu
    rcases mem_insert.mp hu with rfl | hh
    · exact mem_filter.mpr ⟨mem_insert_self _ _,hr.trans hqa⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    obtain ⟨hxq,hxr⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hxq),
      (subset_erase.mpr ⟨hr,hxr⟩).trans (hrest x hxq)⟩
  have hcnt := card_le_card hs
  have hn : A ∉ (Q \ R).image f := fun hh => hna (image_subset_image sdiff_subset hh)
  rw [card_insert_of_notMem hn,card_image_of_injOn (hi.mono (by
    intro x hx;exact (mem_sdiff.mp hx).1)),card_sdiff_of_subset hr,hq,hc] at hcnt
  omega

variable [Fintype α]

theorem Light.saturated (h : Light k m F) :
    ∃ Q H, TallCore m F Q ∧ Q.card = m+1 ∧ H ⊆ upper m F ∧ H.card = m+2 ∧
      (∀ R ⊆ Q, R.card = 2 → through m F R ⊆ H ∧ (through m F R).card = m) ∧
      ∀ A ∈ upper m F, 2 ≤ (Q ∩ A).card → A ∈ H := by
  obtain ⟨Q,hQ,hq,hdeg⟩ := h.smallest
  have := h.room
  obtain ⟨H,hH,hc,hh⟩ := hQ.center_rows h.ac hq (by omega)
  have hf (R : Finset α) (hr : R ⊆ Q) (hrc : R.card = 2) :
      through m F R ⊆ H ∧ (through m F R).card = m := by
    have hsub : H.filter (fun A => R ⊆ A) ⊆ through m F R := filter_subset_filter _ hH
    have hle := hh R hr hrc
    have hu := hdeg R hrc
    have he := eq_of_subset_of_card_le hsub (hu.trans hle)
    exact ⟨he.symm.subset.trans (filter_subset _ _),le_antisymm hu (hle.trans (card_le_card hsub))⟩
  refine ⟨Q,H,hQ,hq,hH,hc,hf,?_⟩
  intro A ha hca
  obtain ⟨R,hr,hrc⟩ := exists_subset_card_eq hca
  exact (hf R (hr.trans inter_subset_left) hrc).1
    (mem_filter.mpr ⟨ha,hr.trans inter_subset_right⟩)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Light.saturated
