import SmallUpperCuts

/-!
# The extremal configuration when only m+2 larger rows are present

All coordinates in a double-trace obstruction then have different
unique omissions on the larger rows. One row contains the entire
coordinate set and each other row misses precisely one point of it.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {m : ℕ} {Q A B : Finset α} {x y : α}

structure Labels (U : Finset (Finset α)) (Q A : Finset α) : Prop where
  center : A ∈ U
  inside : Q ⊆ A
  own : ∀ x ∈ Q, ∃ B ∈ U, CoPoint U B x
  others : ∀ B ∈ U, B ≠ A → ∃ x ∈ Q, CoPoint U B x
  apart : ∀ B ∈ U, ∀ x ∈ Q, ∀ y ∈ Q, x ∉ B → y ∉ B → x = y

theorem TallCore.labels (h : TallCore m F Q) (hac : IsAC F)
    (hs : (upper m F).card ≤ m+2) :
    Q.card = m+1 ∧ ∃ A, Labels (upper m F) Q A := by
  classical
  have hp := h.large
  have hc := h.count hac
  have hq : Q.card = m+1 := by omega
  obtain ⟨A,ha,hlarge⟩ := h.high
  have hqa : Q ⊆ A := inter_eq_left.mp
    (eq_of_subset_of_card_le inter_subset_left (by omega : Q.card ≤ (Q ∩ A).card))
  have hA : A ∈ upper m F := upper_iff.mpr ⟨ha,hlarge.trans_le (card_le_card inter_subset_right)⟩
  have hw (x : α) (hx : x ∈ Q) : ∃ B ∈ (upper m F).erase A, x ∉ B ∧ Q.erase x ⊆ B := by
    obtain ⟨C,hc',B,hb,T,ht,hxt,he,hb'⟩ := h.witness hx
    have hxb : x ∉ B := fun hh => hxt (hb'.subset (mem_inter.mpr ⟨hx,hh⟩))
    have hxc : x ∈ C := (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2
    have htb := hb'.symm.subset.trans inter_subset_right
    have htc := ((subset_insert x T).trans he.symm.subset).trans inter_subset_right
    have hlt := card_lt_card (show T ⊂ B from ⟨htb,fun hbt =>
      hxb ((hac B hb C hc' (hbt.trans htc)).symm ▸ hxc)⟩)
    have hte : T = Q.erase x := eq_of_subset_of_card_le
      (subset_erase.mpr ⟨hb'.symm.subset.trans inter_subset_left,hxt⟩)
      (by rw [card_erase_of_mem hx];omega)
    exact ⟨B,mem_erase.mpr ⟨fun hh => hxb (hh.symm ▸ hqa hx),
      upper_iff.mpr ⟨hb,ht.trans_lt hlt⟩⟩,hxb,hte ▸ htb⟩
  choose! f hf hnot hrest using hw
  have hi : Set.InjOn f Q := by
    intro x hx y hy he
    by_contra hn
    exact hnot x hx (he.symm ▸ hrest y hy (mem_erase.mpr ⟨hn,hx⟩))
  have him : Q.image f = (upper m F).erase A := eq_of_subset_of_card_le
    (image_subset_iff.mpr hf) (by
      rw [card_image_of_injOn hi]
      have := card_erase_add_one hA
      omega)
  have hcont (x : α) (hx : x ∈ Q) : CoPoint (upper m F) (f x) x := by
    refine ⟨hnot x hx,?_⟩
    intro B hb hn
    by_cases hba : B = A
    · exact hba.symm ▸ hqa hx
    obtain ⟨y,hy,he⟩ := mem_image.mp (him.symm.subset (mem_erase.mpr ⟨hba,hb⟩))
    have hxy : x ≠ y := fun hh => hn (he.symm.trans (congrArg f hh.symm))
    exact he ▸ hrest y hy (mem_erase.mpr ⟨hxy,hx⟩)
  refine ⟨hq,A,hA,hqa,fun x hx => ⟨_,(mem_erase.mp (hf _ hx)).2,hcont x hx⟩,?_,?_⟩
  · intro B hb hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (him.symm.subset (mem_erase.mpr ⟨hn,hb⟩))
    exact ⟨x,hx,hcont x hx⟩
  intro B hb x hx y hy hn hn'
  have hxb : B = f x := by_contra fun hh => hn ((hcont x hx).2 B hb hh)
  have hyb : B = f y := by_contra fun hh => hn' ((hcont y hy).2 B hb hh)
  exact hi hx hy (hxb.symm.trans hyb)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TallCore.labels
