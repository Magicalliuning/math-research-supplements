import CorePoint

/-!
# A local test involving only rows above the minimum

A nonlayer failure forces many (m+1)-faces on which every point
can be changed individually by a pair of larger members sharing
at least m points. These two members may vary with the coordinate.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d m : ℕ} {Q R : Finset α} {x : α}

def Changes (m : ℕ) (F : Finset (Finset α)) (R : Finset α) (x : α) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, m < A.card ∧ m < B.card ∧ m ≤ (A ∩ B).card ∧
    x ∈ A ∧ x ∉ B ∧ ∀ i ∈ R, i ≠ x → (i ∈ A ↔ i ∈ B)

def MobileFace (m : ℕ) (F : Finset (Finset α)) (R : Finset α) : Prop :=
  R ∈ shadow (m+1) F ∧ ∀ x ∈ R, Changes m F R x

theorem TallCore.changes (h : TallCore m F Q) (hac : IsAC F)
    (hr : R ⊆ Q) (hx : x ∈ R) : Changes m F R x := by
  obtain ⟨A,ha,B,hb,T,ht,hn,h1,h2⟩ := h.witness (hr hx)
  have hxa := (mem_inter.mp (h1.symm.subset (mem_insert_self _ _))).2
  have hxb : x ∉ B := fun hi => hn (h2.subset (mem_inter.mpr ⟨hr hx,hi⟩))
  have hta := ((subset_insert x T).trans h1.symm.subset).trans inter_subset_right
  have htb := h2.symm.subset.trans inter_subset_right
  have hsub := subset_inter hta htb
  have hl := ht.trans (card_le_card hsub)
  have hne : A ≠ B := fun he => hxb (he ▸ hxa)
  have hlt1 := card_lt_card (show A ∩ B ⊂ A from ⟨inter_subset_left,fun hs =>
    hne (hac A ha B hb (hs.trans inter_subset_right))⟩)
  have hlt2 := card_lt_card (show A ∩ B ⊂ B from ⟨inter_subset_right,fun hs =>
    hne (hac B hb A ha (hs.trans inter_subset_left)).symm⟩)
  refine ⟨A,ha,B,hb,hl.trans_lt hlt1,hl.trans_lt hlt2,hl,hxa,hxb,?_⟩
  intro i hi hix
  exact ⟨fun hh => htb ((mem_insert.mp (h1.subset (mem_inter.mpr ⟨hr hi,hh⟩))).resolve_left hix),
    fun hh => hta (h2.subset (mem_inter.mpr ⟨hr hi,hh⟩))⟩

theorem TallCore.mobile (h : TallCore m F Q) (hac : IsAC F) :
    ∃ R ⊆ Q, MobileFace m F R := by
  obtain ⟨A,ha,hc⟩ := h.high
  obtain ⟨R,hr,he⟩ := exists_subset_card_eq (show m+1 ≤ (Q ∩ A).card from hc)
  have hs := hr.trans inter_subset_left
  exact ⟨R,hs,mem_shadow.mpr ⟨he,A,ha,hr.trans inter_subset_right⟩,
    fun _ hx => h.changes hac hs hx⟩

variable [Fintype α]

theorem mobile_face_shadow (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hx : ∀ R, MobileFace m F R → x ∈ R) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine shared_core_shadow hd hdm hne hac hv hm (x := x) ?_
  intro Q hQ
  obtain ⟨R,hr,hR⟩ := hQ.mobile hac
  exact hr (hx R hR)

theorem fixed_size_obstruction (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) (x : α) :
    ∃ R, x ∉ R ∧ MobileFace m F R := by
  obtain ⟨Q,hx,_,_,hQ⟩ := failure_cores hd hdm hne hac hv hm hbad hn x
  obtain ⟨R,hr,hR⟩ := hQ.mobile hac
  exact ⟨R,fun hh => hx (hr hh),hR⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.mobile_face_shadow
#print axioms VCShadow.FieldProof.fixed_size_obstruction
