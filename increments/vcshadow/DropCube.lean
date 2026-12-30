import DropSupport

/-!
# An exact test for a rise in VC dimension under a shortening

A new shattered set of size d+1 must contain the shortened point.
The d remaining coordinates are shattered both by untouched positive
tails and by the union of old negative rows and the moved tails.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {x : α} {A B P T S : Finset α} {d : ℕ}

def positive (F : Finset (Finset α)) (x : α) (G : Finset (Finset α)) :=
  (F \ G).memberSubfamily x

def negative (F : Finset (Finset α)) (x : α) (G : Finset (Finset α)) :=
  F.nonMemberSubfamily x ∪ project x G

theorem lower_positive (F G : Finset (Finset α)) (x : α) :
    (lower F x G).memberSubfamily x = positive F x G := by
  ext A
  rw [positive,mem_memberSubfamily,mem_memberSubfamily]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨mem_sdiff.mpr (unaltered h (mem_insert_self _ _)),hx⟩
  rintro ⟨h,hx⟩
  obtain ⟨hf,hn⟩ := mem_sdiff.mp h
  exact ⟨mem_image.mpr ⟨_,hf,by rw [dropAt,if_neg hn]⟩,hx⟩

theorem Selection.lower_negative (h : Selection F x G) :
    (lower F x G).nonMemberSubfamily x = negative F x G := by
  ext A
  rw [negative,mem_nonMemberSubfamily,mem_union]
  constructor
  · rintro ⟨ha,hx⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    by_cases hh : B ∈ G
    · right
      rw [dropAt,if_pos hh]
      exact mem_image_of_mem _ hh
    rw [dropAt,if_neg hh] at hx ⊢
    exact Or.inl (mem_nonMemberSubfamily.mpr ⟨hb,hx⟩)
  rintro (hn | hp)
  · obtain ⟨ha,hx⟩ := mem_nonMemberSubfamily.mp hn
    have hh : A ∉ G := fun he => hx (h.free A he).1
    exact ⟨mem_image.mpr ⟨_,ha,by rw [dropAt,if_neg hh]⟩,hx⟩
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hp
  exact ⟨mem_image.mpr ⟨B,h.sub hb,by rw [dropAt,if_pos hb]⟩,notMem_erase _ _⟩

theorem trace_split (hn : x ∉ T) :
    F.Shatters (insert x T) ↔
      (F.memberSubfamily x).Shatters T ∧ (F.nonMemberSubfamily x).Shatters T := by
  constructor
  · intro h
    constructor
    · intro R hr
      obtain ⟨A,ha,he⟩ := h (insert_subset_insert x hr)
      have hxa := (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2
      refine ⟨A.erase x,mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxa],notMem_erase _ _⟩,?_⟩
      have hxr : x ∉ R := fun hh => hn (hr hh)
      ext i
      have hi := Finset.ext_iff.mp he i
      by_cases hi' : i = x
      · simp [hi',hxr]
      simpa only [mem_inter,mem_erase,mem_insert,hi',false_or,ne_eq,not_false_eq_true,true_and]
        using hi
    intro R hr
    obtain ⟨A,ha,he⟩ := h (hr.trans (subset_insert x T))
    have hxa : x ∉ A := fun hh => hn (hr (he.subset
      (mem_inter.mpr ⟨mem_insert_self _ _,hh⟩)))
    rw [insert_inter_of_notMem hxa] at he
    exact ⟨A,mem_nonMemberSubfamily.mpr ⟨ha,hxa⟩,he⟩
  rintro ⟨hp,hq⟩ R hr
  by_cases hx : x ∈ R
  · obtain ⟨A,ha,he⟩ := hp (subset_insert_iff.mp hr)
    exact ⟨_,(mem_memberSubfamily.mp ha).1,by rw [← insert_inter_distrib,he,insert_erase hx]⟩
  obtain ⟨A,ha,he⟩ := hq (subset_insert_iff.mp hr)
  obtain ⟨hh,hn'⟩ := mem_nonMemberSubfamily.mp ha
  exact ⟨A,hh,by rw [insert_inter_of_notMem hn',he,erase_eq_self.mpr hx]⟩

theorem drop_keeps (h : (lower F x G).Shatters S) (hx : x ∉ S) : F.Shatters S := by
  intro P hp
  obtain ⟨A,ha,he⟩ := h hp
  obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
  refine ⟨B,hb,?_⟩
  rw [← he]
  unfold dropAt
  split
  · ext i
    have hi : i ∈ S → i ≠ x := fun h' he' => hx (he' ▸ h')
    simp only [mem_inter,mem_erase]
    tauto
  rfl

theorem Selection.rise_iff (h : Selection F x G) (hv : F.vcDim ≤ d) :
    d < (lower F x G).vcDim ↔
      ∃ T : Finset α, x ∉ T ∧ T.card = d ∧
        (positive F x G).Shatters T ∧ (negative F x G).Shatters T := by
  constructor
  · intro hh
    have hno := not_le.mpr hh
    rw [vc_iff] at hno
    push Not at hno
    obtain ⟨R,hR,hc⟩ := hno
    obtain ⟨U,hu,huc⟩ := exists_subset_card_eq hc
    have hU := hR.mono_right hu
    have hxu : x ∈ U := by
      by_contra hn
      have := (drop_keeps hU hn).card_le_vcDim.trans hv
      omega
    have hn := notMem_erase x U
    refine ⟨U.erase x,hn,by rw [card_erase_of_mem hxu,huc];omega,?_⟩
    rw [← lower_positive,← h.lower_negative,← trace_split hn,insert_erase hxu]
    exact hU
  rintro ⟨U,hn,hc,hp,hq⟩
  have hh : (lower F x G).Shatters (insert x U) := (trace_split hn).mpr
    (by rw [lower_positive,h.lower_negative];exact ⟨hp,hq⟩)
  have := hh.card_le_vcDim
  rw [card_insert_of_notMem hn,hc] at this
  omega

end VCShadow.Descent
#print axioms VCShadow.Descent.Selection.rise_iff
