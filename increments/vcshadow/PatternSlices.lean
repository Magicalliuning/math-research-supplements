import ModeCriteria

/-!
# A separate column bound on many slices of the upper family

At each earlier pattern J with fewer than r missing coordinates,
even the negative witnesses have size above the lower threshold.
Consequently the constant and all remaining coordinate columns are
independent on that single slice of the upper rows.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q I J X A B : Finset α} {d m r : ℕ} {x : α}

def upperSlice (m : ℕ) (F : Finset (Finset α)) (I J : Finset α) :=
  (upper m F).filter (fun A => I ∩ A = J)

theorem Jump.floor (h : Jump F Q I x) (hl : ∀ A ∈ F, m ≤ A.card)
    (hJ : J ⊆ I) :
    ∃ X, x ∉ X ∧ m ≤ X.card+I.card ∧
      (∃ A ∈ F, Q ∩ A = X ∧ I ∩ A = J ∧ X.card+I.card ≤ A.card) ∧
      (∃ B ∈ F, Q ∩ B = insert x X ∧ I ∩ B = J ∧ X.card+I.card < B.card) := by
  obtain ⟨U,hu,⟨C,hc,_,hsize⟩,h0,h1⟩ := h
  exact ⟨U,hu,(hl C hc).trans hsize.le,h0 J hJ,h1 J hJ⟩

theorem Pattern.min_size (h : Pattern d F Q I) (hl : ∀ A ∈ F, m ≤ A.card) :
    m+1 ≤ Q.card + I.card := by
  obtain ⟨i,hi⟩ := h.live
  obtain ⟨X,hx,hc,_,B,_,he,_⟩ := (h.jumps _ hi).floor hl (Subset.rfl : I ⊆ I)
  have hh := card_le_card (he.symm.subset.trans inter_subset_left)
  rw [card_insert_of_notMem hx] at hh
  omega

theorem Pattern.min_distance (h : Pattern d F Q I) (hr : CrossDistance r F) :
    r ≤ I.card := by
  obtain ⟨i,hi⟩ := h.live
  obtain ⟨A,ha,B,hb,he,_,hc,_⟩ := (h.jumps i hi).rise.close
  exact (hr A ha B hb he).trans hc

theorem Pattern.slice_nonempty (h : Pattern d F Q I) (hl : ∀ A ∈ F, m ≤ A.card)
    (hJ : J ⊆ I) : (upperSlice m F I J).Nonempty := by
  obtain ⟨i,hi⟩ := h.live
  obtain ⟨_,_,hc,_,B,hb,_,hi',hh⟩ := (h.jumps _ hi).floor hl hJ
  exact ⟨B,mem_filter.mpr ⟨upper_iff.mpr ⟨hb,hc.trans_lt hh⟩,hi'⟩⟩

theorem Pattern.dense_slice (h : Pattern d F Q I) (hl : ∀ A ∈ F, m ≤ A.card)
    (hr : CrossDistance r F) (hJ : J ⊆ I) (hmiss : (I \ J).card < r) :
    Q.card+1 ≤ (upperSlice m F I J).card := by
  let G := upperSlice m F I J
  have moves (i : α) (hi : i ∈ Q) : Changes 0 G Q i := by
    obtain ⟨Y,hn,hc,⟨U,hu,hU,huJ,huc⟩,V,hv,hV,hvJ,hvc⟩ := (h.jumps i hi).floor hl hJ
    have hvi : i ∈ V := (mem_inter.mp (hV.symm.subset (mem_insert_self _ _))).2
    have hui : i ∉ U := fun hiu => hn (hU.subset (mem_inter.mpr ⟨hi,hiu⟩))
    have hbig : m < U.card := by
      by_contra! hsmall
      have hd := hr U hu V hv (by omega)
      have hsub : Y ∪ J ⊆ U ∩ V := by
        refine union_subset (subset_inter (hU.symm.subset.trans inter_subset_right)
          (((subset_insert _ _).trans hV.symm.subset).trans inter_subset_right)) ?_
        exact subset_inter (huJ.symm.subset.trans inter_subset_right)
          (hvJ.symm.subset.trans inter_subset_right)
      have hd' := disjoint_of_subset_left (hU.symm.subset.trans inter_subset_left)
        (disjoint_of_subset_right hJ h.apart)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hd'] at hle
      have := card_sdiff_add_card_inter U V
      rw [card_sdiff_of_subset hJ] at hmiss
      omega
    have hvG : V ∈ G := mem_filter.mpr ⟨upper_iff.mpr ⟨hv,hc.trans_lt hvc⟩,hvJ⟩
    have huG : U ∈ G := mem_filter.mpr ⟨upper_iff.mpr ⟨hu,hbig⟩,huJ⟩
    refine ⟨V,hvG,U,huG,by omega,by omega,Nat.zero_le _,hvi,hui,?_⟩
    intro j hj hji
    have h0 := Finset.ext_iff.mp hU j
    have h1 := Finset.ext_iff.mp hV j
    simp only [mem_insert,mem_inter,hj,true_and,hji,false_or] at h0 h1
    exact h1.trans h0.symm
  have hlin := (independent_changes moves h.live).fintype_card_le_finrank
  have hc : Q.card+1 ≤ (upper 0 G).card := by
    simpa only [Fintype.card_option,Module.finrank_pi,Fintype.card_coe] using hlin
  exact hc.trans (card_filter_le _ _)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Pattern.dense_slice
