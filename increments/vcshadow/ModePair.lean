import PatternLow

/-!
# Adjacent intersections of two smaller witnesses at the last level

Compare the sets of traces missing each point of a minimum-size
negative trace. A maximal set of this form gives a second negative
trace containing all the other points of the first one.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q I X Y A : Finset α} {d m n : ℕ} {i j : α}

theorem Modes.square {a b c : ℕ} {Z : Finset α} (hv : F.vcDim ≤ d) (hd : I.card+1 = d)
    (hdis : Disjoint Q I) (hi : i ∈ X) (hj : j ∈ X) (hx : X ⊆ Q) (hne : i ≠ j)
    (hy : i ∉ Y) (hy' : j ∉ Y) (hfull : Modes F Q I X n)
    (h0 : Modes F Q I Y a) (h1 : Modes F Q I (insert i Y) b)
    (hiZ : i ∉ Z) (hjZ : j ∈ Z) (h2 : Modes F Q I Z c) : False := by
  let S : Finset α := {i,j}
  have hs : S ⊆ Q := insert_subset_iff.mpr ⟨hx hi,singleton_subset_iff.mpr (hx hj)⟩
  have hsx : S ⊆ X := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have sh : F.Shatters (I ∪ S) := by
    intro T ht
    by_cases hit : i ∈ T
    · by_cases hjt : j ∈ T
      · have hst : S ⊆ T := insert_subset_iff.mpr ⟨hit,singleton_subset_iff.mpr hjt⟩
        exact hfull.extend hs ((inter_eq_left.mpr hsx).trans (inter_eq_left.mpr hst).symm) ht
      refine h1.extend hs ?_ ht
      ext z
      by_cases hiz : z = i
      · simp [S,hiz,hit]
      by_cases hjz : z = j
      · simp [S,hjz,hjt,hy',hne.symm]
      simp [S,hiz,hjz]
    by_cases hjt : j ∈ T
    · refine h2.extend hs ?_ ht
      ext z
      by_cases hiz : z = i
      · simp [S,hiz,hit,hiZ]
      by_cases hjz : z = j
      · simp [S,hjz,hjt,hjZ]
      simp [S,hiz,hjz]
    refine h0.extend hs ?_ ht
    ext z
    by_cases hiz : z = i
    · simp [S,hiz,hit,hy]
    by_cases hjz : z = j
    · simp [S,hjz,hjt,hy']
    simp [S,hiz,hjz]
  have hle := sh.card_le_vcDim.trans hv
  rw [card_union_of_disjoint (disjoint_of_subset_left hs hdis).symm,
    show S.card = 2 from card_pair hne] at hle
  omega

theorem Pattern.nested_pair (h : Pattern d F Q I) (hv : F.vcDim ≤ d)
    (hd : I.card+1 = d) (hl : Large d F) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ i ∈ Q, i ∈ A ∧ i ∉ B ∧
      A.card = (Q ∩ A).card + I.card ∧ B.card = (Q ∩ B).card + I.card ∧
      A.card ≤ B.card ∧ Q ∩ A ⊆ insert i (Q ∩ B) ∧
      Modes F Q I (insert i (Q ∩ B)) (B.card+1) := by
  classical
  let L := F.filter fun A => ∃ z ∈ Q, z ∉ Q ∩ A ∧ A.card = (Q ∩ A).card + I.card ∧
    Modes F Q I (Q ∩ A) A.card ∧ Modes F Q I (insert z (Q ∩ A)) (A.card+1)
  have hw (z : α) (hz : z ∈ Q) :
      ∃ A ∈ L, z ∉ Q ∩ A ∧ A.card = (Q ∩ A).card+I.card ∧
        Modes F Q I (Q ∩ A) A.card ∧ Modes F Q I (insert z (Q ∩ A)) (A.card+1) := by
    obtain ⟨A,ha,he,hh⟩ := h.pick hz
    exact ⟨A,mem_filter.mpr ⟨(mem_filter.mp ha).1,z,hz,he,hh⟩,he,hh⟩
  obtain ⟨a,ha⟩ := h.live
  obtain ⟨A0,h0,_⟩ := hw a ha
  obtain ⟨A,hA,hmin⟩ := L.exists_min_image card ⟨A0,h0⟩
  obtain ⟨ha',_,_,_,hc,hx,_⟩ := mem_filter.mp hA
  let X := Q ∩ A
  have hn : X.Nonempty := card_pos.mp (by
    have := hl A ha'
    change A.card = X.card + I.card at hc
    omega)
  let M := (traces Q F).filter fun U => Modes F Q I U 0
  let misses := fun z : α => M.filter (fun U => z ∉ U)
  obtain ⟨i,hi,hmax⟩ := X.exists_max_image (fun z => (misses z).card) hn
  obtain ⟨hiq,hia⟩ := mem_inter.mp hi
  obtain ⟨B,hB,hib,hcb,hb0,hb1⟩ := hw i hiq
  have hbi : i ∉ B := fun hh => hib (mem_inter.mpr ⟨hiq,hh⟩)
  refine ⟨A,ha',B,(mem_filter.mp hB).1,i,hiq,hia,hbi,hc,hcb,hmin _ hB,?_,hb1⟩
  intro j hj
  apply mem_insert.mpr
  apply or_iff_not_imp_left.mpr
  intro hji
  by_contra hjb
  have hs : misses i ⊂ misses j := by
    constructor
    · intro U hu
      obtain ⟨hm,hni⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨hm,?_⟩
      intro hju
      exact Modes.square hv hd h.apart hi hj inter_subset_left (Ne.symm hji) hib hjb
        hx hb0 hb1 hni hju (mem_filter.mp hm).2
    intro hsub
    have hmem : insert i (Q ∩ B) ∈ M := by
      obtain ⟨C,hC,he,_,_⟩ := hb1 I Subset.rfl
      exact mem_filter.mpr ⟨mem_image.mpr ⟨C,hC,he⟩,hb1.weaken (Nat.zero_le _)⟩
    have hh : insert i (Q ∩ B) ∈ misses j := mem_filter.mpr ⟨hmem,by simp [hji,hjb]⟩
    exact (mem_filter.mp (hsub hh)).2 (mem_insert_self _ _)
  exact (card_lt_card hs).not_ge (hmax _ hj)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Pattern.nested_pair
