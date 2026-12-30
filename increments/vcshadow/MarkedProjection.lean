import MarkedFaces

/-! A simultaneous subtraction from Sauer's bound, with mixed-size marks. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F M : Finset (Finset α)}
    {x : α} {d : ℕ}

theorem FaceMarks.payment (h : FaceMarks (d+1) F M) (x : α) :
    M.card + (lowFaces d (double x F)).card ≤
    (Sections.stay d x F M).card + (Sections.descend d x F M).card +
      (lowFaces d (F.memberSubfamily x)).card := by
  let Z := M.nonMemberSubfamily x
  let O := M.memberSubfamily x
  let L := lowFaces d (F.memberSubfamily x)
  let E := lowFaces d (double x F)
  have h0 (T : Finset α) (ht : T ∈ Z) : T ∈ M ∧ x ∉ T := mem_nonMemberSubfamily.mp ht
  have h1 (T : Finset α) (ht : T ∈ O) : insert x T ∈ M ∧ x ∉ T := mem_memberSubfamily.mp ht
  have hOE : O ⊆ L := by
    intro T ht
    obtain ⟨hT,hx⟩ := h1 T ht
    have hc := h.small _ hT
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨A,ha,hs⟩ := h.present _ hT
    obtain ⟨hxa,hta⟩ := insert_subset_iff.mp hs
    exact low_iff.mpr ⟨by omega,A.erase x,mem_memberSubfamily.mpr
      ⟨by rwa [insert_erase hxa],notMem_erase _ _⟩,subset_erase.mpr ⟨hta,hx⟩⟩
  have hEL : E ⊆ L := by
    intro T ht
    obtain ⟨hc,A,ha,hs⟩ := low_iff.mp ht
    exact low_iff.mpr ⟨hc,A,(mem_inter.mp ha).1,hs⟩
  have hze : Disjoint Z E := by
    refine disjoint_left.mpr ?_
    intro T ht he
    obtain ⟨_,A,ha,hs⟩ := low_iff.mp he
    obtain ⟨hna,ha',hi⟩ := mem_double.mp ha
    have heq := h.above T (h0 T ht).1 _ ha' _ hi hs (subset_insert _ _)
    exact hna (heq.symm ▸ mem_insert_self _ _)
  have hzo : Disjoint Z O := by
    refine disjoint_left.mpr ?_
    intro T ht hu
    have he := h.antichain _ (h0 T ht).1 _ (h1 T hu).1 (subset_insert _ _)
    exact (h0 T ht).2 (he.symm ▸ mem_insert_self _ _)
  have hs : Disjoint (Z ∩ L) (O ∪ E) := disjoint_of_subset_left inter_subset_left
    (disjoint_union_right.mpr ⟨hzo,hze⟩)
  have hle := card_le_card (union_subset (show Z ∩ L ⊆ L from inter_subset_right)
    (union_subset hOE hEL))
  rw [card_union_of_disjoint hs] at hle
  have hcount : O.card + Z.card = M.card := card_memberSubfamily_add_card_nonMemberSubfamily _ _
  have hstay : (Sections.stay d x F M).card + (Z ∩ L).card = Z.card :=
    card_sdiff_add_card_inter Z L
  have hdesc : (O ∪ E).card + (Sections.descend d x F M).card = O.card + E.card :=
    card_union_add_card_inter O E
  change M.card + E.card ≤ _ + L.card
  omega

theorem face_marks_bound (hv : F.vcDim ≤ d) (h : FaceMarks d F M) :
    F.card + M.card ≤ (lowFaces d F).card := by
  classical
  generalize hn : (usedPoints F).card = n
  induction n using Nat.strong_induction_on generalizing F M d with
  | h n ih =>
    rcases M.eq_empty_or_nonempty with rfl | ⟨T,ht⟩
    · simpa using low_pajor hv
    rcases T.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact h.empty_mark hv ht
    cases d with
    | zero => exact (Nat.not_lt_zero _ (h.small _ ht)).elim
    | succ d =>
      obtain ⟨A,ha,hta⟩ := h.present T ht
      have hxf := mem_used.mpr ⟨A,ha,hta hx⟩
      have hp : (usedPoints (project x F)).card < n := by
        rw [project_support]
        have := card_erase_add_one hxf
        omega
      have hs : usedPoints (double x F) ⊆ usedPoints (project x F) := by
        intro i hi
        obtain ⟨B,hb,hib⟩ := mem_used.mp hi
        obtain ⟨hn',hb',_⟩ := mem_double.mp hb
        exact mem_used.mpr ⟨B,mem_project.mpr ⟨hn',Or.inl hb'⟩,hib⟩
      have hQ := ih _ hp (project_vc hv x) (h.stay x) rfl
      have hD := ih _ ((card_le_card hs).trans_lt hp) (double_vc hv x) (h.descend x) rfl
      have hpay := h.payment x
      have hcount := low_count x d F
      have hsec := section_count x F
      omega

end VCShadow.Sections
#print axioms VCShadow.Sections.face_marks_bound
