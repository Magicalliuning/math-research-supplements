import OneDefect

/-!
# Equality in the marked Sauer bound

When equality holds, every low face containing no mark is strongly
shattered. The argument tracks the slack at each individual coordinate.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F M : Finset (Finset α)}
  {d : ℕ} {T A : Finset α} {x : α}

def ClearOf (M : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ S ∈ M, ¬ S ⊆ T

omit [DecidableEq α] in
theorem ClearOf.sub (h : ClearOf M T) (ha : A ⊆ T) : ClearOf M A :=
  fun S hs hS => h S hs (hS.trans ha)

structure Paid (d : ℕ) (F M : Finset (Finset α)) : Prop where
  marks : FaceMarks d F M
  vc : F.vcDim ≤ d
  eq : F.card + M.card = (lowFaces d F).card

theorem Paid.split (h : Paid (d+1) F M) (x : α) :
    Paid d (double x F) (descend d x F M) ∧
    M.card + (lowFaces d (double x F)).card =
      (stay d x F M).card + (descend d x F M).card + (lowFaces d (F.memberSubfamily x)).card := by
  have h1 := face_marks_bound (project_vc h.vc x) (h.marks.stay x)
  have h2 := face_marks_bound (double_vc h.vc x) (h.marks.descend x)
  have h3 := h.marks.payment x
  have h4 := low_count x d F
  have h5 := section_count x F
  have h6 := h.eq
  exact ⟨⟨h.marks.descend x,double_vc h.vc x,by omega⟩,by omega⟩

theorem Paid.down (h : Paid (d+1) F M) (x : α) (hn : x ∉ T)
    (hc : ClearOf M (insert x T)) (ht : insert x T ∈ lowFaces (d+1) F) :
    T ∈ lowFaces d (double x F) := by
  let Z := M.nonMemberSubfamily x
  let O := M.memberSubfamily x
  let L := lowFaces d (F.memberSubfamily x)
  let E := lowFaces d (double x F)
  have h0 (T : Finset α) (ht : T ∈ Z) : T ∈ M ∧ x ∉ T := mem_nonMemberSubfamily.mp ht
  have h1 (T : Finset α) (ht : T ∈ O) : insert x T ∈ M ∧ x ∉ T := mem_memberSubfamily.mp ht
  have hOE : O ⊆ L := by
    intro T ht
    obtain ⟨hT,hx⟩ := h1 T ht
    have hc := h.marks.small _ hT
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨A,ha,hs⟩ := h.marks.present _ hT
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
    have heq := h.marks.above T (h0 T ht).1 _ ha' _ hi hs (subset_insert _ _)
    exact hna (heq.symm ▸ mem_insert_self _ _)
  have hzo : Disjoint Z O := by
    refine disjoint_left.mpr ?_
    intro T ht hu
    have he := h.marks.antichain _ (h0 T ht).1 _ (h1 T hu).1 (subset_insert _ _)
    exact (h0 T ht).2 (he.symm ▸ mem_insert_self _ _)
  have hs : Disjoint (Z ∩ L) (O ∪ E) := disjoint_of_subset_left inter_subset_left
    (disjoint_union_right.mpr ⟨hzo,hze⟩)
  have hsub := union_subset (show Z ∩ L ⊆ L from inter_subset_right) (union_subset hOE hEL)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hs] at hle
  have hcount : O.card + Z.card = M.card := card_memberSubfamily_add_card_nonMemberSubfamily _ _
  have hstay : (Sections.stay d x F M).card + (Z ∩ L).card = Z.card :=
    card_sdiff_add_card_inter Z L
  have hdesc : (O ∪ E).card + (Sections.descend d x F M).card = O.card + E.card :=
    card_union_add_card_inter O E
  have he : M.card + E.card = (stay d x F M).card + (descend d x F M).card + L.card :=
    (h.split x).2
  have hu : (Z ∩ L) ∪ (O ∪ E) = L := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_union_of_disjoint hs]
    omega
  have hT : T ∈ L := by
    unfold L
    rw [low_link]
    exact mem_memberSubfamily.mpr ⟨ht,hn⟩
  rw [← hu] at hT
  rcases mem_union.mp hT with hz | hm
  · exact (hc T (h0 T (mem_inter.mp hz).1).1 (subset_insert _ _)).elim
  · exact (mem_union.mp hm).resolve_left (fun ho => hc _ (h1 T ho).1 Subset.rfl)

theorem Paid.strong (h : Paid d F M) (hc : ClearOf M T) (ht : T ∈ lowFaces d F) :
    Strong F T := by
  induction T using Finset.induction_on generalizing F M d with
  | empty =>
    obtain ⟨A,ha,_⟩ := (low_iff.mp ht).2
    refine ⟨A,by simp,?_⟩
    intro P hp
    have he : P = ∅ := Subset.antisymm hp (empty_subset _)
    simpa [he] using ha
  | @insert x T hx ih =>
    cases d with
    | zero =>
      have hle := (low_iff.mp ht).1
      rw [card_insert_of_notMem hx] at hle
      omega
    | succ d =>
      have hcl : ClearOf (descend d x F M) T := by
        intro S hs hst
        exact hc _ (mem_memberSubfamily.mp (mem_inter.mp hs).1).1 (insert_subset_insert _ hst)
      obtain ⟨B,hb,hc'⟩ := ih (h.split x).1 hcl (h.down x hx hc ht)
      have hn : x ∉ B := by
        have hh := hc' ∅ (empty_subset _)
        rw [union_empty] at hh
        exact (mem_double.mp hh).1
      refine ⟨B,disjoint_insert_right.mpr ⟨hn,hb⟩,?_⟩
      intro P hp
      obtain ⟨_,h1,h2⟩ := mem_double.mp (hc' _ (subset_insert_iff.mp hp))
      by_cases hi : x ∈ P
      · rw [← union_insert,insert_erase hi] at h2
        exact h2
      · rwa [erase_eq_self.mpr hi] at h1

end VCShadow.Sections
#print axioms VCShadow.Sections.Paid.strong
