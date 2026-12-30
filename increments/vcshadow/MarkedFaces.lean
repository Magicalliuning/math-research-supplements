import HubClassification

/-!
# Simultaneous marks in the Sauer bound
Formalization of the earlier note in partial-results-20261228/shadows
on projection and cross-layer checks. Generalizes Zhao–Ge, Lemma A.2.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G M : Finset (Finset α)}
  {S A : Finset α} {d : ℕ} {x : α}

def lowFaces (d : ℕ) (F : Finset (Finset α)) :=
  F.biUnion fun A => A.powerset.filter fun T => T.card ≤ d

theorem low_iff : S ∈ lowFaces d F ↔ S.card ≤ d ∧ ∃ A ∈ F, S ⊆ A := by
  simp only [lowFaces,mem_biUnion,mem_filter,mem_powerset]
  constructor
  · rintro ⟨A,ha,hs,hc⟩;exact ⟨hc,A,ha,hs⟩
  · rintro ⟨hc,A,ha,hs⟩;exact ⟨A,ha,hs,hc⟩

theorem low_pajor (hv : F.vcDim ≤ d) : F.card ≤ (lowFaces d F).card := by
  refine (card_le_card_shatterer F).trans (card_le_card ?_)
  intro T ht
  have hs := mem_shatterer.mp ht
  exact low_iff.mpr ⟨hs.card_le_vcDim.trans hv,hs.exists_superset⟩

theorem low_project (x : α) (d : ℕ) (F : Finset (Finset α)) :
    lowFaces d (project x F) = (lowFaces d F).nonMemberSubfamily x := by
  ext S
  rw [low_iff,mem_nonMemberSubfamily,low_iff]
  simp only [project,exists_mem_image,subset_erase]
  grind

theorem low_link (x : α) (d : ℕ) (F : Finset (Finset α)) :
    lowFaces d (F.memberSubfamily x) = (lowFaces (d+1) F).memberSubfamily x := by
  ext S
  rw [low_iff,mem_memberSubfamily,low_iff]
  constructor
  · rintro ⟨hc,A,ha,hs⟩
    obtain ⟨hi,hx⟩ := mem_memberSubfamily.mp ha
    have hn : x ∉ S := fun hh => hx (hs hh)
    exact ⟨⟨by rw [card_insert_of_notMem hn];omega,_,hi,insert_subset_insert _ hs⟩,hn⟩
  · rintro ⟨⟨hc,A,ha,hs⟩,hn⟩
    rw [card_insert_of_notMem hn] at hc
    obtain ⟨hx,hsa⟩ := insert_subset_iff.mp hs
    exact ⟨by omega,A.erase x,mem_memberSubfamily.mpr
      ⟨by rwa [insert_erase hx],notMem_erase _ _⟩,subset_erase.mpr ⟨hsa,hn⟩⟩

theorem low_count (x : α) (d : ℕ) (F : Finset (Finset α)) :
    (lowFaces d (F.memberSubfamily x)).card +
    (lowFaces (d+1) (project x F)).card = (lowFaces (d+1) F).card := by
  rw [low_link,low_project,card_memberSubfamily_add_card_nonMemberSubfamily]

structure FaceMarks (d : ℕ) (F M : Finset (Finset α)) : Prop where
  antichain : IsAC M
  small : ∀ S ∈ M, S.card < d
  present : ∀ S ∈ M, ∃ A ∈ F, S ⊆ A
  strict : ∀ S ∈ M, ∀ A ∈ F, S ⊆ A → S ≠ A
  above : ∀ S ∈ M, ∀ A ∈ F, ∀ B ∈ F, S ⊆ A → A ⊆ B → A = B

theorem FaceMarks.empty_mark (h : FaceMarks d F M) (hv : F.vcDim ≤ d) (he : ∅ ∈ M) :
    F.card + M.card ≤ (lowFaces d F).card := by
  have hac : IsAC F := fun _ ha _ hb hs => h.above ∅ he _ ha _ hb (empty_subset _) hs
  have hm : M = {∅} := by
    ext S
    exact ⟨fun hs => mem_singleton.mpr (h.antichain ∅ he S hs (empty_subset _)).symm,
      fun hs => (mem_singleton.mp hs).symm ▸ he⟩
  obtain ⟨A,ha,_⟩ := h.present ∅ he
  have hn := h.strict ∅ he A ha (empty_subset _)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (Ne.symm hn)
  have hs : lowFaces d (project x F) ⊂ lowFaces d F := by
    rw [low_project]
    refine ⟨fun _ ht => (mem_nonMemberSubfamily.mp ht).1,?_⟩
    intro hsub
    have hd := h.small ∅ he
    rw [card_empty] at hd
    have hh : ({x} : Finset α) ∈ lowFaces d F :=
      low_iff.mpr ⟨by rw [card_singleton];omega,A,ha,singleton_subset_iff.mpr hx⟩
    exact (mem_nonMemberSubfamily.mp (hsub hh)).2 (mem_singleton_self _)
  have hle := low_pajor (project_vc hv x)
  rw [ac_project hac] at hle
  rw [hm,card_singleton]
  exact hle.trans_lt (card_lt_card hs)

def stay (d : ℕ) (x : α) (F M : Finset (Finset α)) :=
  M.nonMemberSubfamily x \ lowFaces d (F.memberSubfamily x)

def descend (d : ℕ) (x : α) (F M : Finset (Finset α)) :=
  M.memberSubfamily x ∩ lowFaces d (double x F)

theorem FaceMarks.stay (h : FaceMarks (d+1) F M) (x : α) :
    FaceMarks (d+1) (project x F) (Sections.stay d x F M) := by
  have hs : Sections.stay d x F M ⊆ M := fun _ ht =>
    (mem_nonMemberSubfamily.mp (mem_sdiff.mp ht).1).1
  have lift (S : Finset α) (ht : S ∈ Sections.stay d x F M)
      (A : Finset α) (ha : A ∈ project x F) (hsa : S ⊆ A) : A ∈ F := by
    obtain ⟨hn,hA⟩ := mem_project.mp ha
    exact hA.resolve_right fun hi => (mem_sdiff.mp ht).2 (low_iff.mpr
      ⟨Nat.le_of_lt_succ (h.small S (hs ht)),A,mem_memberSubfamily.mpr ⟨hi,hn⟩,hsa⟩)
  refine ⟨h.antichain.subfamily hs,fun S ht => h.small S (hs ht),?_,?_,?_⟩
  · intro S ht
    obtain ⟨A,ha,hsa⟩ := h.present S (hs ht)
    exact ⟨A.erase x,mem_image_of_mem _ ha,subset_erase.mpr
      ⟨hsa,(mem_nonMemberSubfamily.mp (mem_sdiff.mp ht).1).2⟩⟩
  · intro S ht A ha hsa
    exact h.strict _ (hs ht) A (lift S ht A ha hsa) hsa
  · intro S ht A ha B hb hsa hab
    exact h.above _ (hs ht) A (lift S ht A ha hsa) B (lift S ht B hb (hsa.trans hab)) hsa hab

theorem FaceMarks.descend (h : FaceMarks (d+1) F M) (x : α) :
    FaceMarks d (double x F) (Sections.descend d x F M) := by
  have hs (T : Finset α) (ht : T ∈ Sections.descend d x F M) : insert x T ∈ M ∧ x ∉ T :=
    mem_memberSubfamily.mp (mem_inter.mp ht).1
  constructor
  · intro U hu V hv huv
    have he := h.antichain _ (hs U hu).1 _ (hs V hv).1 (insert_subset_insert x huv)
    simpa [erase_insert (hs U hu).2,erase_insert (hs V hv).2] using
      congrArg (fun A => A.erase x) he
  · intro T ht
    have hh := h.small _ (hs T ht).1
    rw [card_insert_of_notMem (hs T ht).2] at hh
    omega
  · exact fun _ ht => (low_iff.mp (mem_inter.mp ht).2).2
  · intro T ht A ha hta he
    exact h.strict _ (hs T ht).1 _ (mem_double.mp ha).2.2
      (insert_subset_insert _ hta) (congrArg (insert x) he)
  · intro T ht A ha B hb hta hab
    have he := h.above _ (hs T ht).1 _ (mem_double.mp ha).2.2 _
      (mem_double.mp hb).2.2 (insert_subset_insert _ hta) (insert_subset_insert _ hab)
    simpa [erase_insert (mem_double.mp ha).1,erase_insert (mem_double.mp hb).1] using
      congrArg (fun C => C.erase x) he

end VCShadow.Sections
