import FittedTrace

/-!
# The trace deficit decreases on every further projection

Once the largest retained trace is no larger than the smallest
original member, the same counting argument works simultaneously
on all double sections. No antichain hypothesis is used.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {m d : ℕ} {Q R : Finset α} {x : α}

theorem fitted_double (hdm : d+1 ≤ m) (hv : F.vcDim ≤ d+1)
    (hi : ∀ A ∈ F, (Q ∩ A).card ≤ m) (hl : ∀ A ∈ F, m ≤ A.card) (hx : x ∈ Q) :
    (double x (traces Q F)).card ≤ (double x (traces Q (shadow (d+1) F))).card := by
  apply fitted_bound (Q := Q) (show d ≤ m-1 by omega) (double_vc (traces_vc hv Q) x)
  intro X hX
  obtain ⟨hxn,hlo,hup⟩ := mem_double.mp hX
  obtain ⟨A,ha,hA⟩ := mem_image.mp hup
  obtain ⟨B,hb,hB⟩ := mem_image.mp hlo
  have hxa : x ∈ A := (mem_inter.mp (show x ∈ Q ∩ A by rw [hA];simp)).2
  have hlx : Q ∩ A.erase x = X := by
    have he : Q ∩ A.erase x = (Q ∩ A).erase x := by
      ext i
      simp only [mem_erase,mem_inter]
      tauto
    rw [he,hA,erase_insert hxn]
  have hxsize := hi A ha
  rw [hA,card_insert_of_notMem hxn] at hxsize
  obtain ⟨L,hla,hc,he⟩ := fit_inside (Q := Q) (A := A.erase x)
    (show (Q ∩ A.erase x).card ≤ m-1 by rw [hlx];omega)
    (by rw [card_erase_of_mem hxa];have := hl A ha;omega)
  rw [hlx] at he
  refine ⟨L,hc,he,?_⟩
  intro T ht htc
  have hxt : x ∉ T := fun hh => notMem_erase _ _ (hla (ht hh))
  refine mem_double.mpr ⟨fun hh => hxt (mem_inter.mp hh).2,?_,?_⟩
  · have hsub : Q ∩ T ⊆ Q ∩ B := by
      rw [hB,← he]
      exact inter_subset_inter Subset.rfl ht
    apply complete_trace hsub ((card_le_card inter_subset_right).trans (by omega)) _ hb
    have hsplit (S : Finset α) : (S \ Q).card + (Q ∩ S).card = S.card := by
      rw [inter_comm]
      exact card_sdiff_add_card_inter S Q
    have hlq := hsplit L
    have hbq := hsplit B
    have htq := hsplit T
    rw [he] at hlq
    rw [hB] at hbq
    have := hl B hb
    have := card_le_card (sdiff_subset_sdiff_left Q ht)
    omega
  have hf : insert x T ∈ shadow (d+1) F :=
    mem_shadow.mpr ⟨by rw [card_insert_of_notMem hxt,htc],A,ha,
      insert_subset_iff.mpr ⟨hxa,ht.trans (hla.trans (erase_subset _ _))⟩⟩
  exact mem_image.mpr ⟨_,hf,inter_insert_of_mem hx⟩

omit [Fintype α] in
theorem project_traces (Q : Finset α) (F : Finset (Finset α)) (x : α) :
    project x (traces Q F) = traces (Q.erase x) F := by
  unfold project traces
  rw [image_image]
  refine image_congr ?_
  intro A _
  ext i
  simp only [Function.comp_apply,mem_erase,mem_inter]
  tauto

theorem fitted_deficit_step (hdm : d+1 ≤ m) (hv : F.vcDim ≤ d+1)
    (hi : ∀ A ∈ F, (Q ∩ A).card ≤ m) (hl : ∀ A ∈ F, m ≤ A.card) (hx : x ∈ Q) :
    (traces (Q.erase x) (shadow (d+1) F)).card + (traces Q F).card ≤
      (traces (Q.erase x) F).card + (traces Q (shadow (d+1) F)).card := by
  have h1 := section_count x (traces Q F)
  have h2 := section_count x (traces Q (shadow (d+1) F))
  rw [project_traces] at h1 h2
  have h3 := fitted_double hdm hv hi hl hx
  omega

theorem fitted_deficit (hdm : d+1 ≤ m) (hv : F.vcDim ≤ d+1)
    (hi : ∀ A ∈ F, (Q ∩ A).card ≤ m) (hl : ∀ A ∈ F, m ≤ A.card) (hr : R ⊆ Q) :
    (traces R (shadow (d+1) F)).card + (traces Q F).card ≤
      (traces R F).card + (traces Q (shadow (d+1) F)).card := by
  generalize hn : Q.card - R.card = n
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hq : Q ⊆ R
    · rw [Subset.antisymm hq hr,add_comm]
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr hq
    obtain ⟨hxq,hxr⟩ := mem_sdiff.mp hx
    have hlt := card_lt_card (show R ⊂ Q from ⟨hr,hq⟩)
    have he := card_erase_of_mem hxq
    have hi' (A : Finset α) (ha : A ∈ F) : (Q.erase x ∩ A).card ≤ m :=
      (card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl)).trans (hi A ha)
    have h1 := ih ((Q.erase x).card - R.card) (by omega) hi'
      (subset_erase.mpr ⟨hr,hxr⟩) rfl
    have h2 := fitted_deficit_step hdm hv hi hl hxq
    omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.fitted_double
#print axioms VCShadow.FieldProof.fitted_deficit
