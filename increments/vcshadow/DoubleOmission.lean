import ProjectedLink

/-!
# Two exceptional coordinates of a projection of VC dimension at most three

The cost of forgetting both is bounded by the number of three-faces
lost. The two member sections must be antichains of minimum size three.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {P : Finset (Finset α)} {z w : α} {k : ℕ}

theorem project_member_comm (P : Finset (Finset α)) (hne : z ≠ w) :
    (project z P).memberSubfamily w = project z (P.memberSubfamily w) := by
  ext T
  simp only [mem_memberSubfamily,mem_project,mem_insert,insert_comm z w T,hne,
    false_or,not_or]
  tauto

theorem cut_commute (P : Finset (Finset α)) (z w : α) : cut z w P = cut w z P := by
  ext T
  simp only [in_cut,Finset.erase_right_comm (a := z) (b := w)]

theorem shadow_after_project (P : Finset (Finset α)) (k : ℕ) (z : α) :
    shadow k (project z P) = (shadow k P).nonMemberSubfamily z := by
  ext S
  rw [mem_shadow,mem_nonMemberSubfamily,mem_shadow]
  simp only [project,exists_mem_image,subset_erase]
  grind

theorem shadow_after_member (P : Finset (Finset α)) (k : ℕ) (z : α) :
    shadow k (P.memberSubfamily z) = (shadow (k+1) P).memberSubfamily z := by
  ext S
  rw [mem_shadow,mem_memberSubfamily,mem_shadow]
  constructor
  · rintro ⟨hc,A,ha,hs⟩
    obtain ⟨hi,hn⟩ := mem_memberSubfamily.mp ha
    have hns : z ∉ S := fun h => hn (hs h)
    exact ⟨⟨by rw [card_insert_of_notMem hns,hc],_,hi,insert_subset_insert _ hs⟩,hns⟩
  · rintro ⟨⟨hc,A,ha,hs⟩,hn⟩
    rw [card_insert_of_notMem hn] at hc
    obtain ⟨hz,hsa⟩ := insert_subset_iff.mp hs
    exact ⟨by omega,A.erase z,mem_memberSubfamily.mpr
      ⟨by rwa [insert_erase hz],notMem_erase _ _⟩,subset_erase.mpr ⟨hsa,hn⟩⟩

theorem split_shadow (P : Finset (Finset α)) (k : ℕ) (z : α) :
    (shadow k (P.memberSubfamily z)).card + (shadow (k+1) (project z P)).card =
      (shadow (k+1) P).card := by
  rw [shadow_after_member,shadow_after_project,card_memberSubfamily_add_card_nonMemberSubfamily]

theorem double_avoids (hne : z ≠ w) (ha : IsAC (P.memberSubfamily w)) :
    double z P ⊆ (P.memberSubfamily z).nonMemberSubfamily w := by
  intro A hA
  obtain ⟨hn,h,h'⟩ := mem_double.mp hA
  apply mem_nonMemberSubfamily.mpr
  refine ⟨(mem_inter.mp hA).1,?_⟩
  intro hw
  have h1 : A.erase w ∈ P.memberSubfamily w :=
    mem_memberSubfamily.mpr ⟨by rwa [insert_erase hw],notMem_erase _ _⟩
  have h2 : (insert z A).erase w ∈ P.memberSubfamily w :=
    mem_memberSubfamily.mpr ⟨by rwa [insert_erase (mem_insert_of_mem hw)],notMem_erase _ _⟩
  have he := ha _ h1 _ h2 (erase_subset_erase _ (subset_insert _ _))
  have hz : z ∈ A.erase w := he.symm ▸ mem_erase.mpr ⟨hne,mem_insert_self _ _⟩
  exact hn (mem_erase.mp hz).2

theorem two_omissions [Fintype α] (hne : z ≠ w) (hv : P.vcDim ≤ 3)
    (haz : IsAC (P.memberSubfamily z)) (hlz : Large 2 (P.memberSubfamily z))
    (haw : IsAC (P.memberSubfamily w)) (hlw : Large 2 (P.memberSubfamily w)) :
    P.card + (shadow 3 (cut z w P)).card ≤ (cut z w P).card + (shadow 3 P).card := by
  have h1 : (double z P).card ≤ (shadow 2 ((project w P).memberSubfamily z)).card := by
    have hs : double z P ⊆ P.memberSubfamily z := inter_subset_left
    rcases (double z P).eq_empty_or_nonempty with he | hh
    · simp [he]
    have hv' : (double z P).vcDim ≤ 2 := double_vc hv z
    rw [project_member_comm P hne.symm]
    exact (dimension_two_shadow hh (haz.subfamily hs) hv' (hlz.subfamily hs)).1.trans
      (card_le_card (shadow_mono ((double_avoids hne haw).trans (omit_project _ _))))
  have h2 : (double w (project z P)).card ≤ (shadow 2 (P.memberSubfamily w)).card := by
    refine projected_pair_bound haw hlw (x := z) ?_ (double_vc (project_vc hv z) w)
    rw [← project_member_comm P hne]
    exact inter_subset_left
  have h3 := split_shadow P 2 w
  have h4 := split_shadow (project w P) 2 z
  have h5 := section_count z P
  have h6 := section_count w (project z P)
  change _ + (shadow 3 (project w P)).card = (shadow 3 P).card at h3
  change _ + (shadow 3 (cut w z P)).card = (shadow 3 (project w P)).card at h4
  rw [cut_commute P w z] at h4
  change (cut z w P).card + _ = _ at h6
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.two_omissions
