import SectionTools

/-!
# Marked pairs, after Zhao–Ge, Lemma A.2

We use a budget U of unmarked points and replace U by U ∪ N(x) at
the induction step. Set subtraction from the ambient support is unnecessary.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y z : α} {A B U : Finset α}

def nbr (x : α) (F : Finset (Finset α)) :=
  (usedPoints F).filter fun y => ({x,y} : Finset α) ∈ shadow 2 F

theorem mem_nbr : y ∈ nbr x F ↔ y ≠ x ∧ ∃ A ∈ F, x ∈ A ∧ y ∈ A := by
  rw [nbr,mem_filter,mem_shadow,card_pair_eq_two_iff]
  simp only [insert_subset_iff,singleton_subset_iff,mem_used]
  constructor
  · exact fun h => ⟨h.2.1.symm,h.2.2⟩
  · rintro ⟨hne,A,ha,hx,hy⟩
    exact ⟨⟨A,ha,hy⟩,hne.symm,A,ha,hx,hy⟩

theorem nbr_symm : y ∈ nbr x F ↔ x ∈ nbr y F := by
  simp only [mem_nbr, ne_comm (a := y), and_comm (a := y ∈ _)]

theorem nbr_project : y ∈ nbr x (project z F) ↔
    y ∈ nbr x F ∧ x ≠ z ∧ y ≠ z := by
  simp only [mem_nbr,project,exists_mem_image,mem_erase]
  grind

theorem project_shadow (x : α) (F : Finset (Finset α)) :
    shadow 2 (project x F) = (shadow 2 F).nonMemberSubfamily x := by
  ext S
  rw [mem_shadow,mem_nonMemberSubfamily,mem_shadow]
  simp only [project,exists_mem_image,subset_erase]
  grind

theorem star_shadow (x : α) (F : Finset (Finset α)) :
    (shadow 2 F).memberSubfamily x = (nbr x F).image fun y => ({y} : Finset α) := by
  ext S
  rw [mem_memberSubfamily,mem_image]
  constructor
  · rintro ⟨h,hn⟩
    have hc := (mem_shadow.mp h).1
    rw [card_insert_of_notMem hn] at hc
    obtain ⟨y,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    obtain ⟨_,A,ha,hs⟩ := mem_shadow.mp h
    obtain ⟨hx,hy⟩ := insert_subset_iff.mp hs
    exact ⟨y,mem_nbr.mpr ⟨fun he => hn (mem_singleton.mpr he.symm),A,ha,hx,
      singleton_subset_iff.mp hy⟩,rfl⟩
  · rintro ⟨y,h,rfl⟩
    obtain ⟨hn,A,ha,hx,hy⟩ := mem_nbr.mp h
    exact ⟨mem_shadow.mpr ⟨card_pair hn.symm,A,ha,insert_subset_iff.mpr
      ⟨hx,singleton_subset_iff.mpr hy⟩⟩,fun he => hn (mem_singleton.mp he).symm⟩

theorem pair_count (x : α) (F : Finset (Finset α)) :
    (nbr x F).card + (shadow 2 (project x F)).card = (shadow 2 F).card := by
  have h := card_memberSubfamily_add_card_nonMemberSubfamily x (shadow 2 F)
  rw [star_shadow,card_image_of_injective _ (by
    intro a b he
    exact singleton_injective he),← project_shadow] at h
  exact h

def Marked (F : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ z : α, z ∉ U → (∀ A ∈ F, z ∈ A → 2 ≤ A.card) ∧
    ∀ A ∈ F, z ∈ A → ∀ B ∈ F, z ∈ B → A ⊆ B → A = B

theorem Marked.project (h : Marked F U) (x : α) :
    Marked (Sections.project x F) (U ∪ nbr x F) := by
  intro z hn
  have h1 : z ∉ U := fun hh => hn (mem_union_left _ hh)
  have h2 : z ∉ nbr x F := fun hh => hn (mem_union_right _ hh)
  have lift (A : Finset α) (hA : A ∈ Sections.project x F) (hz : z ∈ A) : A ∈ F := by
    obtain ⟨hx,hh⟩ := mem_project.mp hA
    exact hh.resolve_right fun hi => h2 (mem_nbr.mpr
      ⟨fun he => hx (he ▸ hz),insert x A,hi,mem_insert_self _ _,mem_insert_of_mem hz⟩)
  exact ⟨fun A hA hz => (h z h1).1 A (lift A hA hz) hz,
    fun A hA hza B hB hzb => (h z h1).2 _ (lift _ hA hza) hza _ (lift _ hB hzb) hzb⟩

theorem Marked.double_bound (h : Marked F U) (hv : F.vcDim ≤ 2) (hx : x ∉ U) :
    (double x F).card ≤ (U ∩ nbr x F).card := by
  have hac : IsAC (double x F) := by
    intro A ha B hb hs
    obtain ⟨hxa,_,ha'⟩ := mem_double.mp ha
    obtain ⟨hxb,_,hb'⟩ := mem_double.mp hb
    have he := (h x hx).2 _ ha' (mem_insert_self _ _) _ hb' (mem_insert_self _ _)
      (insert_subset_insert x hs)
    simpa [erase_insert hxa,erase_insert hxb] using congrArg (fun V => V.erase x) he
  have hne (A : Finset α) (ha : A ∈ double x F) : A.Nonempty := by
    obtain ⟨hn,_,hi⟩ := mem_double.mp ha
    have hle := (h x hx).1 _ hi (mem_insert_self _ _)
    rw [card_insert_of_notMem hn] at hle
    exact card_pos.mp (by omega)
  refine (one_bound hac (double_vc (d := 1) hv x) hne).trans (card_le_card ?_)
  intro y hy
  obtain ⟨A,hA,hya⟩ := mem_used.mp hy
  obtain ⟨hxa,ha,hi⟩ := mem_double.mp hA
  refine mem_inter.mpr ⟨?_,mem_nbr.mpr ⟨fun he => hxa (he ▸ hya),insert x A,hi,
    mem_insert_self _ _,mem_insert_of_mem hya⟩⟩
  by_contra hn
  have he := (h y hn).2 _ ha hya _ hi (mem_insert_of_mem hya) (subset_insert _ _)
  exact hxa (he.symm ▸ mem_insert_self _ _)

theorem marked_bound (h : Marked F U) (hv : F.vcDim ≤ 2) :
    F.card ≤ 1 + U.card + (shadow 2 F).card := by
  generalize hn : (usedPoints F).card = n
  induction n using Nat.strong_induction_on generalizing F U with
  | h n ih =>
    by_cases hs : usedPoints F ⊆ U
    · have := pair_pajor hv
      have := card_le_card hs
      omega
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr hs
    obtain ⟨hxF,hxu⟩ := mem_sdiff.mp hx
    have hlt : (usedPoints (project x F)).card < n := by
      rw [project_support]
      have := card_erase_add_one hxF
      omega
    have h1 := ih _ hlt (h.project x) (project_vc hv x) rfl
    have h2 := h.double_bound hv hxu
    have h3 := card_union_add_card_inter U (nbr x F)
    have h4 := pair_count x F
    have h5 := section_count x F
    omega

end VCShadow.Sections
#print axioms VCShadow.Sections.marked_bound
