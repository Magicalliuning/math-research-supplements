import SixGap

/-!
# A universal degree law for gap-one pair shadows

For any antichain of VC dimension at most two with all members of size at least
three and pair shadow within one of its cardinality, every edge `u ~ x` satisfies
`|common u x F| ≤ |twins u x F| + 1 ≤ |(F.memberSubfamily u).nonMemberSubfamily x| + 1`.
In particular, every point `x` in the link `L = F.memberSubfamily u` has link
degree at most `|(L.nonMemberSubfamily x)| + 1`, holding on any ground set size.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {u x : α}

theorem twins_subset_link_omit (hac : IsAC F) :
    twins u x F ⊆ (F.memberSubfamily u).nonMemberSubfamily x := by
  intro A hA
  obtain ⟨_, hnx, hux, _⟩ := twins_lift hac hA
  exact mem_nonMemberSubfamily.mpr ⟨mem_memberSubfamily.mpr ⟨hux, (twins_lift hac hA).1⟩, hnx⟩

theorem link_nbr_subset_common :
    nbr x (F.memberSubfamily u) ⊆ common u x F := by
  intro i hi
  obtain ⟨hix, A, hA, hxA, hiA⟩ := mem_nbr.mp hi
  obtain ⟨hmem, hnu⟩ := mem_memberSubfamily.mp hA
  have hiu : i ≠ u := fun e => hnu (e ▸ hiA)
  exact mem_inter.mpr ⟨
    mem_nbr.mpr ⟨hiu, insert u A, hmem, mem_insert_self _ _, mem_insert_of_mem hiA⟩,
    mem_nbr.mpr ⟨hix, insert u A, hmem, mem_insert_of_mem hxA, mem_insert_of_mem hiA⟩⟩

theorem near_common_le_twins (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hx : x ∈ nbr u F) :
    (common u x F).card ≤ (twins u x F).card + 1 := by
  have h := pair_slack hac hv hl hx
  omega

theorem near_link_degree_le_omit (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hx : x ∈ nbr u F) :
    (nbr x (F.memberSubfamily u)).card ≤ ((F.memberSubfamily u).nonMemberSubfamily x).card + 1 := by
  have h1 := card_le_card (link_nbr_subset_common (F := F) (u := u) (x := x))
  have h2 := near_common_le_twins hac hv hl hgap hx
  have h3 := card_le_card (twins_subset_link_omit (u := u) (x := x) hac)
  omega

theorem near_common_le_omit_both (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hx : x ∈ nbr u F) :
    (common u x F).card ≤ ((F.memberSubfamily u).nonMemberSubfamily x).card + 1 ∧
    (common u x F).card ≤ ((F.memberSubfamily x).nonMemberSubfamily u).card + 1 := by
  have h1 := near_common_le_twins hac hv hl hgap hx
  have h2 := card_le_card (twins_subset_link_omit (u := u) (x := x) hac)
  have hx' : u ∈ nbr x F := nbr_symm.mp hx
  have h3 := near_common_le_twins hac hv hl hgap hx'
  have h4 := card_le_card (twins_subset_link_omit (u := x) (x := u) hac)
  have hcomm : common x u F = common u x F := inter_comm _ _
  rw [hcomm] at h3
  exact ⟨by omega, by omega⟩

theorem near_twins_union_bound (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hx : x ∈ nbr u F) :
    let T := twins u x F
    T ⊆ (F.memberSubfamily u).nonMemberSubfamily x ∧
    IsAC T ∧ T.vcDim ≤ 1 ∧ Large 1 T ∧
    (nbr x (F.memberSubfamily u) ∪ usedPoints T).card ≤ T.card + 1 := by
  intro T
  have hsub : T ⊆ (F.memberSubfamily u).nonMemberSubfamily x := twins_subset_link_omit hac
  have h1 : nbr x (F.memberSubfamily u) ⊆ common u x F := link_nbr_subset_common
  have h2 : usedPoints T ⊆ common u x F := twins_support hac u x
  have h3 := card_le_card (union_subset h1 h2)
  have h4 := near_common_le_twins hac hv hl hgap hx
  exact ⟨hsub, twins_ac hac u x, double_vc (project_vc hv u) x, twins_large hac hl u x,
    le_trans h3 h4⟩

theorem near_twins_full_of_tight (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hx : x ∈ nbr u F)
    (htight : (nbr x (F.memberSubfamily u)).card = ((F.memberSubfamily u).nonMemberSubfamily x).card + 1) :
    twins u x F = (F.memberSubfamily u).nonMemberSubfamily x ∧
    (nbr x (F.memberSubfamily u) ∪ usedPoints ((F.memberSubfamily u).nonMemberSubfamily x)).card ≤
      ((F.memberSubfamily u).nonMemberSubfamily x).card + 1 := by
  have ⟨hsub, _, _, _, hbd⟩ := near_twins_union_bound hac hv hl hgap hx
  have hle : (nbr x (F.memberSubfamily u)).card ≤
      (nbr x (F.memberSubfamily u) ∪ usedPoints (twins u x F)).card := card_le_card subset_union_left
  have heq : twins u x F = (F.memberSubfamily u).nonMemberSubfamily x :=
    eq_of_subset_of_card_le hsub (by omega)
  exact ⟨heq, heq ▸ hbd⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.near_link_degree_le_omit
#print axioms VCShadow.Sections.near_common_le_omit_both
#print axioms VCShadow.Sections.near_twins_union_bound
#print axioms VCShadow.Sections.near_twins_full_of_tight
