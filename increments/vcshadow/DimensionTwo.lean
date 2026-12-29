import PairEquality

/-!
# Zhao–Ge, Theorem 4.4 in Lean
This proof follows Appendix A of arXiv:2611.24505, including the
classification on a subset of the ground set.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {C : Finset α} {x y : α}

theorem maximal_edge (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hbad : (shadow 2 F).card ≤ F.card)
    (hC : Complete F C) (hmax : ∀ K, Complete F K → K.card ≤ C.card)
    (hx : x ∈ C) (hy : y ∈ C) (hn : y ≠ x) :
    5 ≤ C.card ∧ (twins x y F) = ((C.erase x).erase y).powersetCard (C.card-3) := by
  have he := hC x hx y hy hn
  have hcl := common_full hac hv hl hbad he
  have heq := eq_of_subset_of_card_le (common_inside hC hx hy) (hmax _ hcl)
  have hnx : x ∉ common x y F :=
    fun h => (mem_nbr.mp (mem_inter.mp h).1).1 rfl
  have hny : y ∉ common x y F :=
    fun h => (mem_nbr.mp (mem_inter.mp h).2).1 rfl
  have hn' : x ∉ insert y (common x y F) := by simp [hnx,hn.symm]
  have hK : (C.erase x).erase y = common x y F := by
    rw [heq,erase_insert hn',erase_insert hny]
  obtain ⟨s,hs,hk,ht⟩ := twins_exact hac hv hl hbad he
  have hcard := congrArg card heq
  rw [card_insert_of_notMem hn',card_insert_of_notMem hny,hk] at hcard
  exact ⟨by omega,by rw [hK,show C.card-3 = s by omega,ht]⟩

theorem maximal_layer (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hl : Large 2 F) (hbad : (shadow 2 F).card ≤ F.card) : Layer 2 F := by
  classical
  obtain ⟨A,ha⟩ := hne
  have hA : Complete F A := fun i hi j hj hn => mem_nbr.mpr ⟨hn,A,ha,hi,hj⟩
  let G := univ.filter (Complete F)
  obtain ⟨C,hc,hmax⟩ := G.exists_max_image card
    ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩
  have hC := (mem_filter.mp hc).2
  have hm (K : Finset α) (hk : Complete F K) : K.card ≤ C.card :=
    hmax _ (mem_filter.mpr ⟨mem_univ _,hk⟩)
  have hc3 := (hl _ ha).trans (hm A hA)
  have hc5 : 5 ≤ C.card := by
    obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (C.erase a).card by
      rw [card_erase_of_mem ha'];omega)
    exact (maximal_edge hac hv hl hbad hC hm ha' (mem_erase.mp hb).2
      (mem_erase.mp hb).1).1
  have hsub : C.powersetCard (C.card-2) ⊆ F := by
    intro H hH
    obtain ⟨hh,hcH⟩ := mem_powersetCard.mp hH
    obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < H.card by omega)
    obtain ⟨b,hb⟩ := sdiff_nonempty.mpr (show ¬ C ⊆ H from
      fun hs => by have := card_le_card hs;omega)
    obtain ⟨hbc,hbn⟩ := mem_sdiff.mp hb
    have hba : b ≠ a := fun h => hbn (h.symm ▸ ha')
    have ht := (maximal_edge hac hv hl hbad hC hm (hh ha') hbc hba).2
    have hmem : H.erase a ∈ twins a b F := by
      rw [ht,mem_powersetCard]
      refine ⟨subset_erase.mpr ⟨erase_subset_erase _ hh,fun h => hbn (mem_erase.mp h).2⟩,?_⟩
      rw [card_erase_of_mem ha',hcH]
      omega
    have hf := (twins_lift hac hmem).2.2.1
    rwa [insert_erase ha'] at hf
  exact ⟨C.card-2,C,by omega,by omega,eq_of_layer_subset hac hv (by omega)
    (by omega) hsub⟩

theorem dimension_two_shadow (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hl : Large 2 F) :
    F.card ≤ (shadow 2 F).card ∧ (F.card = (shadow 2 F).card ↔ Layer 2 F) := by
  by_cases hs : F.card < (shadow 2 F).card
  · exact ⟨hs.le,fun h => (hs.ne h).elim,layer_eq_card⟩
  have lay := maximal_layer hne hac hv hl (le_of_not_gt hs)
  exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

end VCShadow.Sections

namespace VCShadow
open Finset

theorem ResidualFamily.three_le {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {d : ℕ} (h : ResidualFamily d F) : 3 ≤ d := by
  have hd := h.dimension
  by_contra! hn
  have he : d = 2 := by omega
  subst d
  exact h.not_layer ((Sections.dimension_two_shadow h.tight.nonempty h.ac h.vc h.large).2.mp
    h.tight.equal)

theorem conjecture_iff_three : Conjecture ↔
    ¬ ∃ n d : ℕ, 3 ≤ d ∧ ∃ F : Finset (Finset (Fin n)), ResidualFamily d F := by
  rw [conjecture_iff_no_residual]
  constructor
  · rintro h ⟨n,d,_,F,hr⟩
    exact h ⟨n,d,F,hr⟩
  · rintro h ⟨n,d,F,hr⟩
    exact h ⟨n,d,hr.three_le,F,hr⟩

end VCShadow
#print axioms VCShadow.Sections.pair_slack
#print axioms VCShadow.Sections.dimension_two_shadow
#print axioms VCShadow.ResidualFamily.three_le
#print axioms VCShadow.conjecture_iff_three
