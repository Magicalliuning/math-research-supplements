import GapBoundary

/-!
# Rigidity about one vertex in the pair shadow

It suffices that the exchanges have full cardinality on edges
incident to one specified vertex. Maximize a clique through it.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {C : Finset α} {x y : α}

theorem NearTwo.full_at_edge (h : NearTwo F)
    (hreplete : (common x y F).card ≤ (twins x y F).card)
    (hc : Complete F C) (hx : x ∈ C) (hy : y ∈ C) (hn : x ≠ y)
    (hmax : ∀ K, y ∈ K → Complete F K → K.card ≤ C.card) :
    5 ≤ C.card ∧ twins x y F = ((C.erase x).erase y).powersetCard (C.card-3) := by
  have he := hc x hx y hy hn.symm
  have hcl : Complete F (common x y F) :=
    by_contradiction fun hh => hreplete.not_gt (common_short h.ac h.vc h.large he hh)
  have hfull : Complete F (insert x (insert y (common x y F))) := by
    apply (hcl.adjoin (x := y) (fun _ hi _ => (mem_inter.mp hi).2)).adjoin
    intro i hi _
    rcases mem_insert.mp hi with rfl | hi'
    · exact he
    exact (mem_inter.mp hi').1
  have hC := eq_of_subset_of_card_le (common_inside hc hx hy)
    (hmax _ (mem_insert_of_mem (mem_insert_self _ _)) hfull)
  have hnx : x ∉ common x y F := fun hh => (mem_nbr.mp (mem_inter.mp hh).1).1 rfl
  have hny : y ∉ common x y F := fun hh => (mem_nbr.mp (mem_inter.mp hh).2).1 rfl
  have hn' : x ∉ insert y (common x y F) := by simp [hn,hnx]
  have hrest : (C.erase x).erase y = common x y F := by
    rw [hC,erase_insert hn',erase_insert hny]
  have hne := card_pos.mp ((card_pos.mpr (common_nonempty h.large he)).trans_le hreplete)
  obtain ⟨r,hr,hq,hrw⟩ := one_on_container hne (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_large h.ac h.large x y)
    (twins_support h.ac x y) hreplete
  have hcnt := congrArg card hC
  rw [card_insert_of_notMem hn',card_insert_of_notMem hny,hq] at hcnt
  exact ⟨by omega,by rw [hrest,show C.card-3 = r by omega,hrw]⟩

theorem NearTwo.full_at_vertex (h : NearTwo F) (hy : y ∈ usedPoints F)
    (hfull : ∀ x ∈ nbr y F, (common x y F).card ≤ (twins x y F).card) :
    Layer 2 F ∧ Universal F y := by
  classical
  obtain ⟨A,ha,hyA⟩ := mem_used.mp hy
  let L := univ.filter (fun K : Finset α => y ∈ K ∧ Complete F K)
  have hA : Complete F A := fun _ hi _ hj hn => mem_nbr.mpr ⟨hn,A,ha,hi,hj⟩
  have haL : A ∈ L := mem_filter.mpr ⟨mem_univ _,hyA,hA⟩
  obtain ⟨C,hcL,hmax⟩ := L.exists_max_image card ⟨A,haL⟩
  obtain ⟨hyC,hc⟩ := (mem_filter.mp hcL).2
  have hm (K : Finset α) (hyK : y ∈ K) (hK : Complete F K) :
      K.card ≤ C.card := hmax K (mem_filter.mpr ⟨mem_univ _,hyK,hK⟩)
  have hed (x : α) (hx : x ∈ C) (hne : x ≠ y) := h.full_at_edge
    (hfull _ (hc y hyC x hx hne)) hc hx hyC hne hm
  have h3 := (h.large A ha).trans (hmax A haL)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C.erase y).card by
    have := card_erase_add_one hyC;omega)
  have h5 := (hed x (mem_erase.mp hx).2 (mem_erase.mp hx).1).1
  have hin : C.powersetCard (C.card-2) ⊆ F := by
    intro B hb
    obtain ⟨hs,hb'⟩ := mem_powersetCard.mp hb
    by_cases hyB : y ∈ B
    · obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ C ⊆ B from fun hc' => by
        have := card_le_card hc';omega)
      obtain ⟨hiC,hiB⟩ := mem_sdiff.mp hi
      have hin : i ≠ y := fun e => hiB (e.symm ▸ hyB)
      have ht : B.erase y ∈ twins i y F := by
        rw [(hed i hiC hin).2,mem_powersetCard]
        refine ⟨erase_subset_erase _ (subset_erase.mpr ⟨hs,hiB⟩),?_⟩
        rw [card_erase_of_mem hyB,hb']; omega
      have hh := (twins_lift h.ac ht).2.2.2
      rwa [insert_erase hyB] at hh
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
      have hin : i ≠ y := fun e => hyB (e ▸ hi)
      have ht : B.erase i ∈ twins i y F := by
        rw [(hed i (hs hi) hin).2,mem_powersetCard]
        refine ⟨subset_erase.mpr ⟨erase_subset_erase _ hs,fun h => hyB (mem_erase.mp h).2⟩,?_⟩
        rw [card_erase_of_mem hi,hb']; omega
      have hh := (twins_lift h.ac ht).2.2.1
      rwa [insert_erase hi] at hh
  have he := eq_of_layer_subset (d := 2) h.ac h.vc (by omega) (by omega) hin
  refine ⟨⟨C.card-2,C,by omega,by omega,he⟩,?_⟩
  intro i hi hne
  obtain ⟨B,hb,hib⟩ := mem_used.mp hi
  exact hc _ hyC i ((mem_powersetCard.mp (he ▸ hb)).1 hib) hne

theorem NearTwo.nonuniversal_deletion (h : NearTwo F)
    (hy : y ∈ usedPoints F) (hn : ¬ Universal F y) :
    ∃ z ∈ usedPoints F, y ∉ nbr z F ∧ z ≠ y ∧
      (F.memberSubfamily z).card ≤ (nbr z F).card := by
  by_contra hno
  apply hn
  refine (h.full_at_vertex hy ?_).2
  intro x hx
  by_contra! hlt
  exact hno (h.deficit_deletion (nbr_symm.mp hx) hlt hn)

end VCShadow.Sections
#print axioms VCShadow.Sections.NearTwo.full_at_vertex
#print axioms VCShadow.Sections.NearTwo.nonuniversal_deletion
