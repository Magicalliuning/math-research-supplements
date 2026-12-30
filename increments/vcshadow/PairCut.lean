import MarkedPairs

/-!
# Zhao–Ge, Theorem 4.4, the cut at an arbitrary edge

The common neighborhood controls all double sections. In case of equality
the double section is an entire codimension-one layer there.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y z : α} {A B : Finset α}

def cut (x y : α) (F : Finset (Finset α)) := project y (project x F)
def twins (x y : α) (F : Finset (Finset α)) := double y (project x F)
def common (x y : α) (F : Finset (Finset α)) := nbr x F ∩ nbr y F
def edgeBudget (x y : α) (F : Finset (Finset α)) := (nbr x F).erase y ∪ (nbr y F).erase x

theorem twins_lift (hac : IsAC F) (h : A ∈ twins x y F) :
    x ∉ A ∧ y ∉ A ∧ insert x A ∈ F ∧ insert y A ∈ F := by
  obtain ⟨hy,h1,h2⟩ := mem_double.mp h
  obtain ⟨hx,ha⟩ := mem_project.mp h1
  have no (S T : Finset α) (hs : S ∈ F) (ht : T ∈ F)
      (hsub : S ⊆ T) (hn : y ∉ S) (hm : y ∈ T) : False :=
    hn ((hac S hs T ht hsub).symm ▸ hm)
  have hxa : insert x A ∈ F := by
    refine ha.resolve_left ?_
    intro hA
    rcases (mem_project.mp h2).2 with hh | hh
    · exact no _ _ hA hh (subset_insert _ _) hy (mem_insert_self _ _)
    · exact no _ _ hA hh ((subset_insert _ _).trans (subset_insert _ _)) hy
        (mem_insert_of_mem (mem_insert_self _ _))
  have hya := (mem_project.mp h2).2.resolve_right (fun hh =>
    no _ _ hxa hh (insert_subset_insert x (subset_insert _ _)) (by
      intro hm
      rcases mem_insert.mp hm with he | hn
      · exact (mem_project.mp h2).1 (mem_insert.mpr (Or.inl he.symm))
      · exact hy hn)
      (mem_insert_of_mem (mem_insert_self _ _)))
  exact ⟨hx,hy,hxa,hya⟩

theorem twins_ac (hac : IsAC F) (x y : α) : IsAC (twins x y F) := by
  intro A ha B hb hs
  obtain ⟨hxa,_,ha',_⟩ := twins_lift hac ha
  obtain ⟨hxb,_,hb',_⟩ := twins_lift hac hb
  have he := hac _ ha' _ hb' (insert_subset_insert x hs)
  simpa [erase_insert hxa,erase_insert hxb] using congrArg (fun V => V.erase x) he

theorem twins_large (hac : IsAC F) (hl : Large 2 F) (x y : α) :
    Large 1 (twins x y F) := by
  intro A ha
  obtain ⟨hxa,_,ha',_⟩ := twins_lift hac ha
  have hle := hl _ ha'
  rw [card_insert_of_notMem hxa] at hle
  omega

theorem twins_support (hac : IsAC F) (x y : α) :
    usedPoints (twins x y F) ⊆ common x y F := by
  intro i hi
  obtain ⟨A,hA,hia⟩ := mem_used.mp hi
  obtain ⟨hx,hy,hxa,hya⟩ := twins_lift hac hA
  exact mem_inter.mpr ⟨mem_nbr.mpr ⟨fun h => hx (h ▸ hia),_,hxa,mem_insert_self _ _,
    mem_insert_of_mem hia⟩,mem_nbr.mpr ⟨fun h => hy (h ▸ hia),_,hya,mem_insert_self _ _,
    mem_insert_of_mem hia⟩⟩

theorem cut_marked (hac : IsAC F) (hl : Large 2 F) (x y : α) :
    Marked (cut x y F) (edgeBudget x y F) := by
  intro z hz
  have lift (A : Finset α) (ha : A ∈ cut x y F) (hza : z ∈ A) : A ∈ F := by
    obtain ⟨hy,hh⟩ := mem_project.mp ha
    have hzy : z ≠ y := fun e => hy (e ▸ hza)
    rcases hh with h1 | h2
    · obtain ⟨hx,hA⟩ := mem_project.mp h1
      exact hA.resolve_right fun h => hz (mem_union_left _ (mem_erase.mpr
        ⟨hzy,mem_nbr.mpr ⟨fun e => hx (e ▸ hza),_,h,mem_insert_self _ _,
          mem_insert_of_mem hza⟩⟩))
    · obtain ⟨hx,hA⟩ := mem_project.mp h2
      have hzx : z ≠ x := fun e => hx (mem_insert_of_mem (e ▸ hza))
      have hn : z ∈ nbr y F := by
        rcases hA with h | h
        · exact mem_nbr.mpr ⟨hzy,_,h,mem_insert_self _ _,mem_insert_of_mem hza⟩
        · exact mem_nbr.mpr ⟨hzy,_,h,mem_insert_of_mem (mem_insert_self _ _),
            mem_insert_of_mem (mem_insert_of_mem hza)⟩
      exact (hz (mem_union_right _ (mem_erase.mpr ⟨hzx,hn⟩))).elim
  exact ⟨fun A ha hza => le_trans (by decide : 2 ≤ 2+1) (hl _ (lift A ha hza)),
    fun A ha hza B hb hzb => hac _ (lift _ ha hza) _ (lift _ hb hzb)⟩

theorem cut_count (hy : y ∈ nbr x F) :
    (shadow 2 F).card = (shadow 2 (cut x y F)).card +
      (edgeBudget x y F).card + (common x y F).card + 1 := by
  have hne := (mem_nbr.mp hy).1
  have he : nbr y (project x F) = (nbr y F).erase x := by
    ext z
    simp only [nbr_project,mem_erase]
    tauto
  have hi : (nbr x F).erase y ∩ (nbr y F).erase x = common x y F := by
    ext z
    have h1 : z ∈ nbr x F → z ≠ x := fun h => (mem_nbr.mp h).1
    have h2 : z ∈ nbr y F → z ≠ y := fun h => (mem_nbr.mp h).1
    simp only [common,mem_inter,mem_erase]
    tauto
  have h1 := pair_count x F
  have h2 := pair_count y (project x F)
  rw [he] at h2
  have h3 := card_union_add_card_inter ((nbr x F).erase y) ((nbr y F).erase x)
  rw [hi] at h3
  have h4 := card_erase_add_one hy
  unfold cut edgeBudget
  omega

theorem pair_slack (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hy : y ∈ nbr x F) :
    F.card + (common x y F).card ≤ (shadow 2 F).card + (twins x y F).card := by
  have h0 := section_count y (project x F)
  rw [ac_project hac] at h0
  have h1 := marked_bound (cut_marked hac hl x y) (project_vc (project_vc hv x) y)
  rw [cut_count hy]
  unfold cut twins at *
  omega

end VCShadow.Sections
