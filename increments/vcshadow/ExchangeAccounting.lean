import ContactShape

/-!
# Counting an exchange family by its occurrences of the core
and the two exceptional points.
-/
namespace VCShadow.Sections
open Finset FiveGraph
variable {α : Type*} [DecidableEq α] {F D : Finset (Finset α)}
    {x y t z w i : α} {W U : Finset α}

abbrev offRows (D : Finset (Finset α)) (y : α) := D.nonMemberSubfamily y
abbrev solo (G : Finset (Finset α)) (z w : α) :=
  (G.memberSubfamily z).nonMemberSubfamily w
abbrev neither (G : Finset (Finset α)) (z w : α) :=
  (G.nonMemberSubfamily z).nonMemberSubfamily w

def baseEdges (D : Finset (Finset α)) (y z w : α) := shadow 2 (cut z w (project y D))
def reach (D : Finset (Finset α)) (y z w : α) := (nbr z (project y D)).erase w

theorem base_flip (D : Finset (Finset α)) (y z w : α) :
    baseEdges D y z w = baseEdges D y w z := by rw [baseEdges,baseEdges,cut_commute]

theorem below_project (D : Finset (Finset α)) (z : α) (k : ℕ) :
    shadow k (project z D) ⊆ shadow k D := by
  rw [shadow_after_project]
  exact omit_sub _ _

theorem away_pair_lift {E : Finset α} (he : E ∈ shadow 2 (project y D))
    (hz : z ∉ E) (hw : w ∉ E) : E ∈ baseEdges D y z w := by
  rw [baseEdges,cut,shadow_after_project,shadow_after_project]
  exact mem_nonMemberSubfamily.mpr ⟨mem_nonMemberSubfamily.mpr ⟨he,hz⟩,hw⟩

theorem section_commute (D : Finset (Finset α)) (hne : z ≠ w) :
    (D.nonMemberSubfamily z).memberSubfamily w = solo D w z := by
  ext R
  simp only [solo,mem_memberSubfamily,mem_nonMemberSubfamily,mem_insert,hne,false_or]
  tauto

theorem partition_count (D : Finset (Finset α)) (hne : z ≠ w) :
    (solo D z w).card + (solo D w z).card + (neither D z w).card +
      (pointPair D z w).card = D.card := by
  have h1 := card_memberSubfamily_add_card_nonMemberSubfamily z D
  have h2 := card_memberSubfamily_add_card_nonMemberSubfamily w (D.memberSubfamily z)
  have h3 := card_memberSubfamily_add_card_nonMemberSubfamily w (D.nonMemberSubfamily z)
  rw [section_commute D hne] at h3
  change (pointPair D z w).card + (solo D z w).card = _ at h2
  change _ + (neither D z w).card = _ at h3
  omega

theorem base_count (D : Finset (Finset α)) (y : α) (hne : z ≠ w) :
    (shadow 2 (project y D)).card =
      (baseEdges D y z w).card + (reach D y z w).card + (reach D y w z).card +
        if w ∈ nbr z (project y D) then 1 else 0 := by
  let P := project y D
  have he : nbr w (project z P) = (nbr w P).erase z := by
    ext i
    rw [nbr_project,mem_erase]
    exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,hne.symm,h.1⟩⟩
  have h1 := pair_count z P
  have h2 := pair_count w (project z P)
  rw [he] at h2
  change (shadow 2 P).card = (shadow 2 (project w (project z P))).card +
    ((nbr z P).erase w).card + ((nbr w P).erase z).card + if w ∈ nbr z P then 1 else 0
  by_cases hh : w ∈ nbr z P
  · rw [if_pos hh]
    have := card_erase_add_one hh
    omega
  rw [if_neg hh,erase_eq_self.mpr hh]
  omega

theorem FiveSpokes.balance (h : FiveSpokes D y W) (hne : z ≠ w) :
    let G := offRows D y
    (baseEdges D y z w).card + (reach D y z w).card + (reach D y w z).card +
      (if w ∈ nbr z (project y D) then 1 else 0) + 3 ≤
        (D.memberSubfamily y).card + (solo G z w).card + (solo G w z).card +
        (neither G z w).card + (pointPair G z w).card := by
  intro G
  have hp : (D.memberSubfamily y).card + G.card = D.card :=
    card_memberSubfamily_add_card_nonMemberSubfamily y D
  have h1 := pair_count y D
  rw [h.neighbors,h.size,base_count D y hne] at h1
  have := partition_count G hne
  have := h.gap
  omega

theorem FiveSpokes.base_contains (h : FiveSpokes D y W) (hz : z ∉ W) (hw : w ∉ W) :
    shadow 2 (D.memberSubfamily y) ⊆ baseEdges D y z w := by
  intro E he
  obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp he
  have hsub := hs.trans ((in_used ha).trans h.link_support.subset)
  exact away_pair_lift (mem_shadow.mpr ⟨hc,A,mem_project.mpr
    ⟨(mem_memberSubfamily.mp ha).2,Or.inr (mem_memberSubfamily.mp ha).1⟩,hs⟩)
    (fun hh => hz (hsub hh)) (fun hh => hw (hsub hh))

theorem solo_large (hl : Large 2 D) (z w : α) : Large 1 (solo D z w) :=
  (link_min hl z).subfamily (omit_sub _ _)

theorem solo_support (D : Finset (Finset α)) (y z w : α) :
    usedPoints (solo (offRows D y) z w) ⊆ reach D y z w := by
  intro i hi
  obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
  obtain ⟨hz,hw⟩ := mem_nonMemberSubfamily.mp ha
  obtain ⟨hG,hzA⟩ := mem_memberSubfamily.mp hz
  exact mem_erase.mpr ⟨fun e => hw (e ▸ hiA),mem_nbr.mpr
    ⟨fun e => hzA (e ▸ hiA),_,omit_project D y hG,mem_insert_self _ _,mem_insert_of_mem hiA⟩⟩

theorem solo_base (D : Finset (Finset α)) (y z w : α) :
    shadow 2 (solo (offRows D y) z w) ⊆ baseEdges D y z w := by
  intro E he
  obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp he
  obtain ⟨hz,hw⟩ := mem_nonMemberSubfamily.mp ha
  obtain ⟨hG,hzA⟩ := mem_memberSubfamily.mp hz
  exact away_pair_lift (mem_shadow.mpr
    ⟨hc,_,omit_project D y hG,hs.trans (subset_insert _ _)⟩)
    (fun h => hzA (hs h)) (fun h => hw (hs h))

theorem neither_base (D : Finset (Finset α)) (y z w : α) :
    shadow 2 (neither (offRows D y) z w) ⊆ baseEdges D y z w := by
  intro E he
  obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp he
  obtain ⟨hz,hw⟩ := mem_nonMemberSubfamily.mp ha
  obtain ⟨hG,hzA⟩ := mem_nonMemberSubfamily.mp hz
  exact away_pair_lift (mem_shadow.mpr ⟨hc,A,omit_project D y hG,hs⟩)
    (fun h => hzA (hs h)) (fun h => hw (hs h))

end VCShadow.Sections
#print axioms VCShadow.Sections.FiveSpokes.balance
