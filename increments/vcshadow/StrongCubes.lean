import ProjectionReduction

/-!
# Shattering-extremal families and cubes

A self-contained proof of the strong-shattering facts needed below.
The extremal-family characterization is classical (Bollobás–Radcliffe
and the equivalent lopsided-family literature).
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
  {A S T : Finset α} {x : α}

def Cube (F : Finset (Finset α)) (T A : Finset α) : Prop :=
  Disjoint A T ∧ ∀ P ⊆ T, A ∪ P ∈ F

def Strong (F : Finset (Finset α)) (T : Finset α) : Prop := ∃ A, Cube F T A

theorem Strong.sub (h : Strong F T) (hs : S ⊆ T) : Strong F S := by
  obtain ⟨B,hd,hb⟩ := h
  exact ⟨B,disjoint_of_subset_right hs hd,fun P hp => hb _ (hp.trans hs)⟩

theorem strong_card [Fintype α] (h : ∀ T ∈ G, Strong F T) : G.card ≤ F.card := by
  let D := univ \ F
  have hdis : Disjoint (G.image (fun T => Tᶜ)) D.shatterer := by
    apply disjoint_left.mpr
    intro S hs hd
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨B,hb,hc⟩ := h _ ht
    have hsub : B ⊆ Tᶜ := fun i hi => mem_compl.mpr
      (fun hj => disjoint_left.mp hb hi hj)
    obtain ⟨X,hx,hix⟩ := (mem_shatterer.mp hd) hsub
    apply (mem_sdiff.mp hx).2
    have he : B ∪ (T ∩ X) = X := by
      rw [← hix]; ext i; simp only [mem_union,mem_inter,mem_compl]; tauto
    exact he ▸ hc _ inter_subset_left
  have hle := card_le_card (subset_univ ((G.image (fun T => Tᶜ)) ∪ D.shatterer))
  rw [card_union_of_disjoint hdis,card_image_of_injective _ (by
    intro T S e;exact compl_injective e)] at hle
  have h1 := card_le_card_shatterer D
  have h2 : D.card + F.card = (univ : Finset (Finset α)).card :=
    card_sdiff_add_card_eq_card (subset_univ _)
  omega

theorem project_shat (h : (project x F).Shatters T) :
    x ∉ T ∧ F.Shatters T := by
  obtain ⟨B,hB,hs⟩ := h.exists_superset
  have hn : x ∉ T := fun hh => (mem_project.mp hB).1 (hs hh)
  refine ⟨hn,?_⟩
  intro P hp
  obtain ⟨A,ha,he⟩ := h hp
  rcases (mem_project.mp ha).2 with hh | hh
  · exact ⟨A,hh,he⟩
  · exact ⟨_,hh,(inter_insert_of_notMem hn).trans he⟩

theorem double_shat (h : (double x F).Shatters T) :
    x ∉ T ∧ F.Shatters (insert x T) := by
  obtain ⟨B,hB,hs⟩ := h.exists_superset
  refine ⟨fun hh => (mem_double.mp hB).1 (hs hh),?_⟩
  intro P hp
  obtain ⟨A,ha,he⟩ := h (subset_insert_iff.mp hp)
  obtain ⟨hn,ha',hi⟩ := mem_double.mp ha
  by_cases hh : x ∈ P
  · exact ⟨_,hi,by rw [← insert_inter_distrib,he,insert_erase hh]⟩
  · exact ⟨_,ha',by rw [insert_inter_of_notMem hn,he,erase_eq_self.mpr hh]⟩

theorem double_extremal (h : F.card = F.shatterer.card) (x : α) :
    (double x F).card = (double x F).shatterer.card ∧
    ∀ T, x ∉ T → F.Shatters (insert x T) → (double x F).Shatters T := by
  let U := (project x F).shatterer
  let V := (double x F).shatterer
  have hp : ∀ T ∈ U, x ∉ T ∧ F.Shatters T := fun _ ht =>
    project_shat (mem_shatterer.mp ht)
  have hd : ∀ T ∈ V, x ∉ T ∧ F.Shatters (insert x T) := fun _ ht =>
    double_shat (mem_shatterer.mp ht)
  have hsub : U ∪ V.image (insert x) ⊆ F.shatterer := by
    intro T ht
    apply mem_shatterer.mpr
    rcases mem_union.mp ht with hu | hv
    · exact (hp T hu).2
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hv
    exact (hd S hs).2
  have hdis : Disjoint U (V.image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro T ht hv
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hv
    exact (hp _ ht).1 (mem_insert_self _ _)
  have hinj : Set.InjOn (fun T : Finset α => insert x T) V := by
    intro R hr S hs e
    simpa [erase_insert (hd _ hr).1,erase_insert (hd _ hs).1] using
      congrArg (fun Q => Q.erase x) e
  have hcnt : (U ∪ V.image (insert x)).card = U.card + V.card := by
    rw [card_union_of_disjoint hdis,card_image_of_injOn hinj]
  have h1 : (project x F).card ≤ U.card := card_le_card_shatterer _
  have h2 : (double x F).card ≤ V.card := card_le_card_shatterer _
  have h3 := section_count x F
  have h4 := card_le_card hsub
  have heq := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨show (double x F).card = V.card by omega,?_⟩
  intro T hn ht
  have hh := mem_shatterer.mpr ht
  rw [← heq] at hh
  rcases mem_union.mp hh with hu | hv
  · exact ((hp _ hu).1 (mem_insert_self _ _)).elim
  obtain ⟨S,hs,e⟩ := mem_image.mp hv
  have he : S = T := by
    simpa [erase_insert (hd _ hs).1,erase_insert hn] using congrArg (fun Q => Q.erase x) e
  exact mem_shatterer.mp (he ▸ hs)

theorem extremal_strong (h : F.card = F.shatterer.card) (ht : F.Shatters T) :
    Strong F T := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨A,ha,_⟩ := ht.exists_superset
    refine ⟨A,by simp,?_⟩
    intro P hp
    have he : P = ∅ := Subset.antisymm hp (empty_subset _)
    simpa [he] using ha
  | @insert i T hi ih =>
    obtain ⟨he,hs⟩ := double_extremal h i
    obtain ⟨B,hb,hc⟩ := ih he (hs T hi ht)
    have hn : i ∉ B := by
      have hh := hc ∅ (empty_subset _)
      rw [union_empty] at hh
      exact (mem_double.mp hh).1
    refine ⟨B,disjoint_insert_right.mpr ⟨hn,hb⟩,?_⟩
    intro P hp
    obtain ⟨_,h1,h2⟩ := mem_double.mp (hc _ (subset_insert_iff.mp hp))
    by_cases h : i ∈ P
    · rw [← union_insert,insert_erase h] at h2
      exact h2
    · rwa [erase_eq_self.mpr h] at h1

end VCShadow.Sections
#print axioms VCShadow.Sections.extremal_strong
