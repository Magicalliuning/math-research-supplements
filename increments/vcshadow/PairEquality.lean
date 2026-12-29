import PairCut

/-!
# Equality in the pair bound
From the proof of Zhao and Ge, Theorem 4.4. We reuse the link criterion
at d=1 for the equality statement in their Lemma A.1.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {x y z : α} {K C : Finset α}

theorem common_nonempty (hl : Large 2 F) (hy : y ∈ nbr x F) :
    (common x y F).Nonempty := by
  obtain ⟨hne,A,ha,hx,hy'⟩ := mem_nbr.mp hy
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun h => by
    have h0 := (hl _ ha).trans ((card_le_card h).trans card_le_two)
    omega)
  obtain ⟨hzA,hn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨z,mem_inter.mpr ⟨mem_nbr.mpr ⟨hn.1,A,ha,hx,hzA⟩,
    mem_nbr.mpr ⟨hn.2,A,ha,hy',hzA⟩⟩⟩

theorem singletons (F : Finset (Finset α)) :
    (shadow 1 F).card = (usedPoints F).card := by
  have he : shadow 1 F = (usedPoints F).image fun i => ({i} : Finset α) := by
    ext S
    rw [mem_shadow,mem_image]
    constructor
    · rintro ⟨hc,A,ha,hs⟩
      obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      exact ⟨i,mem_used.mpr ⟨A,ha,singleton_subset_iff.mp hs⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨A,ha,h⟩ := mem_used.mp hi
      exact ⟨card_singleton _,A,ha,singleton_subset_iff.mpr h⟩
  rw [he,card_image_of_injective _ (by intro a b h; exact singleton_injective h)]

theorem twins_exact [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hbad : (shadow 2 F).card ≤ F.card) (hy : y ∈ nbr x F) :
    ∃ s : ℕ, 1 < s ∧ (common x y F).card = s+1 ∧
      twins x y F = (common x y F).powersetCard s := by
  let G := twins x y F
  let K := common x y F
  have hvc : G.vcDim ≤ 1 := double_vc (project_vc hv x) y
  have hac' := twins_ac hac x y
  have hl' := twins_large hac hl x y
  have hle : G.card ≤ (usedPoints G).card := by
    rw [← singletons]
    exact vc_one_bound hac' hvc hl'
  have hsub : usedPoints G ⊆ K := twins_support hac x y
  have hge : K.card ≤ G.card := by
    have := pair_slack hac hv hl hy
    unfold K G
    omega
  have hcount := card_le_card hsub
  have hne : G.Nonempty := card_pos.mp ((card_pos.mpr (common_nonempty hl hy)).trans_le hge)
  have hgap : NoGap 1 G := by
    intro S μ h
    have := card_pos.mpr h.1
    have := h.2.1
    omega
  obtain ⟨s,Q,hs,hq,he⟩ := (noGap_shadow (by decide) hne hac' hvc hl' hgap).2.mp
    (by rw [singletons];omega)
  have heq : K = Q := by
    have hQ : usedPoints G ⊆ Q := by
      intro i hi
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      rw [he] at ha
      exact (mem_powersetCard.mp ha).1 hiA
    have hK : K = usedPoints G := (eq_of_subset_of_card_le hsub (hge.trans hle)).symm
    have hcG : G.card = Q.card := by
      rw [he,card_powersetCard,hq]
      have hc := Nat.choose_symm (show 1 ≤ s+1 by omega)
      rw [show s+1-1 = s by omega,Nat.choose_one_right] at hc
      exact hc
    exact hK.trans (eq_of_subset_of_card_le hQ (by omega))
  exact ⟨s,hs,by change K.card = _;rw [heq,hq],by change G = K.powersetCard s;rw [heq,he]⟩

def Complete (F : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, j ≠ i → j ∈ nbr i F

theorem common_complete [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hbad : (shadow 2 F).card ≤ F.card) (hy : y ∈ nbr x F) :
    Complete F (common x y F) := by
  obtain ⟨s,hs,hk,he⟩ := twins_exact hac hv hl hbad hy
  intro i hi j hj hne
  have hsub : ({i,j} : Finset α) ⊆ common x y F :=
    insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have hle : ({i,j} : Finset α).card ≤ s := card_le_two.trans hs
  obtain ⟨A,hA,hAK,hAc⟩ := exists_subsuperset_card_eq hsub hle (by omega)
  have ha : A ∈ twins x y F := he.symm ▸ mem_powersetCard.mpr ⟨hAK,hAc⟩
  obtain ⟨_,_,hx,_⟩ := twins_lift hac ha
  exact mem_nbr.mpr ⟨hne,_,hx,mem_insert_of_mem (hA (mem_insert_self _ _)),
    mem_insert_of_mem (hA (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem Complete.adjoin (h : Complete F C) (hx : ∀ i ∈ C, i ≠ x → i ∈ nbr x F) :
    Complete F (insert x C) := by
  intro i hi j hj hn
  rcases mem_insert.mp hi with rfl | hi'
  · exact hx j ((mem_insert.mp hj).resolve_left hn) hn
  rcases mem_insert.mp hj with rfl | hj'
  · exact nbr_symm.mp (hx i hi' hn.symm)
  · exact h i hi' j hj' hn

theorem common_full [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hbad : (shadow 2 F).card ≤ F.card) (hy : y ∈ nbr x F) :
    Complete F (insert x (insert y (common x y F))) := by
  apply ((common_complete hac hv hl hbad hy).adjoin (x := y)
    (fun _ hi _ => (mem_inter.mp hi).2)).adjoin
  intro i hi _
  rcases mem_insert.mp hi with rfl | hi'
  · exact hy
  · exact (mem_inter.mp hi').1

theorem common_inside (h : Complete F C) (hx : x ∈ C) (hy : y ∈ C) :
    C ⊆ insert x (insert y (common x y F)) := by
  intro i hi
  by_cases hix : i = x
  · exact mem_insert.mpr (Or.inl hix)
  by_cases hiy : i = y
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hiy))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr
    ⟨h _ hx i hi hix,h _ hy i hi hiy⟩))

end VCShadow.Sections
#print axioms VCShadow.Sections.twins_exact
