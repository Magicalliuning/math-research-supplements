import SmallSections

/-! Shattered pairs of a dense graph on four points. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F H G : Finset (Finset α)}
    {Q E : Finset α} {u v : α}

theorem dense_single (hs : F ⊆ Q.powersetCard 2) (hn : Q.card = 4)
    (hf : 5 ≤ F.card) (he : E ∈ F) (hu : u ∈ E) : ∃ B ∈ F, E ∩ B = {u} := by
  obtain ⟨heq,hc⟩ := mem_powersetCard.mp (hs he)
  have hsub : (Q \ E).image (fun i => ({u,i} : Finset α)) ⊆ Q.powersetCard 2 := by
    intro S hS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    obtain ⟨hiq,hin⟩ := mem_sdiff.mp hi
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨heq hu,singleton_subset_iff.mpr hiq⟩,
      card_pair (fun e => hin (e ▸ hu))⟩
  by_contra! h
  have hmiss : (Q \ E).image (fun i => ({u,i} : Finset α)) ⊆ Q.powersetCard 2 \ F := by
    intro S hS
    refine mem_sdiff.mpr ⟨hsub hS,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    intro hS
    apply h _ hS
    ext j
    simp only [mem_inter,mem_insert,mem_singleton]
    have := (mem_sdiff.mp hi).2
    grind
  have hi : Set.InjOn (fun i => ({u,i} : Finset α)) (Q \ E : Finset α) := by
    intro i hi j _ hij
    change ({u,i} : Finset α) = {u,j} at hij
    have hm : i ∈ ({u,j} : Finset α) := hij ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hu))
  have hh := card_le_card hmiss
  rw [card_image_of_injOn hi,card_sdiff_of_subset heq,hn,hc] at hh
  have := card_sdiff_add_card_eq_card hs
  rw [card_powersetCard,hn,show Nat.choose 4 2 = 6 by decide] at this
  omega

theorem dense_shatters (hs : F ⊆ Q.powersetCard 2) (hn : Q.card = 4)
    (hf : 5 ≤ F.card) (he : E ∈ F) (hc : Q \ E ∈ F) : F.Shatters E := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨_,hc,by ext i;simp⟩
  have hsize := (mem_powersetCard.mp (hs he)).2
  have := card_pos.mpr hne
  by_cases h : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact dense_single hs hn hf he (singleton_subset_iff.mp hS)
  have heq := eq_of_subset_of_card_le hS (by omega)
  exact ⟨_,he,(inter_self _).trans heq.symm⟩

theorem dense_penalty (hs : F ⊆ Q.powersetCard 2) (hn : Q.card = 4)
    (hf : 5 ≤ F.card) (h1 : F ⊆ H) (h2 : G ⊆ H)
    (h4 : ∀ E ∈ G, ¬ F.Shatters E) :
    G.card + 2*F.card ≤ H.card + 6 := by
  let P := G ∩ F
  let f := fun E : Finset α => Q \ E
  have hh : P.image f ⊆ Q.powersetCard 2 \ F := by
    intro S hS
    obtain ⟨E,he,rfl⟩ := mem_image.mp hS
    obtain ⟨hg,he⟩ := mem_inter.mp he
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp (hs he)
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by
      unfold f;rw [card_sdiff_of_subset hsub,hn,hc]⟩,
      fun h => h4 E hg (dense_shatters hs hn hf he h)⟩
  have hi : Set.InjOn f P := by
    intro A ha B hb he
    have ha' := (mem_powersetCard.mp (hs (mem_inter.mp ha).2)).1
    have hb' := (mem_powersetCard.mp (hs (mem_inter.mp hb).2)).1
    ext i
    have h := Finset.ext_iff.mp he i
    simp only [f,mem_sdiff] at h
    have := @ha' i
    have := @hb' i
    tauto
  have hle := card_le_card hh
  rw [card_image_of_injOn hi] at hle
  have hcnt := card_sdiff_add_card_eq_card hs
  rw [card_powersetCard,hn,show Nat.choose 4 2 = 6 by decide] at hcnt
  have := card_union_add_card_inter G F
  have := card_le_card (union_subset h2 h1)
  unfold P at hle
  omega

def shatteredPairs (F : Finset (Finset α)) := F.shatterer.filter (fun S => S.card = 2)

theorem project_pair_budget [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hu : usedPoints (project v F) ⊆ Q) (hq : Q.card = 4) (hf : 6 ≤ F.card) :
    F.card ≤ 4 + (shatteredPairs (project v F)).card := by
  let P := project v F
  have he : P.card = F.card := ac_project hac v
  have hvc : P.vcDim ≤ 2 := project_vc hv v
  have hlt : P.card < P.shatterer.card := by
    refine lt_of_le_of_ne (card_le_card_shatterer _) ?_
    intro hh
    have h := singleton_bound (cube_chain hh (no_long_chain hac v))
    have := card_le_card hu
    change (usedPoints P).card ≤ Q.card at this
    omega
  have hsub : P.shatterer ⊆ insert ∅ (Q.image (fun i => ({i} : Finset α))) ∪ shatteredPairs P := by
    intro S hS
    have hsh := mem_shatterer.mp hS
    have hc := hsh.card_le_vcDim.trans hvc
    by_cases hh : S.card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨hS,hh⟩)
    apply mem_union_left
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact mem_insert_self _ _
    have := card_pos.mpr hn
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    obtain ⟨A,ha,hA⟩ := hsh.exists_superset
    exact mem_insert_of_mem (mem_image_of_mem _ (hu (in_used ha (singleton_subset_iff.mp hA))))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have := (card_insert_le (∅ : Finset α) (Q.image (fun i => ({i} : Finset α)))).trans
    (Nat.add_le_add_right card_image_le 1)
  change F.card ≤ 4 + (shatteredPairs P).card
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.dense_penalty
