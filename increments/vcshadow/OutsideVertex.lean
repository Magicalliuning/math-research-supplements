import TriplePool

/-!
# At most one third point can be absent from a nearly full exchange graph

If it is absent, every member through all three points is a four-set.
At a maximum-codegree pair, a second use of the three-face with one
endpoint exchanged is then forced entirely inside a specified pool.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y v i j : α}
    {A B U : Finset α}

theorem TwoHole.extra_incident (h : TwoHole F x y) (hv : v ∈ thirds F x y)
    (hvU : v ∉ U) (h2 : (extraPairs F x y U).card ≤ 2) :
    ∀ E ∈ extraPairs F x y U, v ∈ E := by
  have he := eq_of_subset_of_card_le (filter_subset (fun E => v ∈ E) (extraPairs F x y U))
    (h2.trans (h.extra_count hv hvU))
  exact fun E he' => (mem_filter.mp (show E ∈ (extraPairs F x y U).filter (fun E => v ∈ E)
    from he.symm ▸ he')).2

theorem TwoHole.erase_subset (h : TwoHole F x y) (hv : v ∈ thirds F x y)
    (hvU : v ∉ U) (h2 : (extraPairs F x y U).card ≤ 2) :
    (thirds F x y).erase v ⊆ U := by
  obtain ⟨_,_,a,_,b,_,_,_,hab,_,_,_,_,_,hva,hvb⟩ := h.extra hv hvU
  intro i hi
  obtain ⟨hiv,hiW⟩ := mem_erase.mp hi
  by_contra hiU
  have hh := h.extra_incident hiW hiU h2
  have hia := mem_singleton.mp ((mem_insert.mp (hh _ hva)).resolve_left hiv)
  have hib := mem_singleton.mp ((mem_insert.mp (hh _ hvb)).resolve_left hiv)
  exact hab (hia.symm.trans hib)

theorem TwoHole.four_set (h : TwoHole F x y) (hv : v ∈ thirds F x y)
    (hvU : v ∉ U) (h2 : (extraPairs F x y U).card ≤ 2) :
    ∃ i ∈ (thirds F x y).erase v, ({x,y,v,i} : Finset α) ∈ F := by
  obtain ⟨A,ha,i,hi,j,_,hiv,hjv,hij,hx,hy,hvA,hiA,hjA,h1,h2'⟩ := h.extra hv hvU
  have hvx := (mem_thirds.mp hv).1
  have hvy := (mem_thirds.mp hv).2.1
  have hne : ({v,i} : Finset α) ≠ {v,j} := fun e => hij (same_edge hiv e)
  have he : extraPairs F x y U = {{v,i},{v,j}} :=
    (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨h1,singleton_subset_iff.mpr h2'⟩)
      (by rw [card_pair hne];exact h2)).symm
  have hs : A ⊆ {x,y,v,i} := by
    intro w hw
    by_cases hwx : w = x
    · simp [hwx]
    by_cases hwy : w = y
    · simp [hwy]
    by_cases hwv : w = v
    · simp [hwv]
    have hmem := third_extra h.ne ha hx hy hvA hvx hvy hvU hw hwx hwy hwv
    rw [he,mem_insert,mem_singleton] at hmem
    rcases hmem with he' | he'
    · simp [same_edge hwv he']
    exact (hjA (same_edge hwv he' ▸ hw)).elim
  have heq := Subset.antisymm hs (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr
    ⟨hy,insert_subset_iff.mpr ⟨hvA,singleton_subset_iff.mpr hiA⟩⟩⟩)
  exact ⟨i,mem_erase.mpr ⟨hiv,hi⟩,heq ▸ ha⟩

variable [Fintype α]

theorem TwoHole.full_through_left (h : TwoHole F x y) (hi : i ∈ thirds F x y)
    (hlinks : ∀ j ∈ thirds F x y, j ≠ i → ¬ Hole F x i j) :
    thirds F x i = insert y ((thirds F x y).erase i) := by
  obtain ⟨hix,hiy,A,ha,hx,hy,hiA⟩ := mem_thirds.mp hi
  have hsub : insert y ((thirds F x y).erase i) ⊆ thirds F x i := by
    apply insert_subset_iff.mpr
    refine ⟨mem_thirds.mpr ⟨h.ne.symm,hiy.symm,A,ha,hx,hiA,hy⟩,?_⟩
    intro j hj
    obtain ⟨hji,hjW⟩ := mem_erase.mp hj
    exact mem_thirds.mpr ⟨(mem_thirds.mp hjW).1,hji,by_contradiction (hlinks j hjW hji)⟩
  have hny : y ∉ (thirds F x y).erase i :=
    fun hh => (mem_thirds.mp (mem_erase.mp hh).2).2.1 rfl
  exact (eq_of_subset_of_card_le hsub (by
    rw [card_insert_of_notMem hny,card_erase_add_one hi]
    exact h.maximum h.left (in_used ha hiA) hix.symm)).symm

theorem TwoHole.second_use (h : TwoHole F x y) (hv : v ∈ thirds F x y)
    (hvU : v ∉ U) (h2 : (extraPairs F x y U).card ≤ 2)
    (hcl : U.powersetCard 2 ⊆ twins x y (shadow 3 F)) :
    ∃ i ∈ U, ({x,y,v,i} : Finset α) ∈ F ∧
      ∃ B ∈ F, x ∈ B ∧ y ∉ B ∧ v ∈ B ∧ i ∈ B ∧ B ⊆ insert x (insert v U) := by
  obtain ⟨i,hi,ha⟩ := h.four_set hv hvU h2
  obtain ⟨hiv,hiW⟩ := mem_erase.mp hi
  obtain ⟨hix,hiy,_⟩ := mem_thirds.mp hiW
  obtain ⟨hvx,_,_⟩ := mem_thirds.mp hv
  have hs := h.erase_subset hv hvU h2
  have hiU := hs hi
  have hlink : thirds F x i = insert y ((thirds F x y).erase i) := by
    apply h.full_through_left hiW
    intro j hj hji
    by_cases hjv : j = v
    · exact fun hno => hno ⟨_,ha,mem_insert_self _ _,by simp,by simp [hjv]⟩
    have hij := hcl (mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hiU,singleton_subset_iff.mpr (hs (mem_erase.mpr ⟨hjv,hj⟩))⟩,
        card_pair hji.symm⟩)
    exact ((swap_pair_iff h.ne hix hiy (mem_thirds.mp hj).1
      (mem_thirds.mp hj).2.1 hji.symm).mp hij).1
  obtain ⟨B,hb,hne,hxB,hiB,hvB⟩ := repeat_triple h.tight h.fails.large ha hix.symm
    (mem_insert_self _ _) (by simp) (by simp) hvx hiv.symm
  have hny : y ∉ B := fun hyB => hne (h.fails.ac _ ha _ hb
    (insert_subset_iff.mpr ⟨hxB,insert_subset_iff.mpr ⟨hyB,insert_subset_iff.mpr
      ⟨hvB,singleton_subset_iff.mpr hiB⟩⟩⟩)).symm
  refine ⟨i,hiU,ha,B,hb,hxB,hny,hvB,hiB,?_⟩
  intro j hj
  by_cases hjx : j = x
  · exact mem_insert.mpr (Or.inl hjx)
  apply mem_insert_of_mem
  by_cases hjv : j = v
  · exact mem_insert.mpr (Or.inl hjv)
  apply mem_insert_of_mem
  by_cases hji : j = i
  · exact hji.symm ▸ hiU
  have hh := mem_thirds.mpr ⟨hjx,hji,B,hb,hxB,hiB,hj⟩
  rw [hlink] at hh
  exact hs (mem_erase.mpr ⟨hjv,(mem_erase.mp
    ((mem_insert.mp hh).resolve_left (fun e => hny (e ▸ hj)))).2⟩)

end VCShadow.Sections
#print axioms VCShadow.Sections.TwoHole.second_use
