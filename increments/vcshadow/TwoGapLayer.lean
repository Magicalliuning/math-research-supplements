import OutsideVertex

/-!
# A crossed trace constraint in all dimensions

A complete exchange layer forces every two members on opposite sides
of an endpoint to cover a full layer member between them.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y v : α}
    {U A B : Finset α} {r k : ℕ}

theorem layer_points (hk : k < r) (hu : U.card = r+k) : usedPoints (U.powersetCard r) = U := by
  ext i
  constructor
  · intro hi
    obtain ⟨S,hs,hiS⟩ := mem_used.mp hi
    exact (mem_powersetCard.mp hs).1 hiS
  · intro hi
    obtain ⟨S,hS,hSU,hc⟩ := exists_subsuperset_card_eq (n := r)
      (singleton_subset_iff.mpr hi) (by rw [card_singleton];omega) (by omega)
    exact in_used (mem_powersetCard.mpr ⟨hSU,hc⟩) (singleton_subset_iff.mp hS)

theorem swap_endpoints_outside (hac : IsAC F) (hk : k < r) (hu : U.card = r+k)
    (hd : U.powersetCard r ⊆ twins x y F) : x ∉ U ∧ y ∉ U := by
  have ho (i : α) (hi : i ∈ U) : i ≠ x ∧ i ≠ y := by
    obtain ⟨S,hs,hiS⟩ := mem_used.mp (show i ∈ usedPoints (U.powersetCard r) by
      rw [layer_points hk hu];exact hi)
    obtain ⟨hx,hy,_⟩ := twins_lift hac (hd hs)
    exact ⟨fun e => hx (e ▸ hiS),fun e => hy (e ▸ hiS)⟩
  exact ⟨fun h => (ho x h).1 rfl,fun h => (ho y h).2 rfl⟩

theorem swap_cover (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hk : k < r) (hu : U.card = r+k)
    (hd : U.powersetCard r ⊆ twins x y F)
    (ha : A ∈ F) (hb : B ∈ F) (hya : y ∈ A) (hyb : y ∉ B) :
    r ≤ (U ∩ (A ∪ B)).card := by
  by_contra! hlt
  have := card_sdiff_add_card_inter U (A ∪ B)
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (show k+1 ≤ (U \ (A ∪ B)).card by omega)
  have htU := ht.trans sdiff_subset
  obtain ⟨hx,hy⟩ := swap_endpoints_outside hac hk hu hd
  have hyt : y ∉ T := fun hh => hy (htU hh)
  have hxt : x ∉ T := fun hh => hx (htU hh)
  have hsh : F.Shatters (insert y T) := by
    intro S hS
    have hsmall := subset_insert_iff.mp hS
    rcases (S.erase y).eq_empty_or_nonempty with he | hne
    · have hdis : T ∩ (A ∪ B) = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (ht h1)).2 h2)
      have hA : T ∩ A = ∅ := subset_empty.mp (hdis ▸ inter_subset_inter
        (Subset.rfl : T ⊆ T) (subset_union_left (s₁ := A) (s₂ := B)))
      have hB : T ∩ B = ∅ := subset_empty.mp (hdis ▸ inter_subset_inter
        (Subset.rfl : T ⊆ T) (subset_union_right (s₁ := A) (s₂ := B)))
      by_cases hyS : y ∈ S
      · exact ⟨A,ha,by rw [insert_inter_of_mem hya,hA,← he,insert_erase hyS]⟩
      exact ⟨B,hb,by rw [insert_inter_of_notMem hyb,hB,← he,erase_eq_self.mpr hyS]⟩
    obtain ⟨R,hr,he⟩ := layer_nonempty_trace hk hu htU htc hsmall hne
    obtain ⟨_,hny,hX,hY,hxy⟩ := (twins_iff hac).mp (hd hr)
    by_cases hyS : y ∈ S
    · exact ⟨_,hY,by rw [← insert_inter_distrib,he,insert_erase hyS]⟩
    exact ⟨_,hX,by rw [insert_inter_of_notMem (show y ∉ insert x R by simp [hxy.symm,hny]),
      inter_insert_of_notMem hxt,he,erase_eq_self.mpr hyS]⟩
  have hh := hsh.card_le_vcDim.trans hv
  rw [card_insert_of_notMem hyt,htc] at hh
  omega

theorem TwoHole.layer_covers_thirds [Fintype α] (h : TwoHole F x y)
    (hl : 2 < r) (hu : U.card = r+2) (hd : twins x y F = U.powersetCard r) :
    thirds F x y ⊆ U := by
  have hs : U.powersetCard 2 = shadow 2 (twins x y F) := by
    rw [hd,layer_shadow hl.le (by omega)]
  have hcl : U.powersetCard 2 ⊆ twins x y (shadow 3 F) :=
    hs.subset.trans (shadow_twins h.fails.ac x y)
  have heq := layer_eq_card (d := 2) (F := twins x y F) ⟨r,U,hl,hu,hd⟩
  have h2 : (extraPairs F x y U).card ≤ 2 := by
    have hc := card_sdiff_add_card_eq_card hcl
    rw [← hs] at heq
    have := h.swap_bound.2
    unfold extraPairs
    omega
  intro v hv
  by_contra hvU
  obtain ⟨i,hi,ha,B,hb,hxB,hyB,hvB,hiB,_⟩ := h.second_use hv hvU h2 hcl
  obtain ⟨hx,hy⟩ := swap_endpoints_outside h.fails.ac hl hu hd.symm.subset
  have hle := swap_cover h.fails.ac h.fails.vc hl hu hd.symm.subset ha hb (by simp) hyB
  have hsub : U ∩ (({x,y,v,i} : Finset α) ∪ B) ⊆ B := by
    intro j hj
    obtain ⟨hjU,hj⟩ := mem_inter.mp hj
    rcases mem_union.mp hj with h1 | h1
    · simp only [mem_insert,mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact (hx hjU).elim
      · exact (hy hjU).elim
      · exact hvB
      · exact hiB
    exact h1
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hle
  have hsU := hS.trans inter_subset_left
  have hmem : S ∈ twins x y F := by rw [hd];exact mem_powersetCard.mpr ⟨hsU,hc⟩
  have hX := (twins_lift h.fails.ac hmem).2.2.1
  have he := h.fails.ac _ hX _ hb (insert_subset_iff.mpr ⟨hxB,hS.trans hsub⟩)
  have hvx := (mem_thirds.mp hv).1
  exact hvU (hsU ((mem_insert.mp (he.symm ▸ hvB)).resolve_left hvx))

end VCShadow.Sections
#print axioms VCShadow.Sections.swap_cover
#print axioms VCShadow.Sections.TwoHole.layer_covers_thirds
