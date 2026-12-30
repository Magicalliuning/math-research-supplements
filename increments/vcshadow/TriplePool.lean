import AlwaysTwoHoles

/-! Third points of a pair of maximum codegree in a tight VC-three failure. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y v i j : α}
    {A T U : Finset α}

noncomputable def thirds (F : Finset (Finset α)) (x y : α) :=
  rest x y F \ missingLink F x y

theorem mem_thirds :
    v ∈ thirds F x y ↔ v ≠ x ∧ v ≠ y ∧ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ v ∈ A := by
  rw [thirds,mem_sdiff,pair_rest_iff,in_missing,Hole]
  constructor
  · rintro ⟨⟨h,h1,h2⟩,hn⟩
    exact ⟨h1,h2,by_contradiction (fun hh => hn ⟨h,h1,h2,hh⟩)⟩
  · rintro ⟨h1,h2,A,ha,hx,hy,hv⟩
    exact ⟨⟨in_used ha hv,h1,h2⟩,fun h => h.2.2.2 ⟨A,ha,hx,hy,hv⟩⟩

theorem thirds_card (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hne : x ≠ y) :
    (thirds F x y).card + (missingLink F x y).card + 2 = (usedPoints F).card := by
  have hs : missingLink F x y ⊆ rest x y F := by
    intro i hi
    obtain ⟨h,h1,h2,_⟩ := in_missing.mp hi
    exact pair_rest_iff.mpr ⟨h,h1,h2⟩
  rw [thirds,card_sdiff_add_card_eq_card hs]
  exact rest_count hx hy hne

theorem repeat_triple (ht : Tight 3 F) (hl : Large 3 F)
    (ha : A ∈ F) (hxy : x ≠ y) (hx : x ∈ A) (hy : y ∈ A)
    (hv : v ∈ A) (hvx : v ≠ x) (hvy : v ≠ y) :
    ∃ B ∈ F, B ≠ A ∧ x ∈ B ∧ y ∈ B ∧ v ∈ B := by
  have hsh : ({x,y,v} : Finset α) ∈ shadow 3 (F.erase A) := by
    rw [ht.erase_shadow (by decide) hl ha]
    exact mem_shadow.mpr ⟨by
      rw [card_insert_of_notMem (show x ∉ ({y,v} : Finset α) by simp [hxy,hvx.symm]),
        card_pair hvy.symm],A,ha,insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr
        ⟨hy,singleton_subset_iff.mpr hv⟩⟩⟩
  obtain ⟨_,B,hb,hs⟩ := mem_shadow.mp hsh
  simp only [insert_subset_iff,singleton_subset_iff] at hs
  exact ⟨B,(mem_erase.mp hb).2,(mem_erase.mp hb).1,hs⟩

def extraPairs (F : Finset (Finset α)) (x y : α) (U : Finset α) :=
  twins x y (shadow 3 F) \ U.powersetCard 2

theorem third_extra (hxy : x ≠ y) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hv : v ∈ A) (hvx : v ≠ x) (hvy : v ≠ y) (hvU : v ∉ U)
    (hi : i ∈ A) (hix : i ≠ x) (hiy : i ≠ y) (hiv : i ≠ v) :
    ({v,i} : Finset α) ∈ extraPairs F x y U :=
  mem_sdiff.mpr ⟨edge_after hxy ha hx hy hv hvx hvy hi hix hiy hiv,
    fun hh => hvU ((mem_powersetCard.mp hh).1 (mem_insert_self _ _))⟩

structure TwoHole (F : Finset (Finset α)) (x y : α) : Prop where
  fails : Failure3 F
  tight : Tight 3 F
  left : x ∈ usedPoints F
  right : y ∈ usedPoints F
  ne : x ≠ y
  misses : (missingLink F x y).card = 2

theorem TwoHole.count (h : TwoHole F x y) :
    (thirds F x y).card + 4 = (usedPoints F).card := by
  have := thirds_card h.left h.right h.ne
  have := h.misses
  omega

theorem TwoHole.extra (h : TwoHole F x y) (hv : v ∈ thirds F x y) (hvU : v ∉ U) :
    ∃ A ∈ F, ∃ i ∈ thirds F x y, ∃ j ∈ thirds F x y, i ≠ v ∧ j ≠ v ∧ i ≠ j ∧
      x ∈ A ∧ y ∈ A ∧ v ∈ A ∧ i ∈ A ∧ j ∉ A ∧
      ({v,i} : Finset α) ∈ extraPairs F x y U ∧ ({v,j} : Finset α) ∈ extraPairs F x y U := by
  obtain ⟨hvx,hvy,A,ha,hx,hy,hvA⟩ := mem_thirds.mp hv
  obtain ⟨B,hb,hne,hxB,hyB,hvB⟩ :=
    repeat_triple h.tight h.fails.large ha h.ne hx hy hvA hvx hvy
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ B from
    fun hh => hne (h.fails.ac A ha B hb hh).symm)
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from
    fun hh => hne (h.fails.ac B hb A ha hh))
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  have hix : i ≠ x := fun e => hib (e.symm ▸ hxB)
  have hiy : i ≠ y := fun e => hib (e.symm ▸ hyB)
  have hiv : i ≠ v := fun e => hib (e.symm ▸ hvB)
  have hjx : j ≠ x := fun e => hja (e.symm ▸ hx)
  have hjy : j ≠ y := fun e => hja (e.symm ▸ hy)
  have hjv : j ≠ v := fun e => hja (e.symm ▸ hvA)
  exact ⟨A,ha,i,mem_thirds.mpr ⟨hix,hiy,A,ha,hx,hy,hia⟩,
    j,mem_thirds.mpr ⟨hjx,hjy,B,hb,hxB,hyB,hjb⟩,hiv,hjv,
    fun e => hja (e ▸ hia),hx,hy,hvA,hia,hja,
    third_extra h.ne ha hx hy hvA hvx hvy hvU hia hix hiy hiv,
    third_extra h.ne hb hxB hyB hvB hvx hvy hvU hjb hjx hjy hjv⟩

theorem same_edge (hiv : i ≠ v) : ({v,i} : Finset α) = {v,j} → i = j := by
  intro he
  have hm : i ∈ ({v,j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self i)
  exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hiv)

theorem TwoHole.extra_count (h : TwoHole F x y) (hv : v ∈ thirds F x y) (hvU : v ∉ U) :
    2 ≤ ((extraPairs F x y U).filter (fun E => v ∈ E)).card := by
  obtain ⟨_,_,i,_,j,_,hiv,_,hij,_,_,_,_,_,h1,h2⟩ := h.extra hv hvU
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨h1,mem_insert_self _ _⟩,
    _,mem_filter.mpr ⟨h2,mem_insert_self _ _⟩,fun e => hij (same_edge hiv e)⟩

variable [Fintype α]

theorem TwoHole.many (h : TwoHole F x y) : 6 ≤ (thirds F x y).card := by
  have := h.count
  have := h.fails.support_ge_ten
  omega

theorem TwoHole.maximum (h : TwoHole F x y) (hi : i ∈ usedPoints F) (hj : j ∈ usedPoints F)
    (hne : i ≠ j) : (thirds F i j).card ≤ (thirds F x y).card := by
  have := h.count
  have := thirds_card hi hj hne
  have := tight_all_pairs_miss_two h.tight h.fails hi hj hne
  omega

theorem TwoHole.swap_bound (h : TwoHole F x y) :
    (twins x y F).Nonempty ∧
    (twins x y (shadow 3 F)).card ≤ (twins x y F).card+2 := by
  let K := twins x y (shadow 3 F)
  have hk : 3 < K.card := by
    by_contra! hn
    have hsum : 2*(thirds F x y).card ≤ K.card*2 := by
      have hle (v : α) (hv : v ∈ thirds F x y) :
          2 ≤ (K.filter fun E => v ∈ E).card := by
        have h2 := h.extra_count hv (show v ∉ (∅ : Finset α) by simp)
        exact h2.trans (card_le_card (filter_subset_filter _ sdiff_subset))
      have h1 := sum_le_sum hle
      have hh : (∑ i ∈ thirds F x y, (K.filter (fun E => i ∈ E)).card) =
          ∑ E ∈ K, ((thirds F x y).filter fun v => v ∈ E).card := by
        simp_rw [card_filter]; exact sum_comm
      rw [sum_const,smul_eq_mul,mul_comm,hh] at h1
      refine h1.trans ?_
      have h2 : (∑ E ∈ K, ((thirds F x y).filter fun v => v ∈ E).card) ≤
          ∑ _E ∈ K, 2 := by
        refine sum_le_sum fun E he => ?_
        obtain ⟨hx,_,hE,_⟩ := twins_lift (shadow_ac _ _) he
        have hc := (mem_shadow.mp hE).1
        rw [card_insert_of_notMem hx] at hc
        rw [filter_mem_eq_inter]
        exact (card_le_card inter_subset_right).trans (by omega)
      simpa using h2
    have := h.many
    omega
  have hu := allowance_three (F := F) h.ne
  have hm := h.misses
  have := cut_identity h.fails.ac x y
  have := cut_identity (shadow_ac 3 F) x y
  have := h.fails.bad
  have hne : (twins x y F).Nonempty := by
    have := cut_allowance (by decide : 2 ≤ 3) h.fails.ac h.fails.vc h.fails.large x y
    unfold K at hk
    exact card_pos.mp (by omega)
  have := strict_allowance (by decide : 3 ≤ 3) h.fails.ac h.fails.vc h.fails.large hne
  exact ⟨hne,by omega⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.TwoHole.extra
#print axioms VCShadow.Sections.TwoHole.swap_bound
