import ExchangePetals

/-!
# Simultaneous variation and a three-coordinate shattering test

The set varied by a family consists of the points that are present in
some row and absent in another. Projection onto that set is injective.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G H J : Finset (Finset α)}
    {U : Finset α} {i c z w v : α} {s : ℕ}

def varying (F : Finset (Finset α)) :=
  (usedPoints F).filter fun i => ∃ A ∈ F, i ∉ A

theorem varying_iff :
    i ∈ varying F ↔ (∃ A ∈ F, i ∈ A) ∧ ∃ B ∈ F, i ∉ B := by
  rw [varying,mem_filter,mem_used]

theorem varying_count (hv : F.vcDim ≤ 1) : F.card ≤ 1 + (varying F).card := by
  have hinj : Set.InjOn (fun A => A ∩ varying F) F := by
    intro A ha B hb he
    change A ∩ varying F = B ∩ varying F at he
    ext i
    constructor
    · intro hia
      by_contra hn
      have hi := varying_iff.mpr ⟨⟨A,ha,hia⟩,B,hb,hn⟩
      exact hn (mem_inter.mp (show i ∈ B ∩ varying F from he ▸ mem_inter.mpr ⟨hia,hi⟩)).1
    · intro hib
      by_contra hn
      have hi := varying_iff.mpr ⟨⟨B,hb,hib⟩,A,ha,hn⟩
      exact hn (mem_inter.mp (show i ∈ A ∩ varying F from he.symm ▸ mem_inter.mpr ⟨hib,hi⟩)).1
  have h := Columns.trace_count hv (varying F)
  rwa [card_image_of_injOn hinj] at h

theorem simultaneous (hg : G.vcDim ≤ 1) (hh : H.vcDim ≤ 1) (hj : J.vcDim ≤ 1)
    (hgs : usedPoints G ⊆ U) (hhs : usedPoints H ⊆ U) (hjs : usedPoints J ⊆ U)
    (h1 : U.card ≤ H.card+s) (h2 : U.card ≤ J.card+s) (h3 : 2*s+4 ≤ G.card) :
    ∃ i ∈ varying G, i ∈ varying H ∧ i ∈ varying J := by
  have ha := varying_count hg
  have hb := varying_count hh
  have hc := varying_count hj
  have hd := card_sdiff_add_card_eq_card
    (show varying H ⊆ U from (filter_subset _ _).trans hhs)
  have he := card_sdiff_add_card_eq_card
    (show varying J ⊆ U from (filter_subset _ _).trans hjs)
  by_contra hn
  have hs : varying G ⊆ (U \ varying H) ∪ (U \ varying J) := by
    intro i hi
    have hiu := hgs (mem_filter.mp hi).1
    by_cases hh' : i ∈ varying H
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hiu,fun hj' => hn ⟨i,hi,hh',hj'⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hiu,hh'⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

theorem varying_value (hi : i ∈ varying F) (p : Prop) :
    ∃ A ∈ F, (i ∈ A ↔ p) := by
  obtain ⟨⟨A,ha,hi'⟩,B,hb,hn⟩ := varying_iff.mp hi
  by_cases h : p
  · exact ⟨A,ha,iff_of_true hi' h⟩
  · exact ⟨B,hb,iff_of_false hn h⟩

theorem swap_forbidden (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hG : G ⊆ twins z w F) (hc : ∀ A ∈ G, c ∈ A)
    (hi : i ∈ varying G) (h2 : i ∈ varying (twins c z F))
    (h3 : ∀ p : Prop, ∃ A ∈ F, c ∉ A ∧ z ∉ A ∧ (i ∈ A ↔ p)) : False := by
  have top (p q : Prop) : ∃ A ∈ F, c ∈ A ∧ (z ∈ A ↔ p) ∧ (i ∈ A ↔ q) := by
    obtain ⟨B,hb,hbi⟩ := varying_value hi q
    obtain ⟨hz,hw,hz',hw',hzw⟩ := (twins_iff hac).mp (hG hb)
    have hni : i ≠ z ∧ i ≠ w := by
      obtain ⟨⟨R,hr,hiR⟩,_⟩ := varying_iff.mp hi
      obtain ⟨h1,h2,_,_⟩ := twins_lift hac (hG hr)
      exact ⟨fun he => h1 (he ▸ hiR),fun he => h2 (he ▸ hiR)⟩
    by_cases hp : p
    · exact ⟨_,hz',mem_insert_of_mem (hc _ hb),iff_of_true (mem_insert_self _ _) hp,
        by simpa only [mem_insert,hni.1,false_or] using hbi⟩
    · exact ⟨_,hw',mem_insert_of_mem (hc _ hb),iff_of_false (by simp [hz,hzw]) hp,
        by simpa only [mem_insert,hni.2,false_or] using hbi⟩
  have hbot (p : Prop) : ∃ A ∈ F, c ∉ A ∧ z ∈ A ∧ (i ∈ A ↔ p) := by
    obtain ⟨B,hb,hbi⟩ := varying_value h2 p
    obtain ⟨hcn,_,_,hz',hne⟩ := (twins_iff hac).mp hb
    obtain ⟨⟨R,hr,hiR⟩,_⟩ := varying_iff.mp h2
    have hn : i ≠ z := fun he => (twins_lift hac hr).2.1 (he ▸ hiR)
    exact ⟨_,hz',by simp [hcn,hne],mem_insert_self _ _,
      by simpa only [mem_insert,hn,false_or] using hbi⟩
  have hp (p q r : Prop) : ∃ A ∈ F, (c ∈ A ↔ p) ∧ (z ∈ A ↔ q) ∧ (i ∈ A ↔ r) := by
    by_cases h : p
    · obtain ⟨A,hA,hc',hz,hi'⟩ := top q r
      exact ⟨A,hA,iff_of_true hc' h,hz,hi'⟩
    by_cases hq : q
    · obtain ⟨A,hA,hc',hz,hi'⟩ := hbot r
      exact ⟨A,hA,iff_of_false hc' h,iff_of_true hz hq,hi'⟩
    obtain ⟨A,hA,hc',hz,hi'⟩ := h3 r
    exact ⟨A,hA,iff_of_false hc' h,iff_of_false hz hq,hi'⟩
  have hn : c ≠ z ∧ c ≠ i ∧ z ≠ i := by
    obtain ⟨A,_,hc',hz,hi'⟩ := hp True False False
    obtain ⟨B,_,_,hz',hi''⟩ := hp False True False
    exact ⟨fun he => hz.mp (he ▸ hc'.mpr trivial),
      fun he => hi'.mp (he ▸ hc'.mpr trivial),fun he => hi''.mp (he ▸ hz'.mpr trivial)⟩
  have hsh : F.Shatters {c,z,i} := by
    intro P hp'
    obtain ⟨A,hA,hc',hz,hi'⟩ := hp (c ∈ P) (z ∈ P) (i ∈ P)
    refine ⟨A,hA,Subset.antisymm ?_ ?_⟩
    · intro j hj
      obtain ⟨hj',hja⟩ := mem_inter.mp hj
      simp only [mem_insert,mem_singleton] at hj'
      rcases hj' with rfl|rfl|rfl
      · exact hc'.mp hja
      · exact hz.mp hja
      · exact hi'.mp hja
    · intro j hj
      have hj' := hp' hj
      refine mem_inter.mpr ⟨hj',?_⟩
      simp only [mem_insert,mem_singleton] at hj'
      rcases hj' with rfl|rfl|rfl
      · exact hc'.mpr hj
      · exact hz.mpr hj
      · exact hi'.mpr hj
  have := hsh.card_le_vcDim.trans hv
  rw [card_insert_of_notMem (show c ∉ ({z,i} : Finset α) by simp [hn.1,hn.2.1]),
    card_pair hn.2.2] at this
  omega

end VCShadow.Sections
