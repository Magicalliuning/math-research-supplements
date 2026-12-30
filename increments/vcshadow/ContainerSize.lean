import NearSize

/-! A graph containing the pair shadow can be used instead of that shadow. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {K F : Finset (Finset α)} {U : Finset α}
  {a z : α} {m : ℕ}

def absentNbr (K : Finset (Finset α)) (U : Finset α) (a : α) :=
  U.filter fun i => i ≠ a ∧ ({a,i} : Finset α) ∉ K

theorem misses_identity (F : Finset (Finset α)) (U : Finset α) (a : α) :
    misses F U a = absentNbr (shadow 2 F) U a := by
  ext i
  simp only [mem_misses,absentNbr,mem_filter,pair_iff]

theorem incident_cost (h : (absentNbr K U a).card ≤ m) :
    U.card ≤ m + 1 + (K.filter (fun T => a ∈ T)).card := by
  let L := U \ insert a (absentNbr K U a)
  have hs : L.image (fun i => ({a,i} : Finset α)) ⊆ K.filter (fun T => a ∈ T) := by
    intro S hS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    obtain ⟨hiu,hn⟩ := mem_sdiff.mp hi
    refine mem_filter.mpr ⟨?_,mem_insert_self _ _⟩
    by_contra hh
    exact hn (mem_insert_of_mem (mem_filter.mpr ⟨hiu,fun e => hn (mem_insert.mpr (Or.inl e)),hh⟩))
  have hi : Set.InjOn (fun i => ({a,i} : Finset α)) L := by
    intro i hi j _ he
    change ({a,i} : Finset α) = {a,j} at he
    have hm : i ∈ ({a,j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left fun e =>
      (mem_sdiff.mp hi).2 (mem_insert.mpr (Or.inl e)))
  have hle := card_le_card hs
  rw [card_image_of_injOn hi] at hle
  have he : L.card + (U ∩ insert a (absentNbr K U a)).card = U.card :=
    card_sdiff_add_card_inter _ _
  have h1 := (card_le_card (show U ∩ insert a (absentNbr K U a) ⊆
    insert a (absentNbr K U a) from inter_subset_right)).trans (card_insert_le _ _)
  omega

theorem near_container [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hs : shadow 2 F ⊆ K) (hku : ∀ T ∈ K, T ⊆ U) (hz : z ∈ U)
    (hgap : K.card ≤ F.card+1)
    (hm : ∀ a ∈ U, (absentNbr K U a).card ≤ m)
    (hn : ∀ a ∈ U, a ≠ z → (absentNbr K U a).Nonempty) :
    U.card ≤ 2*(m*m)+3 := by
  by_contra! hgt
  have hsq : m ≤ m*m := Nat.le_mul_self _
  have hkc := (incident_cost (hm z hz)).trans
    (Nat.add_le_add_left (card_filter_le _ _) _)
  have hf : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨hle,hiff⟩ := dimension_two_shadow hf hac hv hl
  have hused : usedPoints F ⊆ U := by
    intro i hi
    obtain ⟨A,ha,hia⟩ := mem_used.mp hi
    obtain ⟨T,hT,hs',hc'⟩ := exists_subsuperset_card_eq (n := 2)
      (singleton_subset_iff.mpr hia) (by simp) (by have := hl _ ha; omega)
    exact hku T (hs (mem_shadow.mpr ⟨hc',A,ha,hs'⟩)) (singleton_subset_iff.mp hT)
  have heq : shadow 2 F = K := by
    by_contra hne
    have hlt := card_lt_card (show shadow 2 F ⊂ K from
      ⟨hs,fun hh => hne (Subset.antisymm hs hh)⟩)
    obtain ⟨s,Q,hsc,hq,hF⟩ := hiff.mp (by omega)
    have he : shadow 2 F = Q.powersetCard 2 := by
      rw [hF,layer_shadow hsc.le (by omega)]
    have h1 : (K \ shadow 2 F).card ≤ 1 := by
      have := card_sdiff_add_card_eq_card hs
      omega
    have hfull : U ⊆ Q := by
      intro a ha
      by_contra hn'
      have h2 : K.filter (fun T => a ∈ T) ⊆ K \ shadow 2 F := by
        intro T ht
        obtain ⟨hk,hat⟩ := mem_filter.mp ht
        exact mem_sdiff.mpr ⟨hk,fun hh => hn'
          ((mem_powersetCard.mp (he ▸ hh)).1 hat)⟩
      have h3 := (card_le_card h2).trans h1
      have h4 := incident_cost (hm _ ha)
      omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (U.erase z).card by
      rw [card_erase_of_mem hz];omega)
    obtain ⟨b,hb⟩ := hn _ (mem_erase.mp ha).2 (mem_erase.mp ha).1
    obtain ⟨hbu,hba,hb'⟩ := mem_filter.mp hb
    apply hb'
    apply hs
    rw [he]
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr
      ⟨hfull (mem_erase.mp ha).2,singleton_subset_iff.mpr (hfull hbu)⟩,card_pair hba.symm⟩
  rw [← heq] at hm hn hgap
  exact hgt.not_ge (near_size hac hv hl hgap hused hz
    (fun i hi => by rw [misses_identity]; exact hm i hi)
    (fun i hi hn' => by rw [misses_identity]; exact hn i hi hn'))

end VCShadow.Sections
#print axioms VCShadow.Sections.near_container
