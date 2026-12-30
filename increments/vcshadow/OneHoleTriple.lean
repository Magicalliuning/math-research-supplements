import OneHoleRigidity

/-!
# Forced single-hole triangles and exclusion of `z ∈ U` with one outside point

Suppose `F` is a `Failure3` family with `missingLink F x y = {z}`,
`D := twins x y F = U.powersetCard r` (`3 ≤ r`, `U.card = r + 2`),
`u0 ∈ U`, `w ∉ U`, `w ≠ z`, `w ≠ x`, `w ≠ y`, and `A0 := {x, y, u0, w} ∈ F`,
with `usedPoints F ⊆ {x, y, z, w} ∪ U`.

Then every third point in `({y, w} ∪ U).erase u0` forms a triple in `shadow 3 F`
with `{x, u0}` (and symmetrically with `{y, u0}`):
- `y` and `w` via `A0 = {x, y, u0, w} ∈ F`;
- every `v ∈ U.erase u0` via `insert x A ∈ F` for an `r`-subset `A ⊆ U` containing `{u0, v}`.

Consequently:
1. (`one_hole_no_z_in_single_outside`) `z ∈ U` is impossible: `missingLink F x u0 = ∅`,
   contradicting `all_pairs_miss`! This immediately kills subcase `1d` (`n = 10, |U| = 7, z ∈ U`)
   and its generalization to every `n ≥ 10`.
2. (`one_hole_forces_triple`) If `z ∉ U`, then `missingLink F x u0 = {z}` and
   `missingLink F y u0 = {z}` as well — forcing a single-hole triangle `T = {x, y, u0}`
   all three of whose pairs share the unique hole `z`, with `{x, y, u0, w} ∈ F`!
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {x y z u0 w : α} {U : Finset α} {r : ℕ}

omit [Fintype α] in
private theorem pair_covers_except_z (h : Failure3 F)
    (hr : 3 ≤ r) (hUcard : U.card = r + 2)
    (hD : twins x y F = U.powersetCard r)
    (hu0 : u0 ∈ U)
    (hA0 : ({x, y, u0, w} : Finset α) ∈ F)
    (hQsub : usedPoints F ⊆ {x, y, z, w} ∪ U) :
    missingLink F x u0 ⊆ {z} := by
  intro v hv
  obtain ⟨hvQ, hvx, hvu0, hvhole⟩ := in_missing.mp hv
  rw [mem_singleton]
  by_contra hvz
  have hmem : v ∈ ({x, y, z, w} : Finset α) ∪ U := hQsub hvQ
  rcases mem_union.mp hmem with h4 | hvU
  · simp only [mem_insert, mem_singleton] at h4
    rcases h4 with hv_x | hv_y | hv_z | hv_w
    · exact hvx hv_x
    · exact hvhole ⟨{x, y, u0, w}, hA0, by simp, by simp, by simp [hv_y]⟩
    · exact hvz hv_z
    · exact hvhole ⟨{x, y, u0, w}, hA0, by simp, by simp, by simp [hv_w]⟩
  · have hpair_sub : ({u0, v} : Finset α) ⊆ U :=
      insert_subset_iff.mpr ⟨hu0, singleton_subset_iff.mpr hvU⟩
    have hpair_card : ({u0, v} : Finset α).card = 2 := card_pair hvu0.symm
    obtain ⟨A, hsubA, hAU, hAc⟩ := exists_subsuperset_card_eq (n := r)
      hpair_sub (by omega) (by omega)
    have hAD : A ∈ twins x y F := hD.symm ▸ mem_powersetCard.mpr ⟨hAU, hAc⟩
    obtain ⟨_, _, hxA, _⟩ := twins_lift h.ac hAD
    exact hvhole ⟨insert x A, hxA, mem_insert_self _ _,
      mem_insert_of_mem (hsubA (mem_insert_self _ _)),
      mem_insert_of_mem (hsubA (mem_insert_of_mem (mem_singleton_self _)))⟩

private theorem missing_eq_singleton_of_subset (h : Failure3 F)
    {a b : α} (ha : a ∈ usedPoints F) (hb : b ∈ usedPoints F) (hab : a ≠ b)
    (hsub : missingLink F a b ⊆ {z}) :
    missingLink F a b = {z} := by
  have hall := all_pairs_miss h.nonempty h.ac h.vc h.large h.bad h.not_layer
  obtain ⟨v, hvQ, hva, hvb, hvh⟩ := hall a ha b hb hab
  have hv : v ∈ missingLink F a b := in_missing.mpr ⟨hvQ, hva, hvb, hvh⟩
  exact eq_of_subset_of_card_le hsub (by
    rw [card_singleton]; exact card_pos.mpr ⟨v, hv⟩)

omit [Fintype α] in
private theorem mem_used_of_powersetCard {D : Finset (Finset α)} {U : Finset α} {r : ℕ}
    (hr : 3 ≤ r) (hU : U.card = r + 2) (hD : D = U.powersetCard r) {v : α} (hv : v ∈ U) :
    v ∈ usedPoints D := by
  obtain ⟨A, hAi, hAU, hAc⟩ := exists_subsuperset_card_eq (n := r)
    (singleton_subset_iff.mpr hv) (by rw [card_singleton]; omega) (by omega)
  exact in_used (hD.symm ▸ mem_powersetCard.mpr ⟨hAU, hAc⟩) (hAi (mem_singleton_self v))

theorem one_hole_no_z_in_single_outside (h : Failure3 F)
    (hx : x ∈ usedPoints F) (_hy : y ∈ usedPoints F) (_hxy : x ≠ y)
    (_hu : missingLink F x y = {z})
    (hr : 3 ≤ r) (hUcard : U.card = r + 2)
    (hD : twins x y F = U.powersetCard r)
    (hu0 : u0 ∈ U) (hzU : z ∈ U) (_hwQ : w ∈ usedPoints F)
    (hA0 : ({x, y, u0, w} : Finset α) ∈ F)
    (hQsub : usedPoints F ⊆ {x, y, z, w} ∪ U) : False := by
  have hx_not_U : x ∉ U := fun hm => by
    obtain ⟨A, hA, hxA⟩ := mem_used.mp (mem_used_of_powersetCard hr hUcard hD hm)
    exact (twins_lift h.ac hA).1 hxA
  have hxu0 : x ≠ u0 := fun e => hx_not_U (e ▸ hu0)
  have hu0Q : u0 ∈ usedPoints F := in_used hA0 (by simp)
  have hsub := pair_covers_except_z h hr hUcard hD hu0 hA0 hQsub
  have heq := missing_eq_singleton_of_subset h hx hu0Q hxu0 hsub
  have hz_hole : Hole F x u0 z := (in_missing.mp (heq ▸ mem_singleton_self z)).2.2.2
  by_cases hzu0 : z = u0
  · exact (in_missing.mp (heq ▸ mem_singleton_self z)).2.2.1 hzu0
  · have hpair_sub : ({u0, z} : Finset α) ⊆ U :=
      insert_subset_iff.mpr ⟨hu0, singleton_subset_iff.mpr hzU⟩
    have hpair_card : ({u0, z} : Finset α).card = 2 := card_pair (Ne.symm hzu0)
    obtain ⟨A, hsubA, hAU, hAc⟩ := exists_subsuperset_card_eq (n := r)
      hpair_sub (by omega) (by omega)
    have hAD : A ∈ twins x y F := hD.symm ▸ mem_powersetCard.mpr ⟨hAU, hAc⟩
    obtain ⟨_, _, hxA, _⟩ := twins_lift h.ac hAD
    exact hz_hole ⟨insert x A, hxA, mem_insert_self _ _,
      mem_insert_of_mem (hsubA (mem_insert_self _ _)),
      mem_insert_of_mem (hsubA (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem one_hole_forces_triple (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (_hu : missingLink F x y = {z})
    (hr : 3 ≤ r) (hUcard : U.card = r + 2)
    (hD : twins x y F = U.powersetCard r)
    (hu0 : u0 ∈ U) (_hwQ : w ∈ usedPoints F)
    (hA0 : ({x, y, u0, w} : Finset α) ∈ F)
    (hQsub : usedPoints F ⊆ {x, y, z, w} ∪ U) :
    missingLink F x u0 = {z} ∧ missingLink F y u0 = {z} := by
  have hx_not_U : x ∉ U := fun hm => by
    obtain ⟨A, hA, hxA⟩ := mem_used.mp (mem_used_of_powersetCard hr hUcard hD hm)
    exact (twins_lift h.ac hA).1 hxA
  have hy_not_U : y ∉ U := fun hm => by
    obtain ⟨A, hA, hyA⟩ := mem_used.mp (mem_used_of_powersetCard hr hUcard hD hm)
    exact (twins_lift h.ac hA).2.1 hyA
  have hxu0 : x ≠ u0 := fun e => hx_not_U (e ▸ hu0)
  have hyu0 : y ≠ u0 := fun e => hy_not_U (e ▸ hu0)
  have hu0Q : u0 ∈ usedPoints F := in_used hA0 (by simp)
  have h1 := missing_eq_singleton_of_subset h hx hu0Q hxu0
    (pair_covers_except_z h hr hUcard hD hu0 hA0 hQsub)
  have hD' : twins y x F = U.powersetCard r := by
    rw [← hD]; ext A
    constructor
    · intro hA
      obtain ⟨hny, hnx, hyA, hxA⟩ := twins_lift h.ac hA
      exact mem_double.mpr ⟨hny,
        mem_project.mpr ⟨hnx, Or.inr hxA⟩,
        mem_project.mpr ⟨fun hm => (mem_insert.mp hm).elim hxy hnx, Or.inl hyA⟩⟩
    · intro hA
      obtain ⟨hnx, hny, hxA, hyA⟩ := twins_lift h.ac hA
      exact mem_double.mpr ⟨hnx,
        mem_project.mpr ⟨hny, Or.inr hyA⟩,
        mem_project.mpr ⟨fun hm => (mem_insert.mp hm).elim hxy.symm hny, Or.inl hxA⟩⟩
  have hA0' : ({y, x, u0, w} : Finset α) ∈ F := by
    have : ({y, x, u0, w} : Finset α) = {x, y, u0, w} := by
      ext v; simp only [mem_insert, mem_singleton]; tauto
    rwa [this]
  have hQsub' : usedPoints F ⊆ {y, x, z, w} ∪ U := fun v hv => by
    have hm := hQsub hv
    simp only [mem_union, mem_insert, mem_singleton] at hm ⊢; tauto
  have h2 := missing_eq_singleton_of_subset h hy hu0Q hyu0
    (pair_covers_except_z h hr hUcard hD' hu0 hA0' hQsub')
  exact ⟨h1, h2⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.one_hole_no_z_in_single_outside
#print axioms VCShadow.Sections.one_hole_forces_triple
