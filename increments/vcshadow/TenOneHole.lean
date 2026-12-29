import EightClassify
import TightOneHole
import FanNine

/-!
# Excluding single-hole pairs on ten points and forcing a 2-hole 5-petal fan

Combining `EightClassify.eight_gap_one_classify` with
`TightOneHole.tight_one_hole_no_layer` and `FanNine.narrow_support_forces_fan`:

1. (`tight_one_hole_twins_ge_nine`) For **every** minimal tight dimension-three
   failure `Tight 3 F` (`Failure3 F`) of arbitrary support size `n`, every
   single-hole pair `missingLink F x y = {z}` satisfies
   `9 ≤ (usedPoints (twins x y F)).card`.
2. (`ten_tight_all_pairs_miss_two`) Consequently, no minimal tight `Failure3`
   family on ten used points has any single-hole pair: every distinct pair
   `x, y ∈ usedPoints F` misses at least two third points (`2 ≤ (missingLink F x y).card`).
3. (`ten_tight_five_petals`) Applying `FanNine.narrow_support_forces_fan` at
   `d = 3, m = 2` (`2 * 3 + 2 + 2 = 10`), every minimal tight `Failure3` family
   on at most ten used points uses exactly ten points and contains a 2-hole
   5-petal fan: a triple `T ∈ shadow 3 F` and a 2-set `Z ⊆ usedPoints F`
   disjoint from `T` such that every 2-subset `S ⊆ T` has `gaps 3 F S = Z` and
   all five 4-sets `insert i T` (`i ∈ usedPoints F \ (T ∪ Z)`) belong to `F`.
4. (`ten_failure_has_tight_five_petals`) Without assuming tightness on `F`, any
   `Failure3 F` with `(usedPoints F).card ≤ 10` contains a minimal tight
   subfamily `G ⊆ F` with `usedPoints G = usedPoints F` and the same 2-hole
   5-petal fan.
-/
namespace VCShadow.Sections
open Finset Lubell
variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem one_hole_twins_nonempty_of_tight {F : Finset (Finset α)} {x y z : α}
    (ht : Tight 3 F) (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z}) :
    (twins x y F).Nonempty := by
  have hge8 := tight_one_hole_twins_ge_eight ht h hx hy hxy hu
  by_contra! hDe
  have hUe : usedPoints (twins x y F) = ∅ := by
    rw [hDe]; ext i; simp [mem_used]
  rw [hUe, card_empty] at hge8
  omega

theorem tight_one_hole_twins_ge_nine {F : Finset (Finset α)} {x y z : α}
    (ht : Tight 3 F) (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z}) :
    9 ≤ (usedPoints (twins x y F)).card := by
  by_contra! hlt
  have hle8 : (usedPoints (twins x y F)).card ≤ 8 := Nat.lt_succ_iff.mp hlt
  have hDne : (twins x y F).Nonempty := one_hole_twins_nonempty_of_tight ht h hx hy hxy hu
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
  have hs := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hDne
  have hKgap : (twins x y (shadow 3 F)).card ≤ (twins x y F).card + 1 := by
    have := h.bad; omega
  have hDgap : (shadow 2 (twins x y F)).card ≤ (twins x y F).card + 1 :=
    (card_le_card (shadow_twins h.ac x y)).trans hKgap
  have hcls := eight_gap_one_classify hDne (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank (k := 2) h.ac h.large x y) hDgap hle8
  have hno := tight_one_hole_no_layer ht h hx hy hxy hu
  exact hcls.elim hno.1 hno.2

theorem ten_tight_all_pairs_miss_two {F : Finset (Finset α)}
    (ht : Tight 3 F) (h : Failure3 F) (hQ10 : (usedPoints F).card ≤ 10)
    {x y : α} (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y) :
    2 ≤ (missingLink F x y).card := by
  have hall := all_pairs_miss h.nonempty h.ac h.vc h.large h.bad h.not_layer
  obtain ⟨z, hzQ, hzx, hzy, hzhole⟩ := hall x hx y hy hxy
  have hpos : 1 ≤ (missingLink F x y).card :=
    card_pos.mpr ⟨z, in_missing.mpr ⟨hzQ, hzx, hzy, hzhole⟩⟩
  by_contra! hlt
  have h1 : (missingLink F x y).card = 1 := by omega
  obtain ⟨z0, hu⟩ := card_eq_one.mp h1
  have hge9 := tight_one_hole_twins_ge_nine ht h hx hy hxy hu
  have hU_sub : usedPoints (twins x y F) ⊆ rest x y F := fun i hi => by
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
    obtain ⟨hnx, hny, hxA, _⟩ := twins_lift h.ac hA
    exact pair_rest_iff.mpr ⟨in_used hxA (mem_insert_of_mem hiA),
      fun e => hnx (e ▸ hiA), fun e => hny (e ▸ hiA)⟩
  have hrest_le8 : (rest x y F).card ≤ 8 := by
    have hQ : usedPoints F = insert x (insert y (rest x y F)) := by
      ext i; simp only [mem_insert, pair_rest_iff]
      constructor
      · intro hi
        by_cases hix : i = x; · exact Or.inl hix
        by_cases hiy : i = y; · exact Or.inr (Or.inl hiy)
        exact Or.inr (Or.inr ⟨hi, hix, hiy⟩)
      · rintro (rfl | rfl | ⟨hi, _, _⟩); exact hx; exact hy; exact hi
    have hx_nr : x ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.1 rfl
    have hy_nr : y ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.2 rfl
    have hc := congrArg card hQ
    rw [card_insert_of_notMem (by simp [hxy, hx_nr]), card_insert_of_notMem hy_nr] at hc
    omega
  have := card_le_card hU_sub
  omega

theorem ten_tight_five_petals {F : Finset (Finset α)}
    (ht : Tight 3 F) (h : Failure3 F) (hQ10 : (usedPoints F).card ≤ 10) :
    (usedPoints F).card = 10 ∧
    ∃ T ∈ shadow 3 F, ∃ Z ⊆ usedPoints F, Z.card = 2 ∧ Disjoint T Z ∧
      (∀ S ⊆ T, S.card = 2 → gaps 3 F S = Z) ∧
      (∀ i ∈ usedPoints F, i ∉ T → i ∉ Z → insert i T ∈ F) := by
  have hge10 : 10 ≤ (usedPoints F).card := h.support_ge_ten
  have hQeq : (usedPoints F).card = 10 := by omega
  have hmin2 : ∀ S ⊆ usedPoints F, S.card + 1 = 3 → 2 ≤ (gaps 3 F S).card := by
    intro S hSQ hSc
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    obtain ⟨hx, hy⟩ := insert_subset_iff.mp hSQ
    have h2 := ten_tight_all_pairs_miss_two ht h hQ10 hx (singleton_subset_iff.mp hy) hxy
    have heq : missingLink F x y = gaps 3 F {x, y} := by
      ext i
      unfold gaps
      rw [in_missing, mem_filter]
      constructor
      · rintro ⟨hiQ, hix, hiy, hhole⟩
        refine ⟨hiQ, by simp [hix, hiy], ?_⟩
        have hns := (hole_iff (F := F) hxy hix hiy).mp hhole
        have hset : insert i ({x, y} : Finset α) = {x, y, i} := by ext j; simp; tauto
        rwa [hset]
      · rintro ⟨hiQ, hni, hns⟩
        have hix : i ≠ x := fun e => hni (by simp [e])
        have hiy : i ≠ y := fun e => hni (by simp [e])
        refine ⟨hiQ, hix, hiy, (hole_iff hxy hix hiy).mpr ?_⟩
        have hset : insert i ({x, y} : Finset α) = {x, y, i} := by ext j; simp; tauto
        rwa [← hset]
    rwa [← heq]
  obtain ⟨T, hT, Z, hZQ, hZc, hdisj, hg, hm⟩ := narrow_support_forces_fan (d := 3) (m := 2)
    (by decide) h.nonempty h.ac h.vc h.large h.bad h.not_layer hmin2 hQ10
  exact ⟨hQeq, T, hT, Z, hZQ, hZc, hdisj, fun S hST hSc => hg S hST (by omega), hm⟩

theorem ten_failure_has_tight_five_petals {F : Finset (Finset α)}
    (h : Failure3 F) (hQ10 : (usedPoints F).card ≤ 10) :
    (usedPoints F).card = 10 ∧
    ∃ G ⊆ F, Tight 3 G ∧ Failure3 G ∧ usedPoints G = usedPoints F ∧
      ∃ T ∈ shadow 3 G, ∃ Z ⊆ usedPoints F, Z.card = 2 ∧ Disjoint T Z ∧
        (∀ S ⊆ T, S.card = 2 → gaps 3 G S = Z) ∧
        (∀ i ∈ usedPoints F, i ∉ T → i ∉ Z → insert i T ∈ G) := by
  have hge10 : 10 ≤ (usedPoints F).card := h.support_ge_ten
  have hQeq : (usedPoints F).card = 10 := by omega
  obtain ⟨G, hGF, htG⟩ := exists_tight (by decide : 1 ≤ 3) h.nonempty h.large h.bad
  have hGac : IsAC G := h.ac.subfamily hGF
  have hGvc : G.vcDim ≤ 3 := subfamily_vc h.vc hGF
  have hGl : Large 3 G := h.large.subfamily hGF
  have hGnl : ¬ Layer 3 G := by
    rintro ⟨r, Q, hr, hq, he⟩
    exact h.not_layer ⟨r, Q, hr, hq, eq_of_layer_subset h.ac h.vc hr hq (he ▸ hGF)⟩
  have hGf : Failure3 G := ⟨htG.nonempty, hGac, hGvc, hGl, htG.equal.ge, hGnl⟩
  have hGu_sub : usedPoints G ⊆ usedPoints F := fun i hi => by
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi; exact in_used (hGF hA) hiA
  have hGu_ge10 : 10 ≤ (usedPoints G).card := hGf.support_ge_ten
  have hGu_eq : usedPoints G = usedPoints F := eq_of_subset_of_card_le hGu_sub (by omega)
  obtain ⟨_, T, hT, Z, hZQ, hZc, hdisj, hg, hm⟩ := ten_tight_five_petals htG hGf (hGu_eq ▸ hQ10)
  exact ⟨hQeq, G, hGF, htG, hGf, hGu_eq, T, hT, Z, hGu_eq ▸ hZQ, hZc, hdisj, hg,
    fun i hi => hm i (hGu_eq.symm ▸ hi)⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.tight_one_hole_twins_ge_nine
#print axioms VCShadow.Sections.ten_tight_all_pairs_miss_two
#print axioms VCShadow.Sections.ten_tight_five_petals
#print axioms VCShadow.Sections.ten_failure_has_tight_five_petals
