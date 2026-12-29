import TenClassify
import ElevenOneHole

/-!
# Excluding single-hole pairs on twelve points

Combining `TenClassify.ten_gap_one_classify` with
`TightOneHole.tight_one_hole_no_layer` and `ElevenOneHole.tight_one_hole_twins_ge_ten`:

1. (`tight_one_hole_twins_ge_eleven`) For **every** minimal tight dimension-three
   failure `Tight 3 F` (`Failure3 F`) of arbitrary support size `n`, every
   single-hole pair `missingLink F x y = {z}` satisfies
   `11 ≤ (usedPoints (twins x y F)).card`.
2. (`twelve_tight_all_pairs_miss_two`) Consequently, no minimal tight `Failure3`
   family on at most twelve used points has any single-hole pair: every distinct
   pair `x, y ∈ usedPoints F` misses at least two third points
   (`2 ≤ (missingLink F x y).card`).
3. (`twelve_failure_has_tight_all_pairs_miss_two`) Without assuming tightness on
   `F`, any `Failure3 F` with `(usedPoints F).card ≤ 12` contains a minimal tight
   subfamily `G ⊆ F` with `10 ≤ (usedPoints G).card ≤ 12` in which every distinct
   pair of used points misses at least two third points.
-/
namespace VCShadow.Sections
open Finset Lubell
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem tight_one_hole_twins_ge_eleven {F : Finset (Finset α)} {x y z : α}
    (ht : Tight 3 F) (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z}) :
    11 ≤ (usedPoints (twins x y F)).card := by
  by_contra! hlt
  have hle10 : (usedPoints (twins x y F)).card ≤ 10 := Nat.lt_succ_iff.mp hlt
  have hge10 := tight_one_hole_twins_ge_ten ht h hx hy hxy hu
  have hDne : (twins x y F).Nonempty := by
    by_contra! hDe
    have hUe : usedPoints (twins x y F) = ∅ := by rw [hDe]; ext i; simp [mem_used]
    rw [hUe, card_empty] at hge10
    omega
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
  have hs := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hDne
  have hKgap : (twins x y (shadow 3 F)).card ≤ (twins x y F).card + 1 := by
    have := h.bad; omega
  have hDgap : (shadow 2 (twins x y F)).card ≤ (twins x y F).card + 1 :=
    (card_le_card (shadow_twins h.ac x y)).trans hKgap
  have hcls := ten_gap_one_classify hDne (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank (k := 2) h.ac h.large x y) hDgap hle10
  have hno := tight_one_hole_no_layer ht h hx hy hxy hu
  exact hcls.elim hno.1 hno.2

theorem twelve_tight_all_pairs_miss_two {F : Finset (Finset α)}
    (ht : Tight 3 F) (h : Failure3 F) (hQ12 : (usedPoints F).card ≤ 12)
    {x y : α} (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y) :
    2 ≤ (missingLink F x y).card := by
  have hall := all_pairs_miss h.nonempty h.ac h.vc h.large h.bad h.not_layer
  obtain ⟨z, hzQ, hzx, hzy, hzhole⟩ := hall x hx y hy hxy
  have hpos : 1 ≤ (missingLink F x y).card :=
    card_pos.mpr ⟨z, in_missing.mpr ⟨hzQ, hzx, hzy, hzhole⟩⟩
  by_contra! hlt
  have h1 : (missingLink F x y).card = 1 := by omega
  obtain ⟨z0, hu⟩ := card_eq_one.mp h1
  have hge11 := tight_one_hole_twins_ge_eleven ht h hx hy hxy hu
  have hU_sub : usedPoints (twins x y F) ⊆ rest x y F := fun i hi => by
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
    obtain ⟨hnx, hny, hxA, _⟩ := twins_lift h.ac hA
    exact pair_rest_iff.mpr ⟨in_used hxA (mem_insert_of_mem hiA),
      fun e => hnx (e ▸ hiA), fun e => hny (e ▸ hiA)⟩
  have hrest_le10 : (rest x y F).card ≤ 10 := by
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

theorem twelve_failure_has_tight_all_pairs_miss_two {F : Finset (Finset α)}
    (h : Failure3 F) (hQ12 : (usedPoints F).card ≤ 12) :
    ∃ G ⊆ F, Tight 3 G ∧ Failure3 G ∧ 10 ≤ (usedPoints G).card ∧ (usedPoints G).card ≤ 12 ∧
      ∀ x ∈ usedPoints G, ∀ y ∈ usedPoints G, x ≠ y → 2 ≤ (missingLink G x y).card := by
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
  have hGu_le12 : (usedPoints G).card ≤ 12 := (card_le_card hGu_sub).trans hQ12
  exact ⟨G, hGF, htG, hGf, hGu_ge10, hGu_le12,
    fun x hx y hy hxy => twelve_tight_all_pairs_miss_two htG hGf hGu_le12 hx hy hxy⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.tight_one_hole_twins_ge_eleven
#print axioms VCShadow.Sections.twelve_tight_all_pairs_miss_two
#print axioms VCShadow.Sections.twelve_failure_has_tight_all_pairs_miss_two
