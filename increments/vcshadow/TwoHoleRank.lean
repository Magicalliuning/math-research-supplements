import TwelveOneHole
import TenOneHole

/-!
# General-dimension maximum member size under universal gap lower bounds, and ten-point width-3 obstruction

1. (`tight_gap_max_size_one`) For **every** dimension `d ≥ 2` and **every** minimal tight
   antichain `Tight d F` (`2 ≤ F.card`, `IsAC F`, `Large d F`) in which every `(d-1)`-subset
   of `usedPoints F` misses at least one point (`1 ≤ (gaps d F S).card`), every member
   `B ∈ F` satisfies `B.card + 3 ≤ (usedPoints F).card`.
2. (`tight_gap_max_size_two`) If every `(d-1)`-subset of `usedPoints F` misses at least two
   points (`2 ≤ (gaps d F S).card`), then every member `B ∈ F` satisfies
   `B.card + 4 ≤ (usedPoints F).card`.
3. (`twelve_tight_max_size`) Combining (2) with `TwelveOneHole.twelve_tight_all_pairs_miss_two`,
   every minimal tight dimension-three failure `Tight 3 F` (`Failure3 F`) on at most twelve
   used points satisfies `∀ B ∈ F, B.card + 4 ≤ (usedPoints F).card` (in particular, every
   member of a 10-point `Tight 3 F` failure has cardinality in `{4, 5, 6}`).
4. (`ten_tight_zt_width_le_three`) In the 10-point 2-hole 5-petal fan (`T, Z, W`), every
   triple `{z, t, w} ∈ shadow 3 F` with `z ∈ Z`, `t ∈ T`, `w ∈ W` has at least four blocked
   extension points (`4 ≤ (blocked F {z, t, w}).card`), hence `width F {z, t, w} ≤ 3`.
-/

namespace VCShadow.Lubell
open Finset Sections
variable {α : Type*} [DecidableEq α]

/-- Helper: if `|usedPoints F \ B| = m + 1` and every `(d-1)`-subset `S ⊆ B` has
`m ≤ (gaps d F S).card`, then `tight_no_private_face` forces ALL `(d-1)`-subsets of `B`
to share the exact same unique available vertex `z0 ∈ usedPoints F \ B`. -/
private theorem tight_unique_outside_vertex {d m : ℕ} {F : Finset (Finset α)} {B : Finset α}
    (hd : 2 ≤ d) (ht : Tight d F) (hcard : 2 ≤ F.card) (hac : IsAC F) (hl : Large d F)
    (hBF : B ∈ F)
    (hm : ∀ S ⊆ usedPoints F, S.card + 1 = d → m ≤ (gaps d F S).card)
    (hRcard : (usedPoints F \ B).card = m + 1) :
    ∃ z0 ∈ usedPoints F \ B, ∀ S ⊆ B, S.card + 1 = d →
      gaps d F S = (usedPoints F \ B).erase z0 := by
  let R := usedPoints F \ B
  change R.card = m + 1 at hRcard
  have hBsubU : B ⊆ usedPoints F := in_used hBF
  have hBge : d + 1 ≤ B.card := hl B hBF
  have hgap_sub : ∀ S ⊆ B, S.card + 1 = d → gaps d F S ⊆ R := fun S hSB hSc i hi => by
    obtain ⟨hiU, hniS, hns⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨hiU, fun hiB => hns ?_⟩
    exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem hniS, hSc], B, hBF, insert_subset_iff.mpr ⟨hiB, hSB⟩⟩
  -- For any `S ⊆ B` of size `d - 1`, `R \ gaps d F S` has size `≤ 1`!
  -- And whenever `S1, S2 ⊆ T ⊆ B` with `T.card = d`, `tight_no_private_face` supplies a single `z ∈ R`
  -- avoiding BOTH `gaps d F S1` and `gaps d F S2`!
  have hadj : ∀ T ⊆ B, T.card = d →
      ∃ z ∈ R, ∀ S ⊆ T, S.card + 1 = d → gaps d F S = R.erase z := fun T hTB hTc => by
    have hTsh : T ∈ shadow d F := mem_shadow.mpr ⟨hTc, B, hBF, hTB⟩
    have hex : ∃ A ∈ F, T ⊆ A ∧ A ≠ B := by
      by_contra! hall
      exact tight_no_private_face ht hcard hBF hTsh hall
    obtain ⟨A, hAF, hTA, hAB⟩ := hex
    have hnotSub : ¬ A ⊆ B := fun hsub => hAB (hac A hAF B hBF hsub)
    obtain ⟨z, hzA, hnzB⟩ := Finset.not_subset.mp hnotSub
    have hzR : z ∈ R := mem_sdiff.mpr ⟨in_used hAF hzA, hnzB⟩
    refine ⟨z, hzR, fun S hST hSc => ?_⟩
    have hSB : S ⊆ B := hST.trans hTB
    have hnzS : z ∉ S := fun hzS => hnzB (hSB hzS)
    have hnzGap : z ∉ gaps d F S := fun hzg => (mem_filter.mp hzg).2.2
      (mem_shadow.mpr ⟨by rw [card_insert_of_notMem hnzS, hSc], A, hAF,
        insert_subset_iff.mpr ⟨hzA, hST.trans hTA⟩⟩)
    have hsubE : gaps d F S ⊆ R.erase z := fun i hi =>
      mem_erase.mpr ⟨fun h => hnzGap (h ▸ hi), hgap_sub S hSB hSc hi⟩
    have hge := hm S (hSB.trans hBsubU) hSc
    have hEc : (R.erase z).card = m := by have := card_erase_add_one hzR; omega
    exact eq_of_subset_of_card_le hsubE (by omega)
  -- Pick one base `(d-1)`-subset `S0 ⊆ B` and extend it to a `d`-subset `T0 ⊆ B` to get `z0`!
  obtain ⟨T0, hT0B, hT0c⟩ := exists_subset_card_eq (show d ≤ B.card by omega)
  obtain ⟨z0, hz0R, hT0_eq⟩ := hadj T0 hT0B hT0c
  obtain ⟨S0, hS0T0, hS0c⟩ := exists_subset_card_eq (show d - 1 ≤ T0.card by omega)
  have hS0c' : S0.card + 1 = d := by omega
  have hS0eq : gaps d F S0 = R.erase z0 := hT0_eq S0 hS0T0 hS0c'
  have hS0B : S0 ⊆ B := hS0T0.trans hT0B
  -- Now prove by induction on `k = (S \ S0).card` that every `(d-1)`-subset `S ⊆ B` has `gaps d F S = R.erase z0`!
  have hall : ∀ k : ℕ, ∀ S ⊆ B, S.card + 1 = d → (S \ S0).card = k → gaps d F S = R.erase z0 := by
    intro k
    induction k with
    | zero =>
      intro S hSB hSc hk0
      have hsub : S ⊆ S0 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk0)
      have heq : S = S0 := eq_of_subset_of_card_le hsub (by omega)
      exact heq ▸ hS0eq
    | succ k ih =>
      intro S hSB hSc hk
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (S \ S0).card)
      obtain ⟨haS, hnaS0⟩ := mem_sdiff.mp ha
      have hS0S_pos : 0 < (S0 \ S).card := by
        have h1 := card_sdiff_add_card_inter S S0
        have h2 := card_sdiff_add_card_inter S0 S
        rw [inter_comm] at h2; omega
      obtain ⟨b, hb⟩ := card_pos.mp hS0S_pos
      obtain ⟨hbS0, hnbS⟩ := mem_sdiff.mp hb
      let T := insert b S
      have hTB : T ⊆ B := insert_subset_iff.mpr ⟨hS0B hbS0, hSB⟩
      have hTc : T.card = d := by rw [card_insert_of_notMem hnbS, hSc]
      let S' := insert b (S.erase a)
      have hS'T : S' ⊆ T := insert_subset_insert b (erase_subset a S)
      have hS'B : S' ⊆ B := hS'T.trans hTB
      have hS'c : S'.card + 1 = d := by
        have h1 : b ∉ S.erase a := fun h => hnbS (mem_of_mem_erase h)
        have h2 := card_erase_add_one haS
        rw [card_insert_of_notMem h1]; omega
      have hS'diff : (S' \ S0).card = k := by
        have heq : S' \ S0 = (S \ S0).erase a := by
          ext i; simp only [S', mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hia, hiS⟩, hniS0⟩
            · exact (hniS0 hbS0).elim
            · exact ⟨hia, hiS, hniS0⟩
          · rintro ⟨hia, hiS, hniS0⟩
            exact ⟨Or.inr ⟨hia, hiS⟩, hniS0⟩
        rw [heq]; have := card_erase_add_one ha; omega
      have hS'eq : gaps d F S' = R.erase z0 := ih S' hS'B hS'c hS'diff
      obtain ⟨z, _, hT_eq⟩ := hadj T hTB hTc
      have h1 := hT_eq S (subset_insert b S) hSc
      have h2 := hT_eq S' hS'T hS'c
      rw [h1, ← h2, hS'eq]
  exact ⟨z0, hz0R, fun S hSB hSc => hall (S \ S0).card S hSB hSc rfl⟩

/-- First universal size bound: in any minimal tight antichain `Tight d F` (`d ≥ 2`, `2 ≤ |F|`)
where every `(d-1)`-subset misses at least `m` points (`m ≥ 1`), every `B ∈ F` satisfies
`B.card + m + 1 ≤ (usedPoints F).card`. -/
theorem tight_gap_max_size_ge {d m : ℕ} {F : Finset (Finset α)}
    (hd : 2 ≤ d) (ht : Tight d F) (hcard : 2 ≤ F.card)
    (hac : IsAC F) (hl : Large d F)
    (hm : ∀ S ⊆ usedPoints F, S.card + 1 = d → m ≤ (gaps d F S).card)
    {B : Finset α} (hBF : B ∈ F) :
    B.card + m + 1 ≤ (usedPoints F).card := by
  let R := usedPoints F \ B
  have hBsubU : B ⊆ usedPoints F := in_used hBF
  have hBge : d + 1 ≤ B.card := hl B hBF
  have hRB : R.card + B.card = (usedPoints F).card := card_sdiff_add_card_eq_card hBsubU
  have hgap_sub : ∀ S ⊆ B, S.card + 1 = d → gaps d F S ⊆ R := fun S hSB hSc i hi => by
    obtain ⟨hiU, hniS, hns⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨hiU, fun hiB => hns ?_⟩
    exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem hniS, hSc], B, hBF, insert_subset_iff.mpr ⟨hiB, hSB⟩⟩
  obtain ⟨S0, hS0B, hS0c⟩ := exists_subset_card_eq (show d - 1 ≤ B.card by omega)
  have hRge_m : m ≤ R.card := (hm S0 (hS0B.trans hBsubU) (by omega)).trans (card_le_card (hgap_sub S0 hS0B (by omega)))
  by_contra! hlt
  have hRm : R.card = m := by omega
  -- Then `gaps d F S = R` for every `(d-1)`-subset `S ⊆ B`, making any `d`-subset `T ⊆ B` a private `d`-face of `B`!
  obtain ⟨T, hTB, hTc⟩ := exists_subset_card_eq (show d ≤ B.card by omega)
  refine tight_no_private_face ht hcard hBF (mem_shadow.mpr ⟨hTc, B, hBF, hTB⟩) fun A hAF hTA => ?_
  by_contra hne
  have hnotSub : ¬ A ⊆ B := fun hsub => hne (hac A hAF B hBF hsub)
  obtain ⟨z, hzA, hnzB⟩ := Finset.not_subset.mp hnotSub
  have hzR : z ∈ R := mem_sdiff.mpr ⟨in_used hAF hzA, hnzB⟩
  obtain ⟨S, hST, hSc⟩ := exists_subset_card_eq (show d - 1 ≤ T.card by omega)
  have hSB : S ⊆ B := hST.trans hTB
  have hgap_eq : gaps d F S = R := eq_of_subset_of_card_le (hgap_sub S hSB (by omega))
    (hRm ▸ hm S (hSB.trans hBsubU) (by omega))
  have hnzS : z ∉ S := fun hzS => hnzB (hSB hzS)
  exact (mem_filter.mp (hgap_eq.symm ▸ hzR)).2.2
    (mem_shadow.mpr ⟨by rw [card_insert_of_notMem hnzS]; omega, A, hAF,
      insert_subset_iff.mpr ⟨hzA, hST.trans hTA⟩⟩)

/-- **Universal size bound under 1-gap lower bound**:
for every `d ≥ 2` and every `Tight d F` (`2 ≤ |F|`, `IsAC F`, `Large d F`) with
`1 ≤ (gaps d F S).card` for all `(d-1)`-subsets `S ⊆ usedPoints F`,
every `B ∈ F` satisfies `B.card + 3 ≤ (usedPoints F).card`. -/
theorem tight_gap_max_size_one {d : ℕ} {F : Finset (Finset α)}
    (hd : 2 ≤ d) (ht : Tight d F) (hcard : 2 ≤ F.card)
    (hac : IsAC F) (hl : Large d F)
    (hm : ∀ S ⊆ usedPoints F, S.card + 1 = d → 1 ≤ (gaps d F S).card)
    {B : Finset α} (hBF : B ∈ F) :
    B.card + 3 ≤ (usedPoints F).card := by
  have hge2 := tight_gap_max_size_ge hd ht hcard hac hl hm hBF
  by_contra! hlt
  have hRcard : (usedPoints F \ B).card = 1 + 1 := by
    have := card_sdiff_add_card_eq_card (in_used hBF); omega
  obtain ⟨z0, hz0R, hall⟩ := tight_unique_outside_vertex hd ht hcard hac hl hBF hm hRcard
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((usedPoints F \ B).erase z0).card by
    have := card_erase_add_one hz0R; omega)
  have hzU : z ∈ usedPoints F := (mem_sdiff.mp (mem_of_mem_erase hz)).1
  obtain ⟨A, hAF, hzA⟩ := mem_used.mp hzU
  -- `|A ∩ B| ≤ d - 2` (otherwise pick `S ⊆ A ∩ B` of size `d - 1`, contradicting `z ∈ gaps d F S`)!
  have hAB_le : (A ∩ B).card ≤ d - 2 := by
    by_contra! hge
    obtain ⟨S, hSsub, hSc⟩ := exists_subset_card_eq (show d - 1 ≤ (A ∩ B).card by omega)
    have hSB : S ⊆ B := hSsub.trans inter_subset_right
    have hSA : S ⊆ A := hSsub.trans inter_subset_left
    have hnzS : z ∉ S := fun hzS => (mem_sdiff.mp (mem_of_mem_erase hz)).2 (hSB hzS)
    have hzGap : z ∈ gaps d F S := (hall S hSB (by omega)).symm ▸ hz
    exact (mem_filter.mp hzGap).2.2
      (mem_shadow.mpr ⟨by rw [card_insert_of_notMem hnzS]; omega, A, hAF, insert_subset_iff.mpr ⟨hzA, hSA⟩⟩)
  have hAsdiff : (A \ B).card ≤ 2 := (card_le_card (sdiff_subset_sdiff (in_used hAF) Subset.rfl)).trans (by omega)
  have hpart := card_sdiff_add_card_inter A B
  have hAl := hl A hAF
  omega

/-- **Universal size bound under 2-gap lower bound**:
for every `d ≥ 2` and every `Tight d F` (`2 ≤ |F|`, `IsAC F`, `Large d F`) with
`2 ≤ (gaps d F S).card` for all `(d-1)`-subsets `S ⊆ usedPoints F`,
every `B ∈ F` satisfies `B.card + 4 ≤ (usedPoints F).card`. -/
theorem tight_gap_max_size_two {d : ℕ} {F : Finset (Finset α)}
    (hd : 2 ≤ d) (ht : Tight d F) (hcard : 2 ≤ F.card)
    (hac : IsAC F) (hl : Large d F)
    (hm : ∀ S ⊆ usedPoints F, S.card + 1 = d → 2 ≤ (gaps d F S).card)
    {B : Finset α} (hBF : B ∈ F) :
    B.card + 4 ≤ (usedPoints F).card := by
  have hge3 := tight_gap_max_size_ge hd ht hcard hac hl hm hBF
  by_contra! hlt
  let R := usedPoints F \ B
  have hRcard : R.card = 2 + 1 := by
    have := card_sdiff_add_card_eq_card (in_used hBF)
    change R.card + B.card = (usedPoints F).card at this; omega
  obtain ⟨z0, hz0R, hall⟩ := tight_unique_outside_vertex hd ht hcard hac hl hBF hm hRcard
  change z0 ∈ R at hz0R
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (R.erase z0).card by
    have := card_erase_add_one hz0R; omega)
  have hzR : z ∈ R := mem_of_mem_erase hz
  have hzU : z ∈ usedPoints F := (mem_sdiff.mp hzR).1
  obtain ⟨A, hAF, hzA⟩ := mem_used.mp hzU
  -- For EVERY `A' ∈ F` containing `z`, `|A' ∩ B| ≤ d - 2`!
  have hz_cap : ∀ A' ∈ F, z ∈ A' → (A' ∩ B).card ≤ d - 2 := fun A' hA'F hzA' => by
    by_contra! hge
    obtain ⟨S, hSsub, hSc⟩ := exists_subset_card_eq (show d - 1 ≤ (A' ∩ B).card by omega)
    have hSB : S ⊆ B := hSsub.trans inter_subset_right
    have hSA' : S ⊆ A' := hSsub.trans inter_subset_left
    have hnzS : z ∉ S := fun hzS => (mem_sdiff.mp hzR).2 (hSB hzS)
    have hzGap : z ∈ gaps d F S := (hall S hSB (by omega)).symm ▸ hz
    exact (mem_filter.mp hzGap).2.2
      (mem_shadow.mpr ⟨by rw [card_insert_of_notMem hnzS]; omega, A', hA'F, insert_subset_iff.mpr ⟨hzA', hSA'⟩⟩)
  have hAB_le : (A ∩ B).card ≤ d - 2 := hz_cap A hAF hzA
  have hAR_sub : A \ B ⊆ R := sdiff_subset_sdiff (in_used hAF) Subset.rfl
  have hAR_le : (A \ B).card ≤ 3 := (card_le_card hAR_sub).trans (by omega)
  have hpart := card_sdiff_add_card_inter A B
  have hAl := hl A hAF
  -- Forced equality: `|A| = d + 1`, `|A ∩ B| = d - 2`, and `A \ B = R` (hence `z0 ∈ A`)!
  have hAeq : A.card = d + 1 := by omega
  have hABeq : (A ∩ B).card = d - 2 := by omega
  have hAReq : A \ B = R := eq_of_subset_of_card_le hAR_sub (by omega)
  have hz0A : z0 ∈ A := (mem_sdiff.mp (hAReq.symm ▸ hz0R)).1
  -- Then `T := A.erase z0` is a private `d`-face of `A`, contradicting `tight_no_private_face`!
  let T := A.erase z0
  have hTc : T.card = d := by
    have := card_erase_add_one hz0A
    change T.card + 1 = A.card at this; omega
  have hTsh : T ∈ shadow d F := mem_shadow.mpr ⟨hTc, A, hAF, erase_subset _ _⟩
  have hzT : z ∈ T := mem_erase.mpr ⟨(mem_erase.mp hz).1, hzA⟩
  refine tight_no_private_face ht hcard hAF hTsh fun A' hA'F hTA' => ?_
  have hzA' : z ∈ A' := hTA' hzT
  have hA'B_le : (A' ∩ B).card ≤ d - 2 := hz_cap A' hA'F hzA'
  have hAB_sub_A'B : A ∩ B ⊆ A' ∩ B := fun i hi => by
    obtain ⟨hiA, hiB⟩ := mem_inter.mp hi
    have hiz0 : i ≠ z0 := fun h => (mem_sdiff.mp hz0R).2 (h ▸ hiB)
    exact mem_inter.mpr ⟨hTA' (mem_erase.mpr ⟨hiz0, hiA⟩), hiB⟩
  have hA'Beq : A' ∩ B = A ∩ B := (eq_of_subset_of_card_le hAB_sub_A'B (by omega)).symm
  have hA'subA : A' ⊆ A := fun i hiA' => by
    by_cases hiB : i ∈ B
    · exact (mem_inter.mp (hA'Beq ▸ mem_inter.mpr ⟨hiA', hiB⟩)).1
    · have hiR : i ∈ R := mem_sdiff.mpr ⟨in_used hA'F hiA', hiB⟩
      exact (mem_sdiff.mp (hAReq.symm ▸ hiR)).1
  exact hac A' hA'F A hAF hA'subA

/-- Corollary for `d = 3, n ≤ 12`: every minimal tight dimension-three failure on at most
twelve used points has every member of size at most `|usedPoints F| - 4`. -/
theorem twelve_tight_max_size [Fintype α] {F : Finset (Finset α)}
    (ht : Tight 3 F) (h : Failure3 F) (hQ12 : (usedPoints F).card ≤ 12)
    {B : Finset α} (hBF : B ∈ F) :
    B.card + 4 ≤ (usedPoints F).card := by
  have hcard2 : 2 ≤ F.card := by
    by_contra! hle1
    have h1 : F.card = 1 := by have := card_pos.mpr h.nonempty; omega
    obtain ⟨A, hAeq⟩ := card_eq_one.mp h1
    have hA4 : 4 ≤ A.card := h.large A (hAeq ▸ mem_singleton_self A)
    have hsh_ge : 4 ≤ (shadow 3 F).card := by
      have hsub : A.powersetCard 3 ⊆ shadow 3 F := fun T hT =>
        mem_shadow.mpr ⟨(mem_powersetCard.mp hT).2, A, hAeq ▸ mem_singleton_self A, (mem_powersetCard.mp hT).1⟩
      have h1 := card_le_card hsub
      rw [card_powersetCard] at h1
      have h4 : 4 ≤ A.card.choose 3 := (show 4 = Nat.choose 4 3 by decide).trans_le (Nat.choose_le_choose 3 hA4)
      omega
    have := h.bad; omega
  have hm2 : ∀ S ⊆ usedPoints F, S.card + 1 = 3 → 2 ≤ (gaps 3 F S).card := fun S hSQ hSc => by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    have hx : x ∈ usedPoints F := hSQ (mem_insert_self _ _)
    have hy : y ∈ usedPoints F := hSQ (mem_insert_of_mem (mem_singleton_self _))
    have hmiss2 := twelve_tight_all_pairs_miss_two ht h hQ12 hx hy hxy
    have hsub : missingLink F x y ⊆ gaps 3 F {x, y} := fun i hi => by
      obtain ⟨hiQ, hix, hiy, hhole⟩ := in_missing.mp hi
      refine mem_filter.mpr ⟨hiQ, by simp [hix, hiy], ?_⟩
      have hns := (hole_iff (F := F) hxy hix hiy).mp hhole
      have heq : insert i ({x, y} : Finset α) = {x, y, i} := by ext j; simp; tauto
      rwa [heq]
    exact hmiss2.trans (card_le_card hsub)
  exact tight_gap_max_size_two (by decide : 2 ≤ 3) ht hcard2 h.ac h.large hm2 hBF

/-- **Ten-point width-3 petal obstruction**: in the 10-point 2-hole 5-petal fan
`(T, Z, W)` of `TenOneHole.ten_tight_five_petals`, every triple `{z, t, w} ∈ shadow 3 F`
with `z ∈ Z`, `t ∈ T`, `w ∈ W` has at least four blocked extension points, hence
`width F {z, t, w} ≤ 3`. -/
theorem ten_tight_zt_width_le_three [Fintype α] {F : Finset (Finset α)}
    (ht : Tight 3 F) (h : Failure3 F) (hQ10 : (usedPoints F).card = 10)
    {T Z : Finset α} (hTsh : T ∈ shadow 3 F)
    (hdisjTZ : Disjoint T Z)
    (hgaps : ∀ S ⊆ T, S.card = 2 → gaps 3 F S = Z)
    (hpet : ∀ i ∈ usedPoints F, i ∉ T → i ∉ Z → insert i T ∈ F)
    {z t w : α} (hzZ : z ∈ Z) (htT : t ∈ T) (hwQ : w ∈ usedPoints F)
    (hwnT : w ∉ T) (hwnZ : w ∉ Z)
    (hsh : ({z, t, w} : Finset α) ∈ shadow 3 F) :
    width F {z, t, w} ≤ 3 := by
  have hTc : T.card = 3 := (mem_shadow.mp hTsh).1
  have hTQ : T ⊆ usedPoints F := by
    obtain ⟨_, A, hAF, hTA⟩ := mem_shadow.mp hTsh; exact hTA.trans (in_used hAF)
  have hzt : z ≠ t := fun e => disjoint_left.mp hdisjTZ (e ▸ htT) hzZ
  have htw : t ≠ w := fun e => hwnT (e ▸ htT)
  -- Group 1: `T.erase t ⊆ gaps 3 F {z, t} ⊆ blocked F {z, t, w}` (size 2)!
  have hG1 : T.erase t ⊆ blocked F {z, t, w} := fun t' ht' => by
    obtain ⟨ht't, ht'T⟩ := mem_erase.mp ht'
    have hsub : ({t', t} : Finset α) ⊆ T := insert_subset_iff.mpr ⟨ht'T, singleton_subset_iff.mpr htT⟩
    have hzGap : z ∈ gaps 3 F {t', t} := (hgaps _ hsub (card_pair ht't)).symm ▸ hzZ
    have hns : insert z ({t', t} : Finset α) ∉ shadow 3 F := (mem_filter.mp hzGap).2.2
    have ht'z : t' ≠ z := fun e => disjoint_left.mp hdisjTZ ht'T (e ▸ hzZ)
    have hzt' : t' ∈ gaps 3 F {z, t} := mem_filter.mpr ⟨hTQ ht'T, by
      simp [ht't, ht'z], by
        have heq : insert t' ({z, t} : Finset α) = insert z ({t', t} : Finset α) := by ext j; simp; tauto
        rwa [heq]⟩
    exact gaps_subset hsh (show ({z, t} : Finset α) ⊆ {z, t, w} by intro i hi; simp at hi ⊢; tauto)
      (by rw [card_pair hzt]) hzt'
  -- Group 2: `gaps 3 F {t, w} ⊆ blocked F {z, t, w}` (size ≥ 2), and DISJOINT from `T.erase t`
  -- because the petal `insert w T ∈ F` covers `{t', t, w}` for every `t' ∈ T.erase t`!
  have hG2 : gaps 3 F {t, w} ⊆ blocked F {z, t, w} :=
    gaps_subset hsh (show ({t, w} : Finset α) ⊆ {z, t, w} by intro i hi; simp at hi ⊢; tauto)
      (by rw [card_pair htw])
  have hdisj12 : Disjoint (T.erase t) (gaps 3 F {t, w}) := disjoint_left.mpr fun t' ht' hg => by
    obtain ⟨ht't, ht'T⟩ := mem_erase.mp ht'
    have ht'w : t' ≠ w := fun e => hwnT (e ▸ ht'T)
    have hpetW : insert w T ∈ F := hpet w hwQ hwnT hwnZ
    have hc3 : (insert t' ({t, w} : Finset α)).card = 3 := by
      rw [card_insert_of_notMem (by simp [ht't, ht'w]), card_pair htw]
    have hsubW : insert t' ({t, w} : Finset α) ⊆ insert w T := fun i hi => by
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl
      · exact Or.inr ht'T
      · exact Or.inr htT
      · exact Or.inl rfl
    exact (mem_filter.mp hg).2.2 (mem_shadow.mpr ⟨hc3, insert w T, hpetW, hsubW⟩)
  have hG2_ge2 : 2 ≤ (gaps 3 F {t, w}).card := by
    have hmiss2 := ten_tight_all_pairs_miss_two ht h (by omega) (hTQ htT) hwQ htw
    have hsub : missingLink F t w ⊆ gaps 3 F {t, w} := fun i hi => by
      obtain ⟨hiQ, hit, hiw, hhole⟩ := in_missing.mp hi
      refine mem_filter.mpr ⟨hiQ, by simp [hit, hiw], ?_⟩
      have hns := (hole_iff (F := F) htw hit hiw).mp hhole
      have heq : insert i ({t, w} : Finset α) = {t, w, i} := by ext j; simp; tauto
      rwa [heq]
    exact hmiss2.trans (card_le_card hsub)
  have hG1_eq2 : (T.erase t).card = 2 := by have := card_erase_add_one htT; omega
  have hblk_ge4 : 4 ≤ (blocked F {z, t, w}).card := by
    have h1 := card_le_card (union_subset hG1 hG2)
    rw [card_union_of_disjoint hdisj12] at h1
    omega
  have hwc := width_count hsh
  omega

end VCShadow.Lubell

#print axioms VCShadow.Lubell.tight_gap_max_size_ge
#print axioms VCShadow.Lubell.tight_gap_max_size_one
#print axioms VCShadow.Lubell.tight_gap_max_size_two
#print axioms VCShadow.Lubell.twelve_tight_max_size
#print axioms VCShadow.Lubell.ten_tight_zt_width_le_three
