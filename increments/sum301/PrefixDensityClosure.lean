import Div3Collapse
import Window

/-!
# Prefix-density closure, unweighted minimal-stuck four-way equivalence,
and the sharp 0-or-positive missing-prefix dichotomy on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Unifies and strictly sharpens the prefix-tree reduction framework for OEIS A301743:

1. **Exact cumulative-deficit one-step stuck transfer (`S0_step_bound_sum`, `S1_step_bound_sum`)**:
   Improves the one-step minimal-stuck bounds by replacing `t * (rightDef P t).card` with the
   exact width-stratified sum `∑ d ∈ Finset.Icc 1 t, (rightDef P d).card`:
   - `(S0 P (t + 1)).card ≤ (S0 P t).card + (S1 P t).card + 9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card`
   - `(S1 P (t + 1)).card ≤ 9 + 9 * (S0 P t).card + 9 * (S1 P t).card + 81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card`

2. **Elimination of the `(n + 1)` weight (`sum_R_vanishing_of_R_vanishing`,
   `S0_vanishing_of_S1_and_unweighted_R`, `S1_vanishing_of_S0_and_unweighted_R`,
   `stuck_four_way_equivalence_unweighted`, `pos_density_stuck_four_way_equivalence`)**:
   Under `P 0`, right-truncation closure, and **unweighted** `R = o(A)` (`∀ L, ∃ N, ∀ n ≥ N, L * |R n| ≤ |A n|`),
   geometric growth `9 * |A t| ≤ |A (t + 1)|` forces `∑_{d = 1}^t |R d| = o(|A t|)`. Consequently,
   ALL FOUR vanishing conditions (`S0 = o(A)`, `S1 = o(A)`, `stBelow = o(A)`, `failedShiftBelow = o(A)`)
   are equivalent under unweighted `R = o(A)` alone, and in particular under **positive lower prefix density**
   (`∃ c > 0, ∀ n, 10^n ≤ c * |A n|`) alone!

3. **Monotone prefix density & eventual growth windows (`prefSet_card_mul_pow_le`,
   `missing_prefix_fraction_mono`, `pos_upper_density_iff_pos_lower_density`,
   `single_scale_missing_locks_all_larger`, `not_density_one_iff_eventual_pos_missing_density`,
   `R_vanishing_implies_eventual_growth_windows`, `pos_density_implies_eventual_growth_windows`,
   `density_one_implies_eventual_growth_windows`)**:
   - Prefix density `|A n| / 10^n` is monotone non-increasing, so positive upper density is equivalent to
     positive lower density, and any single scale with `> 1/L` missing prefixes locks in `> 1/L` missing
     prefixes at all larger scales.
   - Unweighted `R = o(A)` (and hence positive prefix density, and hence density-1) forces growth windows
     `2 * (10^k * |A n|) < 2 * |A (n + k)| + |A n|` at **every** sufficiently large `n`.

4. **End-to-end A301743 permutation closures and the sharp 0-or-positive dichotomy
   (`surjective_of_growth_and_failedShift`, `density_one_prefixes_implies_permutation`,
   `permutation_implies_all_prefixes_present`, `permutation_iff_density_one_prefixes`,
   `zero_or_positive_missing_prefix_dichotomy`, `S0_and_unweighted_R_implies_permutation`,
   `S1_and_unweighted_R_implies_permutation`, `pos_density_and_S0_implies_permutation`,
   `pos_density_and_S1_implies_permutation`)**:
   - **Exact equivalence**: OEIS A301743 is a permutation of `ℕ+` iff every `n`-digit prefix occurs
     post-seed (`∀ n, |A n| = 10^n`) iff post-seed prefixes have asymptotic density `1`.
   - **Sharp 0-or-positive dichotomy**: either A301743 is a permutation of `ℕ+` (0 missing prefixes at
     every length), OR there exist `L > 0` and `N` such that at **every** length `n ≥ N`, strictly more
     than `10^n / L` prefixes of length `n` never occur post-seed.
   - Four minimal 2-hypothesis permutation closures: `(S0 = o(A), R = o(A))`, `(S1 = o(A), R = o(A))`,
     `(pos prefix density, S0 = o(A))`, and `(pos prefix density, S1 = o(A))`.
-/

namespace Sum301.PrefixDensityClosure

open OMA.S_oeis_a301743
open Sum301
open Sum301.StuckTransfer
open Sum301.Div9AndDualStuck
open scoped Classical

/-- Post-seed decimal prefix predicate of a sequence `a : ℕ → ℕ`. -/
def postSeedPref (a : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse

private theorem postSeedPref_zero (a : ℕ → ℕ) : postSeedPref a 0 :=
  ⟨12, le_rfl, by simp⟩

private theorem postSeedPref_div (a : ℕ → ℕ) :
    ∀ x, postSeedPref a x → postSeedPref a (x / 10) := by
  intro x hx
  by_cases hx0 : x = 0
  · simpa [hx0] using hx
  obtain ⟨j, hj, hpre⟩ := hx
  have hcons : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) := by
    have eq := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (Nat.mod_lt x (by decide))
      (by
        by_cases hm : x % 10 = 0
        · right; omega
        · left; exact hm)
    rwa [Nat.mod_add_div] at eq
  refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
  rw [hcons, List.reverse_cons]
  exact ⟨_, rfl⟩

/-- Exact identification between `failedShiftBelow P n` and `Window.lean`'s failed-shift set `B n`. -/
theorem failedShiftBelow_eq_windowB (P : ℕ → Prop) (n : ℕ) :
    failedShiftBelow P n =
      (prefSet P n).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d)) := by
  ext y
  simp only [failedShiftBelow, prefSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hy_lt, d, hyP, _, hdy2, hno⟩
    exact ⟨⟨hy_lt, hyP⟩, d, hdy2, hno⟩
  · rintro ⟨⟨hy_lt, hyP⟩, d, hdy2, hno⟩
    refine ⟨hy_lt, d, hyP, ?_, hdy2, hno⟩
    by_contra! hlt
    rw [Nat.mod_eq_of_lt hlt] at hno
    exact hno hyP

/-! ### Part 1: Exact width-stratified cumulative-deficit stuck transfer -/

/-- **Width-stratified zero-ending minimal-stuck one-step bound**:
replaces `t * (rightDef0 P t).card` with `∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card`. -/
theorem S0_step_bound_sum (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    (S0 P (t + 1)).card ≤ (S0 P t).card + (S1 P t).card +
      9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card := by
  let Img0 := (S0 P t).image (fun y' => 10 * y')
  let Img1 := (S1 P t).image (fun y' => 10 * y')
  let ImgR := (Finset.Icc 1 t).biUnion (fun d =>
    (rightDef0 P d ×ˢ Finset.Ico 1 10).image
      (fun w => 10 * (10 ^ (d - 1) * w.2 + w.1 % 10 ^ (d - 1))))
  have hsub : S0 P (t + 1) ⊆ Img0 ∪ Img1 ∪ ImgR := by
    intro y hy
    obtain ⟨hy_rng, hy0, d, hyP, hdy1, hdy2, hmin⟩ := Finset.mem_filter.mp hy
    have hy_lt : y < 10 ^ (t + 1) := Finset.mem_range.mp hy_rng
    have hd_pos : 1 ≤ d := by
      by_contra! hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      simp at hdy1 hdy2
      omega
    have hd_le : d ≤ t := by
      by_contra! hgt
      have hpow : 10 ^ (t + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let y' := y / 10
    have hy_eq : y = 10 * y' := by dsimp only [y']; omega
    have hy'_lt : y' < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
    have hy'P : P y' := hdiv y hyP
    have hpow_d : 10 ^ d = 10 * 10 ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hpow_d1 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
    have hdy'1 : 10 ^ (d - 1) ≤ y' := by rw [hpow_d] at hdy1; omega
    have hdy'2 : y' < 10 ^ d := by rw [hpow_d1] at hdy2; omega
    by_cases hstuck : ∀ z' < y', z' % 10 ^ (d - 1) = y' % 10 ^ (d - 1) → ¬ P z'
    · have hy'St : isMinStuck P y' :=
        ⟨d - 1, hy'P, hdy'1, by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
      by_cases hy'0 : y' % 10 = 0
      · have hmem : y' ∈ S0 P t := by
          simp only [S0, Finset.mem_filter, Finset.mem_range]; exact ⟨hy'_lt, hy'0, hy'St⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y', hmem, hy_eq.symm⟩))
      · have hmem : y' ∈ S1 P t := by
          simp only [S1, Finset.mem_filter, Finset.mem_range]; exact ⟨hy'_lt, hy'0, hy'St⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y', hmem, hy_eq.symm⟩))
    · push Not at hstuck
      obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
      have hnotP : ¬ P (10 * z') := by
        have hlt : 10 * z' < y := by omega
        have hmod : (10 * z') % 10 ^ d = y % 10 ^ d := by
          rw [hy_eq, hpow_d, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hz'mod]
        exact hmin (10 * z') hlt hmod
      have hz'R : z' ∈ rightDef0 P d := by
        simp only [rightDef0, prefSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hz'lt.trans hdy'2, hz'P⟩, hnotP⟩
      let c := y' / 10 ^ (d - 1)
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hc10 : c < 10 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
      have hy'_decomp : 10 ^ (d - 1) * c + z' % 10 ^ (d - 1) = y' := by
        rw [hz'mod]
        exact Nat.div_add_mod y' (10 ^ (d - 1))
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
        Finset.mem_image.mpr ⟨(z', c), Finset.mem_product.mpr ⟨hz'R, Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩, ?_⟩⟩)
      dsimp only
      rw [hy'_decomp, hy_eq]
  have hImg0 : Img0.card ≤ (S0 P t).card := Finset.card_image_le
  have hImg1 : Img1.card ≤ (S1 P t).card := Finset.card_image_le
  have hImgR : ImgR.card ≤ 9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]
    have h9 : 10 - 1 = 9 := by decide
    rw [h9, Nat.mul_comm]
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- **Width-stratified nonzero-ending minimal-stuck one-step bound**:
replaces `t * (rightDef P t).card` with `∑ d ∈ Finset.Icc 1 t, (rightDef P d).card`. -/
theorem S1_step_bound_sum (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    (S1 P (t + 1)).card ≤ 9 + 9 * (S0 P t).card + 9 * (S1 P t).card +
      81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card := by
  let ImgBase := Finset.Ico 1 10
  let Img0 := (S0 P t ×ˢ Finset.Ico 1 10).image (fun w => 10 * w.1 + w.2)
  let Img1 := (S1 P t ×ˢ Finset.Ico 1 10).image (fun w => 10 * w.1 + w.2)
  let ImgR := (Finset.Icc 1 t).biUnion (fun d =>
    ((rightDef P d ×ˢ Finset.Ico 1 10) ×ˢ Finset.Ico 1 10).image
      (fun w => 10 * (10 ^ (d - 1) * w.1.2 + w.1.1 % 10 ^ (d - 1)) + w.2))
  have hsub : S1 P (t + 1) ⊆ (ImgBase ∪ Img0) ∪ (Img1 ∪ ImgR) := by
    intro y hy
    obtain ⟨hy_rng, hy_nz, d, hyP, hdy1, hdy2, hmin⟩ := Finset.mem_filter.mp hy
    have hy_lt : y < 10 ^ (t + 1) := Finset.mem_range.mp hy_rng
    by_cases hd0 : d = 0
    · subst hd0
      have hy_mem : y ∈ ImgBase := by
        simp only [ImgBase, Finset.mem_Ico]
        simp only [pow_zero] at hdy1 hdy2
        exact ⟨hdy1, hdy2⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hy_mem)
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ t := by
      by_contra! hgt
      have hpow : 10 ^ (t + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let y' := y / 10
    let b := y % 10
    have hy_eq : y = 10 * y' + b := by dsimp only [y', b]; omega
    have hb1 : 1 ≤ b := by dsimp only [b]; omega
    have hb10 : b < 10 := Nat.mod_lt y (by decide)
    have hb_mem : b ∈ Finset.Ico 1 10 := Finset.mem_Ico.mpr ⟨hb1, hb10⟩
    have hy'_lt : y' < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
    have hy'P : P y' := hdiv y hyP
    have hpow_d : 10 ^ d = 10 * 10 ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hpow_d1 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
    have hdy'1 : 10 ^ (d - 1) ≤ y' := by rw [hpow_d] at hdy1; omega
    have hdy'2 : y' < 10 ^ d := by rw [hpow_d1] at hdy2; omega
    by_cases hstuck : ∀ z' < y', z' % 10 ^ (d - 1) = y' % 10 ^ (d - 1) → ¬ P z'
    · have hy'St : isMinStuck P y' :=
        ⟨d - 1, hy'P, hdy'1, by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
      by_cases hy'0 : y' % 10 = 0
      · have hmem : y' ∈ S0 P t := by
          simp only [S0, Finset.mem_filter, Finset.mem_range]; exact ⟨hy'_lt, hy'0, hy'St⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(y', b), Finset.mem_product.mpr ⟨hmem, hb_mem⟩, hy_eq.symm⟩))
      · have hmem : y' ∈ S1 P t := by
          simp only [S1, Finset.mem_filter, Finset.mem_range]; exact ⟨hy'_lt, hy'0, hy'St⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(y', b), Finset.mem_product.mpr ⟨hmem, hb_mem⟩, hy_eq.symm⟩))
    · push Not at hstuck
      obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
      have hnotP : ¬ P (10 * z' + b) := by
        have hlt : 10 * z' + b < y := by omega
        have hmod : (10 * z' + b) % 10 ^ d = y % 10 ^ d := by
          have hrem_z : 10 * (z' % 10 ^ (d - 1)) + b < 10 ^ d := by
            have h1 : z' % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ (by positivity)
            omega
          have hrem_y : 10 * (y' % 10 ^ (d - 1)) + b < 10 ^ d := by
            have h1 : y' % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ (by positivity)
            omega
          have hdec_z : 10 * z' + b =
              10 ^ d * (z' / 10 ^ (d - 1)) + (10 * (z' % 10 ^ (d - 1)) + b) := by
            have hd' := Nat.div_add_mod z' (10 ^ (d - 1))
            rw [hpow_d]
            linarith
          have hdec_y : y =
              10 ^ d * (y' / 10 ^ (d - 1)) + (10 * (y' % 10 ^ (d - 1)) + b) := by
            have hd' := Nat.div_add_mod y' (10 ^ (d - 1))
            rw [hy_eq, hpow_d]
            linarith
          rw [hdec_z, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_z,
            hdec_y, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_y, hz'mod]
        exact hmin (10 * z' + b) hlt hmod
      have hz'R : z' ∈ rightDef P d := by
        simp only [rightDef, prefSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hz'lt.trans hdy'2, hz'P⟩, b, hb10, hnotP⟩
      let c := y' / 10 ^ (d - 1)
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hc10 : c < 10 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
      have hy'_decomp : 10 ^ (d - 1) * c + z' % 10 ^ (d - 1) = y' := by
        rw [hz'mod]
        exact Nat.div_add_mod y' (10 ^ (d - 1))
      refine Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
          Finset.mem_image.mpr ⟨((z', c), b),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hz'R, Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩, hb_mem⟩,
            ?_⟩⟩))
      dsimp only
      rw [hy'_decomp, hy_eq]
  have hBase : ImgBase.card = 9 := by simp [ImgBase]
  have hImg0 : Img0.card ≤ 9 * (S0 P t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; exact le_of_eq (by ring)
  have hImg1 : Img1.card ≤ 9 * (S1 P t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; exact le_of_eq (by ring)
  have hImgR : ImgR.card ≤ 81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Nat.card_Ico]
    have h9 : 10 - 1 = 9 := by decide
    rw [h9]
    exact le_of_eq (by ring)
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  omega

/-! ### Part 2: Elimination of the `(n + 1)` weight from stuck transfer -/

private theorem id_le_pow_nine (k : ℕ) : k ≤ 9 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by decide)
    omega

/-- **Unweighted `R = o(A)` forces cumulative `∑_{d = 1}^t |R d| = o(|A t|)`**:
because `R = o(A)` implies exponential growth `9 * |A t| ≤ |A (t + 1)|`, the geometric series of
`|A d|` collapses to `9/8 * |A t|`, eliminating any `(n + 1)` weight factor. -/
theorem sum_R_vanishing_of_R_vanishing (P : ℕ → Prop) (h0 : P 0)
    (hR : ∀ M, ∃ N, ∀ n ≥ N, M * (rightDef P n).card ≤ (prefSet P n).card) :
    ∀ L, ∃ N, ∀ t ≥ N, L * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card ≤ (prefSet P t).card := by
  obtain ⟨N0, hN0⟩ := hR 20
  have hgrow : ∀ t ≥ N0, 9 * (prefSet P t).card ≤ (prefSet P (t + 1)).card := by
    intro t ht
    have hRt := hN0 t ht
    have hsand := A_succ_add_ten_R_ge P t
    omega
  have hAN0_pos : 1 ≤ (prefSet P N0).card := by
    have hmem : 0 ∈ prefSet P N0 := by
      simp only [prefSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hpow9 : ∀ k, 9 ^ k ≤ (prefSet P (N0 + k)).card := by
    intro k
    induction k with
    | zero => simpa using hAN0_pos
    | succ k ih =>
      have hg := hgrow (N0 + k) (by omega)
      calc
        9 ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ']
        _ ≤ 9 * (prefSet P (N0 + k)).card := Nat.mul_le_mul_left 9 ih
        _ ≤ (prefSet P (N0 + (k + 1))).card := by simpa [Nat.add_assoc] using hg
  have hsumA : ∀ k, 8 * ∑ d ∈ Finset.Icc N0 (N0 + k), (prefSet P d).card ≤
      9 * (prefSet P (N0 + k)).card := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      omega
    | succ k ih =>
      have hIcc : Finset.Icc N0 (N0 + (k + 1)) =
          insert (N0 + (k + 1)) (Finset.Icc N0 (N0 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N0 + (k + 1) ∉ Finset.Icc N0 (N0 + k) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, Nat.mul_add]
      have hg := hgrow (N0 + k) (by omega)
      have hg' : 9 * (prefSet P (N0 + k)).card ≤ (prefSet P (N0 + (k + 1))).card := by
        simpa [Nat.add_assoc] using hg
      omega
  intro L
  let L' := max L 1
  obtain ⟨N1, hN1⟩ := hR (4 * L')
  let N2 := max N0 N1
  let C := ∑ d ∈ Finset.range N2, (rightDef P d).card
  refine ⟨N2 + 2 * L' * C, fun t ht => ?_⟩
  have hsub : Finset.Icc 1 t ⊆ Finset.range N2 ∪ Finset.Icc N2 t := by
    intro d hd
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_range] at hd ⊢
    omega
  have hsplit : ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card ≤
      C + ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun d => (rightDef P d).card) hsub
    have hdisj : Disjoint (Finset.range N2) (Finset.Icc N2 t) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_range, Finset.mem_Icc] at hd1 hd2; omega
    have h2 : ∑ d ∈ Finset.range N2 ∪ Finset.Icc N2 t, (rightDef P d).card =
        (∑ d ∈ Finset.range N2, (rightDef P d).card) +
        ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card := Finset.sum_union hdisj
    exact h1.trans (le_of_eq h2)
  have hhead : 2 * L' * C ≤ (prefSet P t).card := by
    have htN0 : N0 ≤ t := by dsimp only [N2] at ht; omega
    have hpow := hpow9 (t - N0)
    rw [Nat.add_sub_of_le htN0] at hpow
    have hle1 : 2 * L' * C ≤ t - N0 := by dsimp only [N2] at ht; omega
    exact hle1.trans ((id_le_pow_nine (t - N0)).trans hpow)
  have htail : 2 * L' * ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card ≤ (prefSet P t).card := by
    have h1 : 4 * L' * ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card ≤
        ∑ d ∈ Finset.Icc N2 t, (prefSet P d).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      have hd1 : N1 ≤ d := (le_max_right N0 N1).trans (Finset.mem_Icc.mp hd).1
      exact hN1 d hd1
    have hsubA : Finset.Icc N2 t ⊆ Finset.Icc N0 t := by
      intro d hd
      simp only [Finset.mem_Icc] at hd ⊢
      exact ⟨(le_max_left N0 N1).trans hd.1, hd.2⟩
    have h2 := Finset.sum_le_sum_of_subset hsubA (f := fun d => (prefSet P d).card)
    have htN0 : N0 ≤ t := by dsimp only [N2] at ht; omega
    have h3 := hsumA (t - N0)
    rw [Nat.add_sub_of_le htN0] at h3
    have h4 : 8 * (4 * L' * ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card) ≤
        9 * (prefSet P t).card := (Nat.mul_le_mul_left 8 (h1.trans h2)).trans h3
    have h16 : 8 * (4 * L' * ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card) =
        16 * (2 * L' * ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card) := by ring
    omega
  have hL_le : L ≤ L' := le_max_left L 1
  have hmul : 2 * L' * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card ≤
      2 * L' * C + 2 * L' * ∑ d ∈ Finset.Icc N2 t, (rightDef P d).card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (2 * L') hsplit
  have h2L' : 2 * L' * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card =
      2 * (L' * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card) := by ring
  have hL'bound : L' * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card ≤ (prefSet P t).card := by omega
  exact (Nat.mul_le_mul_right _ hL_le).trans hL'bound

/-- **Unweighted `S1 = o(A) ∧ R = o(A) → S0 = o(A)`**:
drops the `(n + 1)` weight factor from `S0_vanishing_of_S1_and_R`. -/
theorem S0_vanishing_of_S1_and_unweighted_R (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (h0 : P 0)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card)
    (hR : ∀ L, ∃ N, ∀ n ≥ N, L * (rightDef P n).card ≤ (prefSet P n).card) :
    ∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card := by
  have hSumR := sum_R_vanishing_of_R_vanishing P h0 hR
  intro L
  let L' := max L 1
  obtain ⟨N1, hN1⟩ := hS1 (8 * L')
  obtain ⟨N2, hN2⟩ := hSumR (72 * L')
  obtain ⟨N3, hN3⟩ := hR 20
  let N0 := max (max N1 N2) N3
  have hAN0_pos : 1 ≤ (prefSet P N0).card := by
    have hmem : 0 ∈ prefSet P N0 := by
      simp only [prefSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hA_grow : ∀ t ≥ N0, 5 * (prefSet P t).card ≤ (prefSet P (t + 1)).card := by
    intro t ht
    have hRt := hN3 t ((le_max_right (max N1 N2) N3).trans ht)
    have hsand := A_succ_add_ten_R_ge P t
    omega
  have hA_pow : ∀ k, 5 ^ k ≤ (prefSet P (N0 + k)).card := by
    intro k
    induction k with
    | zero => simpa using hAN0_pos
    | succ k ih =>
      have hg := hA_grow (N0 + k) (by omega)
      calc
        5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ']
        _ ≤ 5 * (prefSet P (N0 + k)).card := Nat.mul_le_mul_left 5 ih
        _ ≤ (prefSet P (N0 + (k + 1))).card := by simpa [Nat.add_assoc] using hg
  have hS0_ind : ∀ k, 4 * L' * (S0 P (N0 + k)).card ≤
      4 * L' * (S0 P N0).card + (prefSet P (N0 + k)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let t := N0 + k
      have hstep := S0_step_bound_sum P hdiv t
      have hR0le : ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card ≤
          ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card :=
        Finset.sum_le_sum (fun d _ => rightDef0_le_rightDef P d)
      have hS1t := hN1 t (by dsimp only [t, N0]; omega)
      have hSumRt := hN2 t (by dsimp only [t, N0]; omega)
      have hg := hA_grow t (by omega)
      have h9R : 8 * L' * (9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) ≤ (prefSet P t).card := by
        have h1 : 8 * L' * (9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) ≤
            72 * L' * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card := by
          have := Nat.mul_le_mul_left (72 * L') hR0le
          have heq : 8 * L' * (9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) =
              72 * L' * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card := by ring
          omega
        exact h1.trans hSumRt
      have h4_inc : 4 * L' * ((S1 P t).card + 9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) ≤
          (prefSet P t).card := by
        have hdist : 4 * L' * ((S1 P t).card + 9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) =
            4 * L' * (S1 P t).card + 4 * L' * (9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) := by ring
        have h8s : 8 * L' * (S1 P t).card = 2 * (4 * L' * (S1 P t).card) := by ring
        have h8r : 8 * L' * (9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) =
            2 * (4 * L' * (9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card)) := by ring
        omega
      have h4_step : 4 * L' * (S0 P (t + 1)).card ≤
          4 * L' * (S0 P t).card + (prefSet P t).card := by
        have hmul := Nat.mul_le_mul_left (4 * L') hstep
        have hdist : 4 * L' * ((S0 P t).card + (S1 P t).card +
              9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) =
            4 * L' * (S0 P t).card +
            4 * L' * ((S1 P t).card + 9 * ∑ d ∈ Finset.Icc 1 t, (rightDef0 P d).card) := by ring
        omega
      change 4 * L' * (S0 P t).card ≤ 4 * L' * (S0 P N0).card + (prefSet P t).card at ih
      have heq_t : N0 + (k + 1) = t + 1 := by omega
      rw [heq_t]
      omega
  refine ⟨N0 + 4 * L' * (S0 P N0).card, fun n hn => ?_⟩
  let k := n - N0
  have hn_eq : N0 + k = n := by omega
  have hk_ge : 4 * L' * (S0 P N0).card ≤ k := by omega
  have h5k : k ≤ 5 ^ k := by
    clear * -
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ']
      have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow _ _ (by decide)
      omega
  have hinit : 4 * L' * (S0 P N0).card ≤ (prefSet P n).card := by
    rw [← hn_eq]
    exact hk_ge.trans (h5k.trans (hA_pow k))
  have hind := hS0_ind k
  rw [hn_eq] at hind
  have hL_le : L ≤ L' := le_max_left L 1
  have hLmul : 4 * L * (S0 P n).card ≤ 4 * L' * (S0 P n).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hL_le)
  have h4 : 4 * (L * (S0 P n).card) = 4 * L * (S0 P n).card := by ring
  omega

private theorem pow_18_le_pow_19_tail (M : ℕ) : ∃ K, ∀ k ≥ K, M * 18 ^ k ≤ 19 ^ k := by
  have hstep : 18 ^ 13 * 2 ≤ 19 ^ 13 := by decide
  have hpow : ∀ m, 2 ^ m * 18 ^ (13 * m) ≤ 19 ^ (13 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul := Nat.mul_le_mul ih hstep
      have hL : 2 ^ m * 18 ^ (13 * m) * (18 ^ 13 * 2) = 2 ^ (m + 1) * 18 ^ (13 * (m + 1)) := by
        rw [pow_succ', Nat.mul_add, pow_add]; ring
      have hR : 19 ^ (13 * m) * 19 ^ 13 = 19 ^ (13 * (m + 1)) := by
        rw [Nat.mul_add, pow_add]
      rw [hL, hR] at hmul
      exact hmul
  have hle_two : M ≤ 2 ^ M := by
    clear * -
    induction M with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      omega
  refine ⟨13 * M, fun k hk => ?_⟩
  let r := k - 13 * M
  have hk_eq : 13 * M + r = k := by omega
  rw [← hk_eq, pow_add, pow_add]
  have h1 : M * 18 ^ (13 * M) ≤ 19 ^ (13 * M) :=
    (Nat.mul_le_mul_right _ hle_two).trans (hpow M)
  have h2 : 18 ^ r ≤ 19 ^ r := Nat.pow_le_pow_left (by decide) r
  calc
    M * (18 ^ (13 * M) * 18 ^ r) = (M * 18 ^ (13 * M)) * 18 ^ r := by ring
    _ ≤ 19 ^ (13 * M) * 19 ^ r := Nat.mul_le_mul h1 h2

/-- **Unweighted `S0 = o(A) ∧ R = o(A) → S1 = o(A)`**:
drops the `(n + 1)` weight factor from `S0_and_R_vanishing_implies_S1_vanishing`. -/
theorem S1_vanishing_of_S0_and_unweighted_R (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (h0 : P 0)
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card)
    (hR : ∀ L, ∃ N, ∀ n ≥ N, L * (rightDef P n).card ≤ (prefSet P n).card) :
    ∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card := by
  have hSumR := sum_R_vanishing_of_R_vanishing P h0 hR
  intro L
  let L' := max (2 * L) 1
  have hL' : 1 ≤ L' := le_max_right (2 * L) 1
  obtain ⟨N1, hN1⟩ := hS0 (54 * L')
  obtain ⟨N2, hN2⟩ := hSumR (486 * L')
  obtain ⟨N3, hN3⟩ := hR 20
  let N_base := max (max N1 N2) N3
  have hA_grow_base : ∀ t ≥ N_base, 19 * (prefSet P t).card ≤ 2 * (prefSet P (t + 1)).card := by
    intro t ht
    have hRt := hN3 t ((le_max_right (max N1 N2) N3).trans ht)
    have hsand := A_succ_add_ten_R_ge P t
    omega
  have hA_base_pos : 1 ≤ (prefSet P N_base).card := by
    have hmem : 0 ∈ prefSet P N_base := by
      simp only [prefSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hA_ge_pow9 : ∀ k, 9 ^ k ≤ (prefSet P (N_base + k)).card := by
    intro k
    induction k with
    | zero => simpa using hA_base_pos
    | succ k ih =>
      have hg := hA_grow_base (N_base + k) (by omega)
      have h9 : 9 * (prefSet P (N_base + k)).card ≤ (prefSet P (N_base + k + 1)).card := by omega
      calc
        9 ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ']
        _ ≤ 9 * (prefSet P (N_base + k)).card := Nat.mul_le_mul_left 9 ih
        _ ≤ (prefSet P (N_base + (k + 1))).card := by simpa [Nat.add_assoc] using h9
  let N0 := N_base + 54 * L'
  have hA_ge_54 : ∀ t ≥ N0, 54 * L' ≤ (prefSet P t).card := by
    intro t ht
    have hle1 : 54 * L' ≤ t - N_base := by dsimp only [N0] at ht; omega
    have hge := hA_ge_pow9 (t - N_base)
    rw [Nat.add_sub_of_le (by dsimp only [N0] at ht; omega)] at hge
    exact hle1.trans ((id_le_pow_nine (t - N_base)).trans hge)
  have hA_grow : ∀ t ≥ N0, 19 * (prefSet P t).card ≤ 2 * (prefSet P (t + 1)).card :=
    fun t ht => hA_grow_base t (by dsimp only [N0] at ht; omega)
  have hAN0_pos : 1 ≤ (prefSet P N0).card := le_trans (by omega) (hA_ge_54 N0 le_rfl)
  have hA_19 : ∀ k, 19 ^ k ≤ 2 ^ k * (prefSet P (N0 + k)).card := by
    intro k
    induction k with
    | zero => simpa using hAN0_pos
    | succ k ih =>
      have hg := hA_grow (N0 + k) (by omega)
      calc
        19 ^ (k + 1) = 19 * 19 ^ k := by rw [pow_succ']
        _ ≤ 19 * (2 ^ k * (prefSet P (N0 + k)).card) := Nat.mul_le_mul_left 19 ih
        _ = 2 ^ k * (19 * (prefSet P (N0 + k)).card) := by ring
        _ ≤ 2 ^ k * (2 * (prefSet P (N0 + k + 1)).card) := Nat.mul_le_mul_left (2 ^ k) hg
        _ = 2 ^ (k + 1) * (prefSet P (N0 + (k + 1))).card := by
          rw [pow_succ', Nat.add_assoc]; ring
  have hS1_ind : ∀ k, 2 * L' * (S1 P (N0 + k)).card ≤
      9 ^ k * (2 * L' * (S1 P N0).card) + 2 * (prefSet P (N0 + k)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let t := N0 + k
      have hstep := S1_step_bound_sum P hdiv t
      have hS0t := hN1 t (by dsimp only [t, N0, N_base]; omega)
      have hSumRt := hN2 t (by dsimp only [t, N0, N_base]; omega)
      have hg := hA_grow t (by omega)
      have h54t := hA_ge_54 t (by omega)
      have h9_le : 3 * (2 * L' * 9) ≤ (prefSet P t).card := by omega
      have hS0_le : 3 * (2 * L' * (9 * (S0 P t).card)) ≤ (prefSet P t).card := by
        have heq : 3 * (2 * L' * (9 * (S0 P t).card)) = 54 * L' * (S0 P t).card := by ring
        omega
      have hR_le : 3 * (2 * L' * (81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card)) ≤
          (prefSet P t).card := by
        have heq : 3 * (2 * L' * (81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card)) =
            486 * L' * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card := by ring
        omega
      have hcomb : 2 * L' * (9 + 9 * (S0 P t).card +
          81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card) ≤ (prefSet P t).card := by
        have hcd : 2 * L' * (9 + 9 * (S0 P t).card +
              81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card) =
            2 * L' * 9 + 2 * L' * (9 * (S0 P t).card) +
            2 * L' * (81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card) := by ring
        omega
      have hmul := Nat.mul_le_mul_left (2 * L') hstep
      have h9ih := Nat.mul_le_mul_left 9 ih
      change 9 * (2 * L' * (S1 P t).card) ≤
        9 * (9 ^ k * (2 * L' * (S1 P N0).card) + 2 * (prefSet P t).card) at h9ih
      have hpow9 : 9 * (9 ^ k * (2 * L' * (S1 P N0).card)) =
          9 ^ (k + 1) * (2 * L' * (S1 P N0).card) := by rw [pow_succ']; ring
      have h9ih_dist : 9 * (9 ^ k * (2 * L' * (S1 P N0).card) + 2 * (prefSet P t).card) =
          9 ^ (k + 1) * (2 * L' * (S1 P N0).card) + 18 * (prefSet P t).card := by
        rw [Nat.mul_add, hpow9]; ring
      have h19 : 19 * (prefSet P t).card ≤ 2 * (prefSet P (t + 1)).card := hg
      have heq_t : N0 + (k + 1) = t + 1 := by omega
      rw [heq_t]
      have hdist : 2 * L' * (9 + 9 * (S0 P t).card + 9 * (S1 P t).card +
            81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card) =
          9 * (2 * L' * (S1 P t).card) +
          2 * L' * (9 + 9 * (S0 P t).card +
            81 * ∑ d ∈ Finset.Icc 1 t, (rightDef P d).card) := by ring
      omega
  let M0 := 2 * L' * (S1 P N0).card
  obtain ⟨K, hK⟩ := pow_18_le_pow_19_tail M0
  refine ⟨N0 + K, fun n hn => ?_⟩
  let k := n - N0
  have hn_eq : N0 + k = n := by omega
  have hkK : K ≤ k := by omega
  rw [← hn_eq]
  have hind := hS1_ind k
  have h2k_ind := Nat.mul_le_mul_left (2 ^ k) hind
  have h18k : 2 ^ k * (9 ^ k * M0) = M0 * 18 ^ k := by
    have : 2 ^ k * 9 ^ k = 18 ^ k := by rw [← mul_pow]; rfl
    calc
      2 ^ k * (9 ^ k * M0) = M0 * (2 ^ k * 9 ^ k) := by ring
      _ = M0 * 18 ^ k := by rw [this]
  have hA19 := hA_19 k
  have hMK := hK k hkK
  have hscaled : 2 ^ k * (2 * L' * (S1 P (N0 + k)).card) ≤
      2 ^ k * (3 * (prefSet P (N0 + k)).card) := by
    have hdist : 2 ^ k * (9 ^ k * M0 + 2 * (prefSet P (N0 + k)).card) =
        M0 * 18 ^ k + 2 ^ k * (2 * (prefSet P (N0 + k)).card) := by
      rw [Nat.mul_add, h18k]
    have h3 : 2 ^ k * (prefSet P (N0 + k)).card + 2 ^ k * (2 * (prefSet P (N0 + k)).card) =
        2 ^ k * (3 * (prefSet P (N0 + k)).card) := by ring
    change 2 ^ k * (2 * L' * (S1 P (N0 + k)).card) ≤
      2 ^ k * (9 ^ k * M0 + 2 * (prefSet P (N0 + k)).card) at h2k_ind
    omega
  have hcancel : 2 * L' * (S1 P (N0 + k)).card ≤ 3 * (prefSet P (N0 + k)).card :=
    Nat.le_of_mul_le_mul_left hscaled (by positivity)
  have h2L : 2 * L ≤ L' := le_max_left (2 * L) 1
  have h4L : 4 * L * (S1 P (N0 + k)).card ≤ 2 * L' * (S1 P (N0 + k)).card :=
    Nat.mul_le_mul_right _ (by omega)
  have h4L_eq : 4 * (L * (S1 P (N0 + k)).card) = 4 * L * (S1 P (N0 + k)).card := by ring
  omega

/-- **Unweighted four-way equivalence of minimal-stuck and failed-shift vanishing**:
under `P 0`, right-truncation closure, and **unweighted** `R = o(A)` alone,
`S0 = o(A) ↔ S1 = o(A) ↔ stBelow = o(A) ↔ failedShiftBelow = o(A)`! -/
theorem stuck_four_way_equivalence_unweighted (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (h0 : P 0)
    (hR : ∀ L, ∃ N, ∀ n ≥ N, L * (rightDef P n).card ≤ (prefSet P n).card) :
    ((∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card)) ∧
    ((∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card)) ∧
    ((∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (failedShiftBelow P n).card ≤ (prefSet P n).card)) := by
  have hS0_iff_S1 :
      (∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card) ↔
      (∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card) :=
    ⟨fun h => S1_vanishing_of_S0_and_unweighted_R P hdiv h0 h hR,
     fun h => S0_vanishing_of_S1_and_unweighted_R P hdiv h0 h hR⟩
  have hS1_iff_st :
      (∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card) ↔
      (∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card) := by
    constructor
    · intro hS1 L
      have hS0 := hS0_iff_S1.mpr hS1
      obtain ⟨N0, hN0⟩ := hS0 (2 * L)
      obtain ⟨N1, hN1⟩ := hS1 (2 * L)
      refine ⟨max N0 N1, fun n hn => ?_⟩
      have hst := stBelow_eq_S0_add_S1 P n
      have h0n := hN0 n ((le_max_left N0 N1).trans hn)
      have h1n := hN1 n ((le_max_right N0 N1).trans hn)
      have hmul : 2 * (L * (stBelow P n).card) =
          2 * L * (S0 P n).card + 2 * L * (S1 P n).card := by rw [hst]; ring
      omega
    · intro hst L
      obtain ⟨N, hN⟩ := hst L
      refine ⟨N, fun n hn => ?_⟩
      have hle : (S1 P n).card ≤ (stBelow P n).card := by rw [stBelow_eq_S0_add_S1]; omega
      exact (Nat.mul_le_mul_left L hle).trans (hN n hn)
  have hst_iff_fs :
      (∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card) ↔
      (∀ L, ∃ N, ∀ n ≥ N, L * (failedShiftBelow P n).card ≤ (prefSet P n).card) := by
    constructor
    · intro hst L
      obtain ⟨N, hN⟩ := hst (9 * L)
      refine ⟨N, fun n hn => ?_⟩
      calc
        L * (failedShiftBelow P n).card ≤ L * (9 * (stBelow P n).card) :=
          Nat.mul_le_mul_left L (failedShiftBelow_le_nine_mul_stBelow P n)
        _ = 9 * L * (stBelow P n).card := by ring
        _ ≤ (prefSet P n).card := hN n hn
    · intro hfs L
      obtain ⟨N, hN⟩ := hfs L
      refine ⟨N, fun n hn => ?_⟩
      exact (Nat.mul_le_mul_left L (stBelow_le_failedShiftBelow P n)).trans (hN n hn)
  exact ⟨hS0_iff_S1, hS1_iff_st, hst_iff_fs⟩

/-- **Positive lower prefix density triggers the full four-way stuck equivalence**:
under `P 0`, right-truncation closure, and `∀ n, 10^n ≤ c * (prefSet P n).card`,
`S0 = o(A) ↔ S1 = o(A) ↔ stBelow = o(A) ↔ failedShiftBelow = o(A)`. -/
theorem pos_density_stuck_four_way_equivalence (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (h0 : P 0)
    {c : ℕ} (hdens : ∀ t, 10 ^ t ≤ c * (prefSet P t).card) :
    ((∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card)) ∧
    ((∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card)) ∧
    ((∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (failedShiftBelow P n).card ≤ (prefSet P n).card)) :=
  stuck_four_way_equivalence_unweighted P hdiv h0 (pos_density_implies_R_vanishing P hdiv hdens)

/-! ### Part 3: Monotone prefix density and eventual growth windows -/

/-- Monotonicity of prefix density: for any right-truncation-closed `P` and `m ≤ n`,
`(prefSet P n).card ≤ 10 ^ (n - m) * (prefSet P m).card`. -/
theorem prefSet_card_mul_pow_le (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {m n : ℕ} (hmn : m ≤ n) :
    (prefSet P n).card ≤ 10 ^ (n - m) * (prefSet P m).card := by
  let k := n - m
  have hnk : m + k = n := by omega
  rw [← hnk, Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := A_succ_add_R_le P hdiv (m + k)
    have h10 : (prefSet P (m + (k + 1))).card ≤ 10 * (prefSet P (m + k)).card := by
      have : m + (k + 1) = (m + k) + 1 := by omega
      rw [this]; omega
    calc
      (prefSet P (m + (k + 1))).card ≤ 10 * (prefSet P (m + k)).card := h10
      _ ≤ 10 * (10 ^ k * (prefSet P m).card) := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (k + 1) * (prefSet P m).card := by rw [pow_succ', Nat.mul_assoc]

/-- The missing-prefix fraction `1 - |A n| / 10^n` is monotone non-decreasing:
for `m ≤ n`, `10 ^ (n - m) * (10 ^ m - (prefSet P m).card) ≤ 10 ^ n - (prefSet P n).card`. -/
theorem missing_prefix_fraction_mono (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {m n : ℕ} (hmn : m ≤ n) :
    10 ^ (n - m) * (10 ^ m - (prefSet P m).card) ≤ 10 ^ n - (prefSet P n).card := by
  have hAm_le : (prefSet P m).card ≤ 10 ^ m := by
    simpa [prefSet] using Finset.card_filter_le (Finset.range (10 ^ m)) P
  have hAn_le : (prefSet P n).card ≤ 10 ^ n := by
    simpa [prefSet] using Finset.card_filter_le (Finset.range (10 ^ n)) P
  have hmono := prefSet_card_mul_pow_le P hdiv hmn
  have hpow : 10 ^ (n - m) * 10 ^ m = 10 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hsplit : 10 ^ (n - m) * (10 ^ m - (prefSet P m).card) +
      10 ^ (n - m) * (prefSet P m).card = 10 ^ n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hAm_le, hpow]
  omega

/-- Positive upper prefix density is equivalent to positive lower prefix density. -/
theorem pos_upper_density_iff_pos_lower_density (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) :
    (∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (prefSet P n).card) ↔
    (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet P n).card) := by
  constructor
  · rintro ⟨c, hc, hup⟩
    refine ⟨c, hc, fun m => ?_⟩
    obtain ⟨n, hmn, hcn⟩ := hup m
    have hmono := prefSet_card_mul_pow_le P hdiv hmn
    have h1 : 10 ^ (n - m) * 10 ^ m ≤ 10 ^ (n - m) * (c * (prefSet P m).card) := by
      calc
        10 ^ (n - m) * 10 ^ m = 10 ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
        _ ≤ c * (prefSet P n).card := hcn
        _ ≤ c * (10 ^ (n - m) * (prefSet P m).card) := Nat.mul_le_mul_left c hmono
        _ = 10 ^ (n - m) * (c * (prefSet P m).card) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  · rintro ⟨c, hc, hlo⟩
    exact ⟨c, hc, fun N => ⟨N, le_rfl, hlo N⟩⟩

/-- **Single-scale missing-prefix lock**:
if a SINGLE width `m` has strictly more than `10^m / L` missing prefixes, then EVERY larger
width `n ≥ m` has strictly more than `10^n / L` missing prefixes. -/
theorem single_scale_missing_locks_all_larger (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {m L : ℕ} (hm : 10 ^ m < L * (10 ^ m - (prefSet P m).card)) :
    ∀ n ≥ m, 10 ^ n < L * (10 ^ n - (prefSet P n).card) := by
  intro n hmn
  have hmono := missing_prefix_fraction_mono P hdiv hmn
  have h1 : 10 ^ (n - m) * 10 ^ m < 10 ^ (n - m) * (L * (10 ^ m - (prefSet P m).card)) :=
    Nat.mul_lt_mul_of_pos_left hm (by positivity)
  have h2 : 10 ^ (n - m) * 10 ^ m = 10 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have h3 : 10 ^ (n - m) * (L * (10 ^ m - (prefSet P m).card)) ≤
      L * (10 ^ n - (prefSet P n).card) := by
    calc
      10 ^ (n - m) * (L * (10 ^ m - (prefSet P m).card)) =
          L * (10 ^ (n - m) * (10 ^ m - (prefSet P m).card)) := by ring
      _ ≤ L * (10 ^ n - (prefSet P n).card) := Nat.mul_le_mul_left L hmono
  omega

/-- **Exact negation of density-1**:
a right-truncation-closed predicate `P` fails to have asymptotic density `1` iff there exist
`L > 0` and `N` such that at EVERY width `n ≥ N`, strictly more than `10^n / L` prefixes are missing. -/
theorem not_density_one_iff_eventual_pos_missing_density (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) :
    (¬ ∀ L, ∃ N, ∀ n ≥ N, L * (10 ^ n - (prefSet P n).card) ≤ 10 ^ n) ↔
    (∃ L > 0, ∃ N, ∀ n ≥ N, 10 ^ n < L * (10 ^ n - (prefSet P n).card)) := by
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨L, hL⟩ := hnot
    obtain ⟨m, _, hm⟩ := hL 0
    have hLpos : 0 < L := by
      by_contra! hL0
      have : L = 0 := by omega
      subst this
      simp at hm
    exact ⟨L, hLpos, m, single_scale_missing_locks_all_larger P hdiv hm⟩
  · rintro ⟨L, _, N, hN⟩ hdens
    obtain ⟨N', hN'⟩ := hdens L
    have h1 := hN (max N N') (le_max_left N N')
    have h2 := hN' (max N N') (le_max_right N N')
    omega

private theorem binom_lower_nat (A k : ℕ) (hA : 1 ≤ A) :
    A ^ k ≤ (A - 1) ^ k + k * A ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ m =>
      have h1 : A * A ^ (m + 1) ≤ A * ((A - 1) ^ (m + 1) + (m + 1) * A ^ m) :=
        Nat.mul_le_mul_left A (by simpa using ih)
      have hAeq : A = (A - 1) + 1 := by omega
      have h2 : A * (A - 1) ^ (m + 1) = (A - 1) ^ (m + 2) + (A - 1) ^ (m + 1) := by
        conv_lhs => arg 1; rw [hAeq]
        rw [Nat.add_mul, one_mul, ← pow_succ']
      have h3 : (A - 1) ^ (m + 1) ≤ A ^ (m + 1) := Nat.pow_le_pow_left (Nat.sub_le A 1) _
      have h4 : A * ((m + 1) * A ^ m) = (m + 1) * A ^ (m + 1) := by
        rw [pow_succ']; ring
      have h5 : A ^ (m + 2) = A * A ^ (m + 1) := pow_succ' A (m + 1)
      have h6 : (m + 2) * A ^ (m + 1) = A ^ (m + 1) + (m + 1) * A ^ (m + 1) := by ring
      rw [Nat.mul_add, h2, h4] at h1
      change A ^ (m + 2) ≤ (A - 1) ^ (m + 2) + (m + 2) * A ^ (m + 1)
      omega

/-- **Unweighted `R = o(A)` forces growth windows at EVERY sufficiently large scale**:
for every `k > 0`, there exists `N` such that for ALL `n ≥ N`,
`2 * (10 ^ k * (prefSet P n).card) < 2 * (prefSet P (n + k)).card + (prefSet P n).card`. -/
theorem R_vanishing_implies_eventual_growth_windows (P : ℕ → Prop) (h0 : P 0)
    (hR : ∀ L, ∃ N, ∀ n ≥ N, L * (rightDef P n).card ≤ (prefSet P n).card) :
    ∀ k > 0, ∃ N, ∀ n ≥ N,
      2 * (10 ^ k * (prefSet P n).card) <
        2 * (prefSet P (n + k)).card + (prefSet P n).card := by
  intro k hk
  let L := 2 * k * 10 ^ k + 1
  have hL_ge : 2 ≤ L := by
    have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    dsimp only [L]; nlinarith
  obtain ⟨N0, hN0⟩ := hR L
  refine ⟨N0, fun n hn => ?_⟩
  have hAn_pos : 0 < (prefSet P n).card := by
    have hmem : 0 ∈ prefSet P n := by
      simp only [prefSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hstep : ∀ t ≥ n, 10 * (L - 1) * (prefSet P t).card ≤ L * (prefSet P (t + 1)).card := by
    intro t ht
    have hRt := hN0 t (hn.trans ht)
    have hsand := A_succ_add_ten_R_ge P t
    have hmul := Nat.mul_le_mul_left L hsand
    have h10L : L * (10 * (prefSet P t).card) =
        10 * (L - 1) * (prefSet P t).card + 10 * (prefSet P t).card := by
      have hLeq : (L - 1) + 1 = L := by omega
      calc
        L * (10 * (prefSet P t).card) = 10 * ((L - 1) + 1) * (prefSet P t).card := by
          rw [hLeq]; ring
        _ = 10 * (L - 1) * (prefSet P t).card + 10 * (prefSet P t).card := by ring
    have h10R : L * (10 * (rightDef P t).card) = 10 * (L * (rightDef P t).card) := by ring
    rw [Nat.mul_add, h10L, h10R] at hmul
    omega
  have hiter : ∀ j, 10 ^ j * (L - 1) ^ j * (prefSet P n).card ≤
      L ^ j * (prefSet P (n + j)).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep (n + j) (by omega)
      calc
        10 ^ (j + 1) * (L - 1) ^ (j + 1) * (prefSet P n).card
            = (10 * (L - 1)) * (10 ^ j * (L - 1) ^ j * (prefSet P n).card) := by
              rw [pow_succ', pow_succ']; ring
        _ ≤ (10 * (L - 1)) * (L ^ j * (prefSet P (n + j)).card) :=
              Nat.mul_le_mul_left _ ih
        _ = L ^ j * (10 * (L - 1) * (prefSet P (n + j)).card) := by ring
        _ ≤ L ^ j * (L * (prefSet P (n + j + 1)).card) := Nat.mul_le_mul_left _ hs
        _ = L ^ (j + 1) * (prefSet P (n + (j + 1))).card := by
              rw [pow_succ', Nat.add_assoc]; ring
  have hk_iter := hiter k
  have hbl := binom_lower_nat L k (by omega)
  have hL_strict : 2 * k * 10 ^ k < L := by dsimp only [L]; omega
  have h2k_lt : 2 * (10 ^ k * (k * L ^ (k - 1))) < L ^ k := by
    have h1 : 2 * k * 10 ^ k * L ^ (k - 1) < L * L ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_right hL_strict (by positivity)
    have h2 : L * L ^ (k - 1) = L ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have h3 : 2 * (10 ^ k * (k * L ^ (k - 1))) = 2 * k * 10 ^ k * L ^ (k - 1) := by ring
    omega
  have hpow_strict : 2 * (10 ^ k * L ^ k) < 2 * (10 ^ k * (L - 1) ^ k) + L ^ k := by
    have h1 := Nat.mul_le_mul_left (2 * 10 ^ k) hbl
    have h2 : 2 * 10 ^ k * L ^ k = 2 * (10 ^ k * L ^ k) := by ring
    have h3 : 2 * 10 ^ k * ((L - 1) ^ k + k * L ^ (k - 1)) =
        2 * (10 ^ k * (L - 1) ^ k) + 2 * (10 ^ k * (k * L ^ (k - 1))) := by ring
    omega
  have hmulA : (2 * (10 ^ k * L ^ k)) * (prefSet P n).card <
      (2 * (10 ^ k * (L - 1) ^ k) + L ^ k) * (prefSet P n).card :=
    Nat.mul_lt_mul_of_pos_right hpow_strict hAn_pos
  have hfinal : L ^ k * (2 * (10 ^ k * (prefSet P n).card)) <
      L ^ k * (2 * (prefSet P (n + k)).card + (prefSet P n).card) := by
    have hLHS : (2 * (10 ^ k * L ^ k)) * (prefSet P n).card =
        L ^ k * (2 * (10 ^ k * (prefSet P n).card)) := by ring
    have hRHS1 : (2 * (10 ^ k * (L - 1) ^ k) + L ^ k) * (prefSet P n).card =
        2 * (10 ^ k * (L - 1) ^ k * (prefSet P n).card) + L ^ k * (prefSet P n).card := by ring
    have hRHS2 : 2 * (L ^ k * (prefSet P (n + k)).card) + L ^ k * (prefSet P n).card =
        L ^ k * (2 * (prefSet P (n + k)).card + (prefSet P n).card) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hfinal

/-- **Positive lower prefix density forces eventual growth windows at EVERY large scale**. -/
theorem pos_density_implies_eventual_growth_windows (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (h0 : P 0)
    {c : ℕ} (hdens : ∀ t, 10 ^ t ≤ c * (prefSet P t).card) :
    ∀ k > 0, ∃ N, ∀ n ≥ N,
      2 * (10 ^ k * (prefSet P n).card) <
        2 * (prefSet P (n + k)).card + (prefSet P n).card :=
  R_vanishing_implies_eventual_growth_windows P h0 (pos_density_implies_R_vanishing P hdiv hdens)

/-- **Density-1 prefixes imply positive lower prefix density**. -/
theorem density_one_implies_pos_density (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    (hdens : ∀ L, ∃ N, ∀ n ≥ N, L * (10 ^ n - (prefSet P n).card) ≤ 10 ^ n) :
    ∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet P n).card := by
  refine (pos_upper_density_iff_pos_lower_density P hdiv).mp ⟨2, by decide, fun N => ?_⟩
  obtain ⟨N0, hN0⟩ := hdens 2
  refine ⟨max N N0, le_max_left N N0, ?_⟩
  have h := hN0 (max N N0) (le_max_right N N0)
  omega

/-- **Density-1 prefixes force eventual growth windows at EVERY large scale**. -/
theorem density_one_implies_eventual_growth_windows (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (h0 : P 0)
    (hdens : ∀ L, ∃ N, ∀ n ≥ N, L * (10 ^ n - (prefSet P n).card) ≤ 10 ^ n) :
    ∀ k > 0, ∃ N, ∀ n ≥ N,
      2 * (10 ^ k * (prefSet P n).card) <
        2 * (prefSet P (n + k)).card + (prefSet P n).card := by
  obtain ⟨_, _, hlo⟩ := density_one_implies_pos_density P hdiv hdens
  exact pos_density_implies_eventual_growth_windows P hdiv h0 hlo

/-! ### Part 4: End-to-end A301743 permutation closures and the sharp 0-or-positive dichotomy -/

/-- **Single-sequence A301743 permutation closure from growth windows and `failedShiftBelow = o(A)`**:
if `IsLexEarliest a` satisfies growth windows and sparse failed shifts on `postSeedPref a`,
then `a` is a bijection `ℕ → ℕ+`. -/
theorem surjective_of_growth_and_failedShift {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hgrowth : ∀ k > 0, ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * (prefSet (postSeedPref a) n).card) <
        2 * (prefSet (postSeedPref a) (n + k)).card + (prefSet (postSeedPref a) n).card)
    (hsparse : ∀ L, ∃ N, ∀ n ≥ N,
      L * (failedShiftBelow (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hsparseB : ∀ L, ∃ N, ∀ n ≥ N,
      L * ((prefSet (postSeedPref a) n).filter
        (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ postSeedPref a (y % 10 ^ d))).card ≤
        (prefSet (postSeedPref a) n).card := by
    intro L
    obtain ⟨N, hN⟩ := hsparse L
    exact ⟨N, fun n hn => by rw [← failedShiftBelow_eq_windowB]; exact hN n hn⟩
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m hm
  let p := 1 + 10 * m
  let k := (Nat.digits 10 p).length
  have hpos : 0 < p := by unfold p; omega
  have hk : 0 < k := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne')
  have hp : p < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  obtain ⟨n, _, x, ⟨i, hi, w, hw⟩, hx⟩ :=
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.leading_block (postSeedPref a) hgrowth hsparseB k p hk hp 0
  have hl : (Nat.digits 10 (x % 10 ^ n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have hs := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - (Nat.digits 10 (x % 10 ^ n)).length) (n := x % 10 ^ n) (by decide) hpos
  rw [Nat.add_sub_of_le hl, ← hx, Nat.mod_add_div] at hs
  have hpm : Nat.digits 10 (x / 10 ^ n) = 1 :: Nat.digits 10 m := by
    rw [hx]
    exact Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))
  rw [hpm] at hs
  rw [← hs, List.reverse_append, List.reverse_cons, List.append_assoc, List.append_assoc] at hw
  obtain ⟨j, _, hj⟩ := OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut
    ha hv hi (m := m) hm (d := 1) (by decide) hw.symm
  exact ⟨j, hj⟩

/-- **CROWN JEWEL #1 — Density-1 post-seed prefixes ALONE imply the entire A301743 permutation conjecture**:
if `lim_{n → ∞} |prefSet (postSeedPref a) n| / 10^n = 1` on OEIS A301743, then `a` is a bijection `ℕ → ℕ+`! -/
theorem density_one_prefixes_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hdens : ∀ L, ∃ N, ∀ n ≥ N,
      L * (10 ^ n - (prefSet (postSeedPref a) n).card) ≤ 10 ^ n) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have h0 := postSeedPref_zero a
  have hdiv := postSeedPref_div a
  have hgw := density_one_implies_eventual_growth_windows (postSeedPref a) hdiv h0 hdens
  have hfs := density_one_implies_failedShiftBelow_vanishing (postSeedPref a) hdens
  exact surjective_of_growth_and_failedShift ha
    (fun k hk N => by obtain ⟨N0, hN0⟩ := hgw k hk; exact ⟨max N N0, le_max_left N N0, hN0 _ (le_max_right N N0)⟩)
    hfs

/-- **Converse**: any sequence surjective onto `ℕ+` contains EVERY decimal prefix post-seed,
so `(prefSet (postSeedPref a) n).card = 10 ^ n` for every `n : ℕ`. -/
theorem permutation_implies_all_prefixes_present {a : ℕ → ℕ}
    (hsurj : ∀ m : ℕ, 0 < m → ∃ n, a n = m) :
    ∀ n, (prefSet (postSeedPref a) n).card = 10 ^ n := by
  have hall : ∀ x, postSeedPref a x := by
    intro x
    by_cases hx0 : x = 0
    · simpa [hx0] using postSeedPref_zero a
    have hx_pos : 0 < x := by omega
    let f : ℕ → ℕ := fun k => 10 ^ (k + 1) * x + 1
    have hf_pos : ∀ k, 0 < f k := fun k => by dsimp only [f]; omega
    have hf_inj : Function.Injective f := by
      intro k1 k2 heq
      dsimp only [f] at heq
      have hmul : 10 ^ (k1 + 1) * x = 10 ^ (k2 + 1) * x := by omega
      have hpow : 10 ^ (k1 + 1) = 10 ^ (k2 + 1) := Nat.eq_of_mul_eq_mul_right hx_pos hmul
      have h1 := Nat.pow_right_injective (by decide : 2 ≤ 10) hpow
      omega
    have hex_idx : ∀ k, ∃ i, a i = f k := fun k => hsurj (f k) (hf_pos k)
    choose idx hidx using hex_idx
    have hidx_inj : Function.Injective idx := by
      intro k1 k2 heq
      apply hf_inj
      rw [← hidx k1, ← hidx k2, heq]
    have hnot_all : ¬ ∀ k ∈ Finset.range 13, idx k < 12 := by
      intro hall12
      have hsub : (Finset.range 13).image idx ⊆ Finset.range 12 := by
        intro i hi
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (hall12 k hk)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_range, Finset.card_range] at hcard
      omega
    push Not at hnot_all
    obtain ⟨k, _, hk12⟩ := hnot_all
    refine ⟨idx k, hk12, ?_⟩
    rw [hidx k]
    dsimp only [f]
    have hdig := Nat.digits_append_zeroes_append_digits (b := 10) (k := k) (n := 1)
      (by decide) hx_pos
    have h1dig : Nat.digits 10 1 = [1] := by decide
    rw [h1dig, List.length_singleton, Nat.add_comm 1 k] at hdig
    have hfk : 1 + 10 ^ (k + 1) * x = 10 ^ (k + 1) * x + 1 := Nat.add_comm _ _
    rw [hfk] at hdig
    rw [← hdig, List.reverse_append]
    exact ⟨_, rfl⟩
  intro n
  have hfilter : prefSet (postSeedPref a) n = Finset.range (10 ^ n) := by
    ext x
    simp only [prefSet, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro _
    exact hall x
  rw [hfilter, Finset.card_range]

/-- **Exact 3-way equivalence on OEIS A301743**:
surjectivity onto `ℕ+` ↔ full post-seed prefix coverage (`∀ n, |A n| = 10^n`) ↔ asymptotic density-1
of post-seed decimal prefixes! -/
theorem permutation_iff_density_one_prefixes {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ((∀ m : ℕ, 0 < m → ∃ n, a n = m) ↔
     (∀ n, (prefSet (postSeedPref a) n).card = 10 ^ n)) ∧
    ((∀ n, (prefSet (postSeedPref a) n).card = 10 ^ n) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (10 ^ n - (prefSet (postSeedPref a) n).card) ≤ 10 ^ n)) := by
  constructor
  · constructor
    · exact fun hsurj => permutation_implies_all_prefixes_present hsurj
    · intro hall
      apply (density_one_prefixes_implies_permutation ha _).2.2
      intro L
      exact ⟨0, fun n _ => by rw [hall n, Nat.sub_self, Nat.mul_zero]; exact Nat.zero_le _⟩
  · constructor
    · intro hall L
      exact ⟨0, fun n _ => by rw [hall n, Nat.sub_self, Nat.mul_zero]; exact Nat.zero_le _⟩
    · intro hdens
      exact permutation_implies_all_prefixes_present
        (density_one_prefixes_implies_permutation ha hdens).2.2

/-- **CROWN JEWEL #2 — Sharp 0-or-positive missing-prefix dichotomy on OEIS A301743**:
either OEIS A301743 is a permutation of `ℕ+` (with 0 missing prefixes at every width `n`),
OR there exist `L > 0` and `N` such that at **every** width `n ≥ N`, strictly more than
`10^n / L` prefixes of length `n` are permanently absent post-seed. -/
theorem zero_or_positive_missing_prefix_dichotomy {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ((Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ∧
      ∀ n, (prefSet (postSeedPref a) n).card = 10 ^ n) ∨
    (∃ L > 0, ∃ N, ∀ n ≥ N,
      10 ^ n < L * (10 ^ n - (prefSet (postSeedPref a) n).card)) := by
  by_cases hdens : ∀ L, ∃ N, ∀ n ≥ N,
      L * (10 ^ n - (prefSet (postSeedPref a) n).card) ≤ 10 ^ n
  · left
    have hperm := density_one_prefixes_implies_permutation ha hdens
    exact ⟨hperm, permutation_implies_all_prefixes_present hperm.2.2⟩
  · right
    exact (not_density_one_iff_eventual_pos_missing_density
      (postSeedPref a) (postSeedPref_div a)).mp hdens

/-- **Direct 2-hypothesis A301743 permutation closure (`S0 = o(A)` + unweighted `R = o(A)`)**. -/
theorem S0_and_unweighted_R_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card)
    (hR : ∀ L, ∃ N, ∀ n ≥ N,
      L * (rightDef (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have h0 := postSeedPref_zero a
  have hdiv := postSeedPref_div a
  have hgw := R_vanishing_implies_eventual_growth_windows (postSeedPref a) h0 hR
  have heq := stuck_four_way_equivalence_unweighted (postSeedPref a) hdiv h0 hR
  have hfs := heq.2.2.mp (heq.2.1.mp (heq.1.mp hS0))
  exact surjective_of_growth_and_failedShift ha
    (fun k hk N => by obtain ⟨N0, hN0⟩ := hgw k hk; exact ⟨max N N0, le_max_left N N0, hN0 _ (le_max_right N N0)⟩)
    hfs

/-- **Dual 2-hypothesis A301743 permutation closure (`S1 = o(A)` + unweighted `R = o(A)`)**. -/
theorem S1_and_unweighted_R_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S1 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card)
    (hR : ∀ L, ∃ N, ∀ n ≥ N,
      L * (rightDef (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have h0 := postSeedPref_zero a
  have hdiv := postSeedPref_div a
  have hS0 := S0_vanishing_of_S1_and_unweighted_R (postSeedPref a) hdiv h0 hS1 hR
  exact S0_and_unweighted_R_implies_permutation ha hS0 hR

/-- **2-hypothesis A301743 permutation closure (`positive lower prefix density` + `S0 = o(A)`)**:
eliminates growth windows, `FullGrowth`, `R`, `S1`, and `failedShiftBelow` simultaneously! -/
theorem pos_density_and_S0_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hdens : ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card)
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m :=
  S0_and_unweighted_R_implies_permutation ha hS0
    (pos_density_implies_R_vanishing (postSeedPref a) (postSeedPref_div a) hdens)

/-- **Dual 2-hypothesis A301743 permutation closure (`positive lower prefix density` + `S1 = o(A)`)**. -/
theorem pos_density_and_S1_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hdens : ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S1 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m :=
  S1_and_unweighted_R_implies_permutation ha hS1
    (pos_density_implies_R_vanishing (postSeedPref a) (postSeedPref_div a) hdens)

end Sum301.PrefixDensityClosure
