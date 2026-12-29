import DigitSumSigBounds

/-!
# Exact prefix-complement bounds, weighted right-branching telescoping series,
and minimal-stuck decimal transfer laws
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Establishes completely unconditional combinatorial conservation and transfer laws
for any right-truncation-closed decimal prefix predicate `P : ℕ → Prop`
(`∀ x, P x → P (x / 10)`), applying directly to the post-seed prefix sets of OEIS A301743:

1. **Exact minimal-stuck complement and left-shift bounds (`stSlice_add_A_le`,
   `stBelow_le_sum_missing`, `failedShiftSlice_le_nine_mul_stSlice`,
   `failedShiftBelow_le_nine_mul_stBelow`, `density_one_implies_stBelow_vanishing`,
   `density_one_implies_failedShiftBelow_vanishing`)**:
   - At every exact decimal width `d`, `x ↦ x % 10^d` injects minimal stuck prefixes
     `stSlice P d` into missing `d`-digit prefixes `[0, 10^d) \ A P d`, yielding
     `(stSlice P d).card + (A P d).card ≤ 10 ^ d`.
   - Every failed left shift `x ∈ [10^d, 10^(d + 1))` (`P x ∧ ¬ P (x % 10^d)`) shares its
     last `d` digits with a unique minimal stuck prefix in `stSlice P d`, yielding
     `(failedShiftBelow P n).card ≤ 9 * (stBelow P n).card`.
   - Consequently, asymptotic prefix density `1` (`(10^d - |A P d|) / 10^d → 0`)
     unconditionally forces both `(stBelow P n).card = o(|A P n|)` and
     `(failedShiftBelow P n).card = o(|A P n|)`.
2. **Exact right-branching sandwich and weighted telescoping series (`A_succ_add_R_le`,
   `A_succ_add_ten_R_ge`, `weighted_R_sum_add_A_le_pow`, `weighted_R_tail_le_A_drop`,
   `pos_density_bad_R_count_le`, `pos_density_implies_R_vanishing`)**:
   - For every prefix-closed `P` and every `t : ℕ`,
     `(A P (t + 1)).card + (R P t).card ≤ 10 * (A P t).card ≤ (A P (t + 1)).card + 10 * (R P t).card`.
   - Telescoping yields the exact weighted budget:
     `(A P n).card + ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (R P t).card ≤ 10 ^ n`.
   - Hence **any** positive lower asymptotic prefix density (`∀ t, 10^t ≤ c * (A P t).card`)
     unconditionally forces at most `10 * c * M` scales `t` to ever satisfy
     `(A P t).card < M * (R P t).card`, and therefore forces `L * (R P n).card ≤ (A P n).card`
     for ALL sufficiently large `n`!
3. **Exact one-step zero-ending minimal-stuck transfer (`S0_step_bound`,
   `S0_vanishing_of_S1_and_R`, `S0_exp_sparse_of_S1_and_R0`)**:
   - Unconditionally for every prefix-closed `P` and every `t : ℕ`:
     `(S0 P (t + 1)).card ≤ (S0 P t).card + (S1 P t).card + 9 * t * (R0 P t).card`,
     reducing zero-ending minimal stuck sparsity (both `o(|A n|)` and `O((10^B - 1)^k)`)
     directly to nonzero-ending stuck prefixes `S1` and digit-0 / full right-branching deficits.
-/

namespace Sum301.StuckTransfer

open OMA.S_oeis_a301743
open scoped Classical

/-- Decimal prefixes `< 10^n` satisfying `P`. -/
noncomputable def prefSet (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter P

/-- Minimal stuck predicate: `10^d ≤ x < 10^(d+1)`, `P x`, and no smaller `y` with the
same last `d` digits satisfies `P`. -/
def isMinStuck (P : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ d, P x ∧ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧
    ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ P y

/-- Minimal stuck prefixes at exact width `d` (`10^d ≤ x < 10^(d+1)`). -/
noncomputable def stSlice (P : ℕ → Prop) (d : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ d) (10 ^ (d + 1))).filter (fun x =>
    P x ∧ ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ P y)

/-- All minimal stuck prefixes `< 10^n`. -/
noncomputable def stBelow (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (isMinStuck P)

/-- Zero-ending minimal stuck prefixes `< 10^n`. -/
noncomputable def S0 (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun x => x % 10 = 0 ∧ isMinStuck P x)

/-- Nonzero-ending minimal stuck prefixes `< 10^n`. -/
noncomputable def S1 (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun x => x % 10 ≠ 0 ∧ isMinStuck P x)

/-- Failed left shifts at exact width `d` (`10^d ≤ x < 10^(d+1)`, `P x`, `¬ P (x % 10^d)`). -/
noncomputable def failedShiftSlice (P : ℕ → Prop) (d : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ d) (10 ^ (d + 1))).filter (fun x => P x ∧ ¬ P (x % 10 ^ d))

/-- All failed left shifts `< 10^n`. -/
noncomputable def failedShiftBelow (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun x => ∃ d, P x ∧ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧ ¬ P (x % 10 ^ d))

/-- Full right-branching deficit at width `n`: `z ∈ prefSet P n` missing some digit extension `10*z + c`. -/
noncomputable def rightDef (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (prefSet P n).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))

/-- Digit-0 right-extension deficit at width `n`: `z ∈ prefSet P n` with `¬ P (10*z)`. -/
noncomputable def rightDef0 (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (prefSet P n).filter (fun z => ¬ P (10 * z))

/-! ### Part 1: Exact minimal-stuck complement and failed-shift bounds -/

/-- **Exact width-`d` complement inequality**: for every predicate `P` and width `d`,
`(stSlice P d).card + (prefSet P d).card ≤ 10 ^ d`. -/
theorem stSlice_add_A_le (P : ℕ → Prop) (d : ℕ) :
    (stSlice P d).card + (prefSet P d).card ≤ 10 ^ d := by
  let Miss := (Finset.range (10 ^ d)).filter (fun y => ¬ P y)
  have hsplit : (prefSet P d).card + Miss.card = 10 ^ d := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not (Finset.range (10 ^ d)) P
    rw [Finset.card_range] at h
    exact h
  have hsub : (stSlice P d).image (fun x => x % 10 ^ d) ⊆ Miss := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [stSlice, Finset.mem_filter, Finset.mem_Ico] at hx
    obtain ⟨⟨hx1, _⟩, _, hmin⟩ := hx
    have hmod_lt : x % 10 ^ d < 10 ^ d := Nat.mod_lt x (by positivity)
    have hnotP : ¬ P (x % 10 ^ d) := hmin (x % 10 ^ d) (hmod_lt.trans_le hx1) (Nat.mod_mod _ _)
    simp only [Miss, Finset.mem_filter, Finset.mem_range]
    exact ⟨hmod_lt, hnotP⟩
  have hinj : Set.InjOn (fun x => x % 10 ^ d) ↑(stSlice P d) := by
    intro x1 hx1 x2 hx2 hmod
    dsimp only at hmod
    simp only [Finset.mem_coe, stSlice, Finset.mem_filter] at hx1 hx2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx2.2.2 x1 hlt hmod hx1.2.1
    · exact hx1.2.2 x2 hgt hmod.symm hx2.2.1
  have hle : (stSlice P d).card ≤ Miss.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  omega

/-- **Cumulative minimal-stuck ceiling from missing prefixes**:
for every `P` and `n : ℕ`, `(stBelow P n).card ≤ ∑ d < n, (10 ^ d - (prefSet P d).card)`. -/
theorem stBelow_le_sum_missing (P : ℕ → Prop) (n : ℕ) :
    (stBelow P n).card ≤ ∑ d ∈ Finset.range n, (10 ^ d - (prefSet P d).card) := by
  have hsub : stBelow P n ⊆ (Finset.range n).biUnion (stSlice P) := by
    intro x hx
    simp only [stBelow, isMinStuck, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hx_lt, d, hxP, hd1, hd2, hmin⟩ := hx
    have hdn : d < n := by
      by_contra! hge
      have hpow : 10 ^ n ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) hge
      omega
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hdn, ?_⟩
    simp only [stSlice, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hd1, hd2⟩, hxP, hmin⟩
  calc
    (stBelow P n).card ≤ ∑ d ∈ Finset.range n, (stSlice P d).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range n, (10 ^ d - (prefSet P d).card) := by
      apply Finset.sum_le_sum
      intro d _
      have h := stSlice_add_A_le P d
      omega

/-- At every width `d`, `(failedShiftSlice P d).card ≤ 9 * (stSlice P d).card`. -/
theorem failedShiftSlice_le_nine_mul_stSlice (P : ℕ → Prop) (d : ℕ) :
    (failedShiftSlice P d).card ≤ 9 * (stSlice P d).card := by
  let Img := (stSlice P d ×ˢ Finset.Ico 1 10).image (fun p => 10 ^ d * p.2 + p.1 % 10 ^ d)
  have hsub : failedShiftSlice P d ⊆ Img := by
    intro x hx
    simp only [failedShiftSlice, Finset.mem_filter, Finset.mem_Ico] at hx
    obtain ⟨⟨hx1, hx2⟩, hxP, hnotmod⟩ := hx
    let Q := fun y => P y ∧ y % 10 ^ d = x % 10 ^ d
    have hex : ∃ y, Q y := ⟨x, hxP, rfl⟩
    let y0 := Nat.find hex
    have hy0 : Q y0 := Nat.find_spec hex
    have hy0_le : y0 ≤ x := Nat.find_min' hex ⟨hxP, rfl⟩
    have hy0_ge : 10 ^ d ≤ y0 := by
      by_contra! hlt
      dsimp only [Q] at hy0
      have hmod : y0 % 10 ^ d = y0 := Nat.mod_eq_of_lt hlt
      rw [hmod] at hy0
      rw [← hy0.2] at hnotmod
      exact hnotmod hy0.1
    have hy0_lt : y0 < 10 ^ (d + 1) := hy0_le.trans_lt hx2
    have hy0_mem : y0 ∈ stSlice P d := by
      simp only [stSlice, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hy0_ge, hy0_lt⟩, hy0.1, fun z hzlt hzmod hzP => ?_⟩
      exact Nat.find_min hex hzlt ⟨hzP, hzmod.trans hy0.2⟩
    let c := x / 10 ^ d
    have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hc10 : c < 10 := by
      have hpow : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hx2)
    refine Finset.mem_image.mpr ⟨(y0, c), Finset.mem_product.mpr
      ⟨hy0_mem, Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩, ?_⟩
    dsimp only
    rw [hy0.2]
    exact Nat.div_add_mod x (10 ^ d)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Nat.card_Ico, Nat.mul_comm]

/-- Globally for every `n : ℕ`, `(failedShiftBelow P n).card ≤ 9 * (stBelow P n).card`. -/
theorem failedShiftBelow_le_nine_mul_stBelow (P : ℕ → Prop) (n : ℕ) :
    (failedShiftBelow P n).card ≤ 9 * (stBelow P n).card := by
  have hsub1 : failedShiftBelow P n ⊆ (Finset.range n).biUnion (failedShiftSlice P) := by
    intro x hx
    simp only [failedShiftBelow, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hx_lt, d, hxP, hd1, hd2, hnot⟩ := hx
    have hdn : d < n := by
      by_contra! hge
      have hpow : 10 ^ n ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) hge
      omega
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hdn, ?_⟩
    simp only [failedShiftSlice, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hd1, hd2⟩, hxP, hnot⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (stSlice P) := by
    intro d1 _ d2 _ hne
    change Disjoint (stSlice P d1) (stSlice P d2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [stSlice, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 10 ^ (d1 + 1) ≤ 10 ^ d2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 10 ^ (d2 + 1) ≤ 10 ^ d1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hsub2 : (Finset.range n).biUnion (stSlice P) ⊆ stBelow P n := by
    intro x hx
    obtain ⟨d, hd, hxs⟩ := Finset.mem_biUnion.mp hx
    have hdn : d < n := Finset.mem_range.mp hd
    simp only [stSlice, Finset.mem_filter, Finset.mem_Ico] at hxs
    have hx_lt : x < 10 ^ n := hxs.1.2.trans_le (Nat.pow_le_pow_right (by decide) hdn)
    simp only [stBelow, isMinStuck, Finset.mem_filter, Finset.mem_range]
    exact ⟨hx_lt, d, hxs.2.1, hxs.1.1, hxs.1.2, hxs.2.2⟩
  calc
    (failedShiftBelow P n).card ≤ ∑ d ∈ Finset.range n, (failedShiftSlice P d).card :=
      (Finset.card_le_card hsub1).trans Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range n, 9 * (stSlice P d).card :=
      Finset.sum_le_sum (fun d _ => failedShiftSlice_le_nine_mul_stSlice P d)
    _ = 9 * ∑ d ∈ Finset.range n, (stSlice P d).card := (Finset.mul_sum _ _ _).symm
    _ = 9 * ((Finset.range n).biUnion (stSlice P)).card := by rw [Finset.card_biUnion hdisj]
    _ ≤ 9 * (stBelow P n).card := Nat.mul_le_mul_left 9 (Finset.card_le_card hsub2)

private theorem nine_mul_geom_sum (m : ℕ) :
    9 * ∑ d ∈ Finset.range m, 10 ^ d + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ']
    omega

/-- Asymptotic prefix density `1` unconditionally forces vanishing relative density of
minimal stuck prefixes `stBelow P n`. -/
theorem density_one_implies_stBelow_vanishing (P : ℕ → Prop)
    (hdens : ∀ M, ∃ D, ∀ d ≥ D, M * (10 ^ d - (prefSet P d).card) ≤ 10 ^ d) :
    ∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card := by
  intro L
  let L' := max L 1
  obtain ⟨D1, hD1⟩ := hdens (4 * L')
  obtain ⟨D2, hD2⟩ := hdens 2
  let D := max D1 D2
  refine ⟨D + 4 * L' + 1, fun n hn => ?_⟩
  have hDn : D ≤ n := by omega
  have hAn : 10 ^ n ≤ 2 * (prefSet P n).card := by
    have h := hD2 n ((le_max_right D1 D2).trans hDn)
    omega
  have hst := stBelow_le_sum_missing P n
  have hsplit : Finset.range n = Finset.range D ∪ Finset.Ico D n := by
    ext x; simp; omega
  have hdisj : Disjoint (Finset.range D) (Finset.Ico D n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega
  have hhead : ∑ d ∈ Finset.range D, (10 ^ d - (prefSet P d).card) ≤ 10 ^ D := by
    have h1 : ∑ d ∈ Finset.range D, (10 ^ d - (prefSet P d).card) ≤
        ∑ d ∈ Finset.range D, 10 ^ d :=
      Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
    have := nine_mul_geom_sum D
    omega
  have htail : 4 * L' * ∑ d ∈ Finset.Ico D n, (10 ^ d - (prefSet P d).card) ≤ 10 ^ n := by
    rw [Finset.mul_sum]
    have h1 : ∑ d ∈ Finset.Ico D n, 4 * L' * (10 ^ d - (prefSet P d).card) ≤
        ∑ d ∈ Finset.Ico D n, 10 ^ d := by
      apply Finset.sum_le_sum
      intro d hd
      exact hD1 d ((le_max_left D1 D2).trans (Finset.mem_Ico.mp hd).1)
    have hgeom : ∑ d ∈ Finset.Ico D n, 10 ^ d ≤ ∑ d ∈ Finset.range n, 10 ^ d :=
      Finset.sum_le_sum_of_subset (fun d hd => Finset.mem_range.mpr (Finset.mem_Ico.mp hd).2)
    have hsum_le := nine_mul_geom_sum n
    omega
  have hpow_head : 4 * L' * 10 ^ D ≤ 10 ^ n := by
    have hdiff : 4 * L' ≤ n - D := by omega
    have h10 : 4 * L' ≤ 10 ^ (n - D) :=
      hdiff.trans (Nat.lt_pow_self (by decide : 1 < 10)).le
    calc
      4 * L' * 10 ^ D ≤ 10 ^ (n - D) * 10 ^ D := Nat.mul_le_mul_right _ h10
      _ = 10 ^ n := by rw [← pow_add, Nat.sub_add_cancel hDn]
  have hsum_split : ∑ d ∈ Finset.range n, (10 ^ d - (prefSet P d).card) =
      (∑ d ∈ Finset.range D, (10 ^ d - (prefSet P d).card)) +
      ∑ d ∈ Finset.Ico D n, (10 ^ d - (prefSet P d).card) := by
    rw [hsplit, Finset.sum_union hdisj]
  have h4L : 4 * L' * (stBelow P n).card ≤ 2 * 10 ^ n := by
    have hmul := Nat.mul_le_mul_left (4 * L') hst
    rw [hsum_split, Nat.mul_add] at hmul
    have hhead' : 4 * L' * ∑ d ∈ Finset.range D, (10 ^ d - (prefSet P d).card) ≤ 10 ^ n :=
      (Nat.mul_le_mul_left (4 * L') hhead).trans hpow_head
    omega
  have hL_le : L * (stBelow P n).card ≤ L' * (stBelow P n).card :=
    Nat.mul_le_mul_right _ (le_max_left L 1)
  have h4L_eq : 4 * (L' * (stBelow P n).card) = 4 * L' * (stBelow P n).card := by ring
  omega

/-- Asymptotic prefix density `1` unconditionally forces vanishing relative density of
all failed left shifts `failedShiftBelow P n`. -/
theorem density_one_implies_failedShiftBelow_vanishing (P : ℕ → Prop)
    (hdens : ∀ M, ∃ D, ∀ d ≥ D, M * (10 ^ d - (prefSet P d).card) ≤ 10 ^ d) :
    ∀ L, ∃ N, ∀ n ≥ N, L * (failedShiftBelow P n).card ≤ (prefSet P n).card := by
  intro L
  obtain ⟨N, hN⟩ := density_one_implies_stBelow_vanishing P hdens (9 * L)
  refine ⟨N, fun n hn => ?_⟩
  calc
    L * (failedShiftBelow P n).card ≤ L * (9 * (stBelow P n).card) :=
      Nat.mul_le_mul_left L (failedShiftBelow_le_nine_mul_stBelow P n)
    _ = 9 * L * (stBelow P n).card := by ring
    _ ≤ (prefSet P n).card := hN n hn

/-! ### Part 2: Exact right-branching sandwich and weighted telescoping series -/

/-- **Exact one-step right-branching drop inequality**: for any prefix-closed `P` and `t : ℕ`,
`(prefSet P (t + 1)).card + (rightDef P t).card ≤ 10 * (prefSet P t).card`. -/
theorem A_succ_add_R_le (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    (prefSet P (t + 1)).card + (rightDef P t).card ≤ 10 * (prefSet P t).card := by
  let All := prefSet P t ×ˢ Finset.range 10
  let Present := All.filter (fun p => P (10 * p.1 + p.2))
  let Missing := All.filter (fun p => ¬ P (10 * p.1 + p.2))
  have hsplit : Present.card + Missing.card = All.card :=
    Sum301.NzLengthTradeoff.card_filter_add_not All (fun p => P (10 * p.1 + p.2))
  have hAll : All.card = 10 * (prefSet P t).card := by
    dsimp only [All]
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
  have hPres : (prefSet P (t + 1)).card ≤ Present.card := by
    have hsub : (prefSet P (t + 1)).image (fun y => (y / 10, y % 10)) ⊆ Present := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      simp only [prefSet, Finset.mem_filter, Finset.mem_range] at hy
      obtain ⟨hy_lt, hyP⟩ := hy
      have hq_lt : y / 10 < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
      have hmod_lt : y % 10 < 10 := Nat.mod_lt y (by decide)
      have hy_eq : 10 * (y / 10) + y % 10 = y := Nat.div_add_mod y 10
      simp only [Present, All, prefSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hq_lt, hdiv y hyP⟩, hmod_lt⟩, by rwa [hy_eq]⟩
    have hinj : Set.InjOn (fun y => (y / 10, y % 10)) ↑(prefSet P (t + 1)) := by
      intro y1 _ y2 _ heq
      have h1 : y1 / 10 = y2 / 10 := congrArg Prod.fst heq
      have h2 : y1 % 10 = y2 % 10 := congrArg Prod.snd heq
      omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hMiss : (rightDef P t).card ≤ Missing.card := by
    have hsub : rightDef P t ⊆ Missing.image Prod.fst := by
      intro z hz
      simp only [rightDef, Finset.mem_filter] at hz
      obtain ⟨hzA, c, hc10, hnot⟩ := hz
      refine Finset.mem_image.mpr ⟨(z, c), ?_, rfl⟩
      simp only [Missing, All, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hzA, hc10⟩, hnot⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- **Exact one-step right-branching lower sandwich**: for any `P` and `t : ℕ`,
`10 * (prefSet P t).card ≤ (prefSet P (t + 1)).card + 10 * (rightDef P t).card`. -/
theorem A_succ_add_ten_R_ge (P : ℕ → Prop) (t : ℕ) :
    10 * (prefSet P t).card ≤ (prefSet P (t + 1)).card + 10 * (rightDef P t).card := by
  let Good := (prefSet P t).filter (fun z => ¬ ∃ c < 10, ¬ P (10 * z + c))
  have hsplit : (rightDef P t).card + Good.card = (prefSet P t).card := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not (prefSet P t)
      (fun z => ∃ c < 10, ¬ P (10 * z + c))
    dsimp only [rightDef]
    convert h using 2
  let Img := (Good ×ˢ Finset.range 10).image (fun p => 10 * p.1 + p.2)
  have hsub : Img ⊆ prefSet P (t + 1) := by
    intro y hy
    obtain ⟨⟨z, c⟩, hzc, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzG, hc10⟩ := Finset.mem_product.mp hzc
    simp only [Good, prefSet, Finset.mem_filter, Finset.mem_range] at hzG
    have hc_lt : c < 10 := Finset.mem_range.mp hc10
    have hy_lt : 10 * z + c < 10 ^ (t + 1) := by rw [pow_succ']; omega
    have hyP : P (10 * z + c) := by
      by_contra hnot
      exact hzG.2 ⟨c, hc_lt, hnot⟩
    simp only [prefSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨hy_lt, hyP⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 10 * p.1 + p.2) ↑(Good ×ˢ Finset.range 10) := by
    intro p1 hp1 p2 hp2 heq
    have hc1 : p1.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hc2 : p2.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    dsimp only at heq
    exact Prod.ext (by omega) (by omega)
  have hcard : 10 * Good.card ≤ (prefSet P (t + 1)).card := by
    have hle := Finset.card_le_card hsub
    dsimp only [Img] at hle
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Nat.mul_comm] at hle
    exact hle
  omega

/-- **Exact telescoping weighted right-branching budget**: for any prefix-closed `P` and `n : ℕ`,
`(prefSet P n).card + ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (rightDef P t).card ≤ 10 ^ n`. -/
theorem weighted_R_sum_add_A_le_pow (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (n : ℕ) :
    (prefSet P n).card + ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (rightDef P t).card ≤ 10 ^ n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, pow_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ n ih =>
    have hstep := A_succ_add_R_le P hdiv n
    have h10ih := Nat.mul_le_mul_left 10 ih
    rw [Nat.mul_add, Finset.mul_sum, ← pow_succ'] at h10ih
    have hsum_eq : ∑ t ∈ Finset.range (n + 1), 10 ^ (n - t) * (rightDef P t).card =
        (∑ t ∈ Finset.range n, 10 * (10 ^ (n - 1 - t) * (rightDef P t).card)) +
          (rightDef P n).card := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t < n := Finset.mem_range.mp ht
      rw [← Nat.mul_assoc, ← pow_succ', show n - 1 - t + 1 = n - t by omega]
    have hsimp : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsimp, hsum_eq]
    omega

/-- **Exact tail telescoping drop inequality**: for any prefix-closed `P` and `m ≤ n`,
`(prefSet P n).card + ∑ t ∈ Finset.Ico m n, 10 ^ (n - 1 - t) * (rightDef P t).card ≤ 10 ^ (n - m) * (prefSet P m).card`. -/
theorem weighted_R_tail_le_A_drop (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {m n : ℕ} (hmn : m ≤ n) :
    (prefSet P n).card + ∑ t ∈ Finset.Ico m n, 10 ^ (n - 1 - t) * (rightDef P t).card ≤
      10 ^ (n - m) * (prefSet P m).card := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hstep := A_succ_add_R_le P hdiv n
    have h10ih := Nat.mul_le_mul_left 10 ih
    rw [Nat.mul_add, Finset.mul_sum, ← Nat.mul_assoc, ← pow_succ',
      show n - m + 1 = n + 1 - m by omega] at h10ih
    have hsum_eq : ∑ t ∈ Finset.Ico m (n + 1), 10 ^ (n - t) * (rightDef P t).card =
        (∑ t ∈ Finset.Ico m n, 10 * (10 ^ (n - 1 - t) * (rightDef P t).card)) +
          (rightDef P n).card := by
      rw [Finset.sum_Ico_succ_top hmn, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t < n := (Finset.mem_Ico.mp ht).2
      rw [← Nat.mul_assoc, ← pow_succ', show n - 1 - t + 1 = n - t by omega]
    have hsimp : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsimp, hsum_eq]
    omega

/-- **Explicit finite exception count under positive lower prefix density**:
if `∀ t, 10^t ≤ c * (prefSet P t).card`, then for EVERY `n, M : ℕ`, at most `10 * c * M`
scales `t < n` can satisfy `(prefSet P t).card < M * (rightDef P t).card`. -/
theorem pos_density_bad_R_count_le (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {c : ℕ} (hdens : ∀ t, 10 ^ t ≤ c * (prefSet P t).card) (n M : ℕ) :
    ((Finset.range n).filter (fun t => (prefSet P t).card < M * (rightDef P t).card)).card ≤
      10 * c * M := by
  cases n with
  | zero => simp
  | succ m =>
    let Bad := (Finset.range (m + 1)).filter (fun t => (prefSet P t).card < M * (rightDef P t).card)
    have hterm : ∀ t ∈ Bad, 10 ^ m ≤ c * M * (10 ^ (m - t) * (rightDef P t).card) := by
      intro t ht
      simp only [Bad, Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨htm, hlt⟩ := ht
      have hdt := hdens t
      have h1 : 10 ^ t ≤ c * M * (rightDef P t).card := by
        calc
          10 ^ t ≤ c * (prefSet P t).card := hdt
          _ ≤ c * (M * (rightDef P t).card) := Nat.mul_le_mul_left c hlt.le
          _ = c * M * (rightDef P t).card := by ring
      calc
        10 ^ m = 10 ^ (m - t) * 10 ^ t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ 10 ^ (m - t) * (c * M * (rightDef P t).card) := Nat.mul_le_mul_left _ h1
        _ = c * M * (10 ^ (m - t) * (rightDef P t).card) := by ring
    have hsum_bad : Bad.card * 10 ^ m ≤
        c * M * ∑ t ∈ Finset.range (m + 1), 10 ^ (m - t) * (rightDef P t).card := by
      calc
        Bad.card * 10 ^ m = ∑ _t ∈ Bad, 10 ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ Bad, c * M * (10 ^ (m - t) * (rightDef P t).card) := Finset.sum_le_sum hterm
        _ = c * M * ∑ t ∈ Bad, 10 ^ (m - t) * (rightDef P t).card := (Finset.mul_sum _ _ _).symm
        _ ≤ c * M * ∑ t ∈ Finset.range (m + 1), 10 ^ (m - t) * (rightDef P t).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hbud := weighted_R_sum_add_A_le_pow P hdiv (m + 1)
    have hsimp : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsimp] at hbud
    have hsum_le : ∑ t ∈ Finset.range (m + 1), 10 ^ (m - t) * (rightDef P t).card ≤ 10 ^ (m + 1) := by
      omega
    have hprod : Bad.card * 10 ^ m ≤ (10 * c * M) * 10 ^ m := by
      calc
        Bad.card * 10 ^ m ≤ c * M * 10 ^ (m + 1) :=
          hsum_bad.trans (Nat.mul_le_mul_left _ hsum_le)
        _ = (10 * c * M) * 10 ^ m := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_right hprod (Nat.pow_pos (by decide))

/-- **Positive lower prefix density unconditionally forces vanishing right-branching deficit**:
if `∀ t, 10^t ≤ c * (prefSet P t).card`, then `∀ L, ∃ N, ∀ n ≥ N, L * (rightDef P n).card ≤ (prefSet P n).card`. -/
theorem pos_density_implies_R_vanishing (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {c : ℕ} (hdens : ∀ t, 10 ^ t ≤ c * (prefSet P t).card) :
    ∀ L, ∃ N, ∀ n ≥ N, L * (rightDef P n).card ≤ (prefSet P n).card := by
  intro L
  by_contra hno
  push Not at hno
  have hchain : ∀ k, ∃ n, (prefSet P n).card < L * (rightDef P n).card ∧
      ∃ S : Finset ℕ, S.card = k + 1 ∧ (∀ t ∈ S, t ≤ n) ∧
        ∀ t ∈ S, (prefSet P t).card < L * (rightDef P t).card := by
    intro k
    induction k with
    | zero =>
      obtain ⟨n0, _, hlt0⟩ := hno 0
      refine ⟨n0, hlt0, {n0}, by simp, fun t ht => by simp at ht; omega, ?_⟩
      intro t ht; simp at ht; subst ht; exact hlt0
    | succ k ih =>
      obtain ⟨n, _, S, hScard, hSle, hSprop⟩ := ih
      obtain ⟨n', hn'ge, hlt'⟩ := hno (n + 1)
      have hn'_not : n' ∉ S := fun hmem => by have := hSle n' hmem; omega
      refine ⟨n', hlt', insert n' S, by rw [Finset.card_insert_of_notMem hn'_not, hScard], ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · exact le_rfl
        · exact (hSle t htS).trans (by omega)
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · exact hlt'
        · exact hSprop t htS
  obtain ⟨n, _, S, hScard, hSle, hSprop⟩ := hchain (10 * c * L)
  have hsub : S ⊆ (Finset.range (n + 1)).filter
      (fun t => (prefSet P t).card < L * (rightDef P t).card) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hSle t ht; omega), hSprop t ht⟩
  have hbd := pos_density_bad_R_count_le P hdiv hdens (n + 1) L
  have hle := (Finset.card_le_card hsub).trans hbd
  omega

/-! ### Part 3: Exact one-step zero-ending minimal-stuck transfer -/

/-- **Exact one-step zero-ending minimal-stuck transfer inequality**:
for any prefix-closed `P` and `t : ℕ`,
`(S0 P (t + 1)).card ≤ (S0 P t).card + (S1 P t).card + 9 * t * (rightDef0 P t).card`. -/
theorem S0_step_bound (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    (S0 P (t + 1)).card ≤ (S0 P t).card + (S1 P t).card + 9 * t * (rightDef0 P t).card := by
  let Img0 := (S0 P t).image (fun y' => 10 * y')
  let Img1 := (S1 P t).image (fun y' => 10 * y')
  let ImgR := ((rightDef0 P t ×ˢ Finset.range t) ×ˢ Finset.Ico 1 10).image
    (fun w => 10 * (10 ^ w.1.2 * w.2 + w.1.1 % 10 ^ w.1.2))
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
      have hz'R : z' ∈ rightDef0 P t := by
        simp only [rightDef0, prefSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hz'lt.trans hy'_lt, hz'P⟩, hnotP⟩
      let c := y' / 10 ^ (d - 1)
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hc10 : c < 10 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
      have hy'_decomp : 10 ^ (d - 1) * c + z' % 10 ^ (d - 1) = y' := by
        rw [hz'mod]
        exact Nat.div_add_mod y' (10 ^ (d - 1))
      have hdm : d - 1 < t := by omega
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((z', d - 1), c), ?_, ?_⟩)
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hz'R, Finset.mem_range.mpr hdm⟩,
           Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩
      · dsimp only
        rw [hy'_decomp, hy_eq]
  have hImg0 : Img0.card ≤ (S0 P t).card := Finset.card_image_le
  have hImg1 : Img1.card ≤ (S1 P t).card := Finset.card_image_le
  have hImgR : ImgR.card ≤ 9 * t * (rightDef0 P t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico]
    have h9 : 10 - 1 = 9 := by decide
    rw [h9]
    exact le_of_eq (by ring)
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- Monotonicity `(rightDef0 P t).card ≤ (rightDef P t).card`. -/
theorem rightDef0_le_rightDef (P : ℕ → Prop) (t : ℕ) :
    (rightDef0 P t).card ≤ (rightDef P t).card := by
  apply Finset.card_le_card
  intro z hz
  simp only [rightDef0, rightDef, Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, 0, by decide, by simpa using hz.2⟩

/-- Vanishing `S1` + super-linear right-branching richness unconditionally force vanishing `S0`. -/
theorem S0_vanishing_of_S1_and_R (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (h0 : P 0)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card)
    (hR : ∀ L, ∃ N, ∀ n ≥ N, L * (n + 1) * (rightDef P n).card ≤ (prefSet P n).card) :
    ∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card := by
  intro L
  let L' := max L 1
  obtain ⟨N1, hN1⟩ := hS1 (8 * L')
  obtain ⟨N2, hN2⟩ := hR (72 * L')
  let N0 := max N1 N2
  have hAN0_pos : 1 ≤ (prefSet P N0).card := by
    have hmem : 0 ∈ prefSet P N0 := by
      simp only [prefSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hA_grow : ∀ t ≥ N0, 5 * (prefSet P t).card ≤ (prefSet P (t + 1)).card := by
    intro t ht
    have hRt := hN2 t ((le_max_right N1 N2).trans ht)
    have hcoef : 2 ≤ 72 * L' * (t + 1) := by dsimp only [L']; nlinarith [le_max_right L 1]
    have h2R : 2 * (rightDef P t).card ≤ (prefSet P t).card :=
      (Nat.mul_le_mul_right _ hcoef).trans hRt
    have hstep := A_succ_add_ten_R_ge P t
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
      have hstep := S0_step_bound P hdiv t
      have hR0le := rightDef0_le_rightDef P t
      have hS1t := hN1 t ((le_max_left N1 N2).trans (by omega))
      have hRt := hN2 t ((le_max_right N1 N2).trans (by omega))
      have hg := hA_grow t (by omega)
      have h9R : 8 * L' * (9 * t * (rightDef0 P t).card) ≤ (prefSet P t).card := by
        have h1 : 8 * L' * (9 * t * (rightDef0 P t).card) ≤
            72 * L' * (t + 1) * (rightDef P t).card := by
          have := Nat.mul_le_mul_left (9 * t) hR0le
          nlinarith
        exact h1.trans hRt
      have h4_inc : 4 * L' * ((S1 P t).card + 9 * t * (rightDef0 P t).card) ≤ (prefSet P t).card := by
        nlinarith
      have h4_step : 4 * L' * (S0 P (t + 1)).card ≤ 4 * L' * (S0 P t).card + (prefSet P t).card := by
        have hmul := Nat.mul_le_mul_left (4 * L') hstep
        nlinarith
      change 4 * L' * (S0 P t).card ≤ 4 * L' * (S0 P N0).card + (prefSet P t).card at ih
      change 4 * L' * (S0 P (t + 1)).card ≤ 4 * L' * (S0 P N0).card + (prefSet P (t + 1)).card
      omega
  let K := 4 * L' * (S0 P N0).card
  refine ⟨N0 + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N0 ≤ n by omega)
  have h5k : K ≤ 5 ^ k := (show K ≤ k by omega).trans (Nat.lt_pow_self (by decide : 1 < 5)).le
  have hAK : 4 * L' * (S0 P N0).card ≤ (prefSet P (N0 + k)).card := h5k.trans (hA_pow k)
  have hind := hS0_ind k
  have hL_le : L * (S0 P (N0 + k)).card ≤ L' * (S0 P (N0 + k)).card :=
    Nat.mul_le_mul_right _ (le_max_left L 1)
  have h4L : 4 * (L' * (S0 P (N0 + k)).card) = 4 * L' * (S0 P (N0 + k)).card := by ring
  omega

/-- Exponential `O(9^n)` sparsity of `S1` and `rightDef0` unconditionally forces
power-scale sparsity `(S0 P (B * k)).card ≤ (10 ^ B - 1) ^ k` at an explicit block base `10^B`. -/
theorem S0_exp_sparse_of_S1_and_R0 (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {C1 C2 : ℕ}
    (hS1 : ∀ n, (S1 P n).card ≤ C1 * 9 ^ n)
    (hR0 : ∀ n, (rightDef0 P n).card ≤ C2 * 9 ^ n) :
    ∃ B ≥ 1, ∀ k, (S0 P (B * k)).card ≤ (10 ^ B - 1) ^ k := by
  let C := C1 + 9 * C2 + 1
  have hS0_le : ∀ n, (S0 P n).card ≤ C * (n + 1) * 9 ^ n := by
    intro n
    induction n with
    | zero =>
      have hempty : S0 P 0 = ∅ := by
        ext x
        simp only [S0, isMinStuck, Finset.mem_filter, Finset.mem_range, pow_zero,
          Finset.notMem_empty, iff_false, not_and]
        intro hx _ ⟨d, _, hd1, _, _⟩
        have h1 : 1 ≤ 10 ^ d := Nat.one_le_pow d 10 (by decide)
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    | succ n ih =>
      have hstep := S0_step_bound P hdiv n
      have h1 := hS1 n
      have h2 := hR0 n
      have h9pow : 9 ^ (n + 1) = 9 * 9 ^ n := by rw [pow_succ']
      have hinc : C1 * 9 ^ n + 9 * n * (C2 * 9 ^ n) ≤ C * (n + 1) * 9 ^ n := by
        have hcoef : C1 + 9 * n * C2 ≤ C * (n + 1) := by dsimp only [C]; nlinarith
        calc
          C1 * 9 ^ n + 9 * n * (C2 * 9 ^ n) = (C1 + 9 * n * C2) * 9 ^ n := by ring
          _ ≤ (C * (n + 1)) * 9 ^ n := Nat.mul_le_mul_right _ hcoef
      have h2le : 2 * (C * (n + 1) * 9 ^ n) ≤ C * (n + 2) * 9 ^ (n + 1) := by
        rw [h9pow]
        have : 2 * (n + 1) ≤ 9 * (n + 2) := by omega
        calc
          2 * (C * (n + 1) * 9 ^ n) = C * (2 * (n + 1)) * 9 ^ n := by ring
          _ ≤ C * (9 * (n + 2)) * 9 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C this)
          _ = C * (n + 2) * (9 * 9 ^ n) := by ring
      have h9r : 9 * n * (rightDef0 P n).card ≤ 9 * n * (C2 * 9 ^ n) := Nat.mul_le_mul_left _ h2
      change (S0 P (n + 1)).card ≤ C * (n + 2) * 9 ^ (n + 1)
      omega
  have hsq : ∀ r ≥ 4, r * r ≤ 2 ^ r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ']; nlinarith
  have hmpow : ∀ M ≥ 2, ∀ k ≥ 1, M * k ≤ M ^ k := by
    intro M hM k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h1 : M ≤ M ^ m := by
        calc
          M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ m := Nat.pow_le_pow_right (show 0 < M by omega) hm
      have h2 : 2 * M ^ m ≤ M * M ^ m := Nat.mul_le_mul_right _ hM
      rw [pow_succ']
      nlinarith
  let r := 8 * C + 4
  let B := 7 * r
  let M := C * (B + 1)
  have hM9B : M * 9 ^ B ≤ 10 ^ B - 1 := by
    have hM_lt : M < 2 ^ r :=
      (show M < r * r by dsimp only [M, B, r, C]; nlinarith).trans_le
        (hsq r (by dsimp only [r, C]; omega))
    have hpow7 : 2 * 9 ^ 7 ≤ 10 ^ 7 := by decide
    have hbase : 2 ^ r * 9 ^ B ≤ 10 ^ B := by
      calc
        2 ^ r * 9 ^ B = 2 ^ r * (9 ^ 7) ^ r := by dsimp only [B]; rw [pow_mul]
        _ = (2 * 9 ^ 7) ^ r := (mul_pow 2 (9 ^ 7) r).symm
        _ ≤ (10 ^ 7) ^ r := Nat.pow_le_pow_left hpow7 r
        _ = 10 ^ B := by dsimp only [B]; rw [← pow_mul]
    have hstrict : M * 9 ^ B < 10 ^ B :=
      (Nat.mul_lt_mul_of_pos_right hM_lt (by positivity)).trans_le hbase
    omega
  refine ⟨B, by dsimp only [B, r, C]; omega, fun k => ?_⟩
  cases k with
  | zero =>
    have hempty : S0 P (B * 0) = ∅ := by
      ext x
      simp only [S0, isMinStuck, Nat.mul_zero, pow_zero, Finset.mem_filter, Finset.mem_range,
        Finset.notMem_empty, iff_false, not_and]
      intro hx _ ⟨d, _, hd1, _, _⟩
      have h1 : 1 ≤ 10 ^ d := Nat.one_le_pow d 10 (by decide)
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  | succ k' =>
    let k := k' + 1
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have hlin : C * (B * k + 1) ≤ M * k := by dsimp only [M]; nlinarith
    have hmk : M * k ≤ M ^ k := hmpow M (by dsimp only [M, B, r, C]; nlinarith) k hk1
    calc
      (S0 P (B * k)).card ≤ C * (B * k + 1) * 9 ^ (B * k) := hS0_le (B * k)
      _ ≤ (M * k) * 9 ^ (B * k) := Nat.mul_le_mul_right _ hlin
      _ ≤ M ^ k * 9 ^ (B * k) := Nat.mul_le_mul_right _ hmk
      _ = M ^ k * (9 ^ B) ^ k := by rw [pow_mul]
      _ = (M * 9 ^ B) ^ k := (mul_pow M (9 ^ B) k).symm
      _ ≤ (10 ^ B - 1) ^ k := Nat.pow_le_pow_left hM9B k

end Sum301.StuckTransfer
