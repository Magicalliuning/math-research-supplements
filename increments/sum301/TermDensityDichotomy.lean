import PrefixTreeKraft

/-!
# Guarded nonzero-extension term exposure, unconditional term-vs-prefix density equality,
and the sharp 0-or-positive missing-term cone dichotomy on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Bridges the prefix-tree theory (`prefSet`, `rightDef`, `S0`, `S1`) directly back to the
actual term-counting function `termsBelow a n := |Set.range a ∩ [0, 10^n)|` of OEIS A301743:

1. **Guarded nonzero-extension term exposure & explicit missing-term cone obstruction**
   (`guarded_nz_ext_implies_mem_range`, `missing_term_forbids_nz_ext`,
    `missing_term_forbids_cone_prefix`, `missing_term_forbids_cone_range`,
    `missing_term_forces_pos_missing_density`):
   - On OEIS A301743 (`IsLexEarliest a`), if ANY positive integer `x > 0` has ANY nonzero
     single-digit right extension `10 * x + d` (`1 ≤ d < 10`) in `postSeedPref a`, then
     `x` MUST ALREADY BE AN ACTUAL TERM OF `a` (`∃ i, a i = x`).
   - Consequently, if even ONE positive integer `m > 0` is omitted from OEIS A301743, then
     at every scale `n ≥ (D m).length + 3`, ALL `9 * 10^(n - (D m).length - 1)` integers in
     `[0, 10^n)` starting with `D m ++ [d]` (`1 ≤ d < 10`) are permanently absent from
     `Set.range a`, forcing `9 * 10^n ≤ 10^((D m).length + 1) * (10^n - |termsBelow a n|)`.

2. **Unconditional `noNzExt` Kraft bound and `o(10^n)` term-vs-prefix density equality**
   (`nine_mul_noNzExt_le_missingExtSum`, `kraft_noNzExt_nat`, `unconditional_noNzExt_vanishing_pow10`,
    `termsBelow_le_prefSet_add_seed`, `prefSet_le_termsBelow_add_noNzExt_add_one`,
    `term_prefix_gap_vanishing`):
   - Every post-seed prefix `x > 0` is either an actual term of `a` or lies in `noNzExt`
     (missing all 9 nonzero right extensions), which obeys the Kraft bound
     `|prefSet P n| + 9 * ∑ t < n, 10^(n - 1 - t) * |noNzExt P t| ≤ 10^n` and vanishes as `o(10^n)`.
   - Hence **completely unconditionally** on OEIS A301743:
     `|(termsBelow a n).card - (prefSet (postSeedPref a) n).card| = o(10^n)`.

3. **Sharp 0-or-positive missing-term dichotomy, upper-density equivalences, and permutation closures**
   (`pos_upper_term_density_iff_pos_lower_prefix_density`,
    `pos_lower_term_density_iff_pos_lower_prefix_density`,
    `pos_upper_term_density_iff_pos_lower_term_density`,
    `pos_upper_term_density_iff_sum_R_div_A_bounded`,
    `upper_term_density_one_implies_permutation`,
    `permutation_iff_term_density_one`,
    `zero_or_positive_missing_term_dichotomy`,
    `pos_upper_term_density_implies_disjunctive_and_runs`,
    `pos_upper_term_density_and_S0_implies_permutation`,
    `pos_upper_term_density_and_S1_implies_permutation`):
   - Positive upper term density along `10^n` ↔ positive lower term density along `10^n` ↔
     positive lower prefix density ↔ summable relative right-branching deficit `∑ |R n| / |A n| < ∞`.
   - **Exact equivalence**: OEIS A301743 is a permutation of `ℕ+` ↔ lower term density `1` ↔
     upper term density `1` along powers of `10`.
   - **Sharp 0-or-positive missing-term dichotomy**: either `|termsBelow a n| = 10^n - 1` for
     every `n ≥ 1` (full permutation), OR there exists `m > 0` whose decimal cone locks
     `9 * 10^n ≤ 10^((D m).length + 1) * (10^n - |termsBelow a n|)` for every `n ≥ (D m).length + 3`.
   - Positive upper term density + `S0 = o(A)` (or `+ S1 = o(A)`) implies A301743 is a permutation of `ℕ+`.
-/

namespace Sum301.TermDensityDichotomy
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.Lookahead Sum301.StuckTransfer
open Sum301.PrefixDensityClosure Sum301.TailWordAvoidance Sum301.AltSumCarryParity
open Sum301.PrefixTreeKraft
open scoped Classical

/-- Actual terms of `a` lying below `10^n`: `Set.range a ∩ [0, 10^n)`. -/
noncomputable def termsBelow (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun x => ∃ i, a i = x)

/-- Prefixes at width `n` having NO nonzero single-digit right extension in `P`. -/
noncomputable def noNzExt (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (prefSet P n).filter (fun x => ∀ d, 1 ≤ d → d < 10 → ¬ P (10 * x + d))

private theorem postSeedPref_zero_tdd (a : ℕ → ℕ) : postSeedPref a 0 :=
  ⟨12, le_rfl, by simp⟩

private theorem postSeedPref_div_tdd (a : ℕ → ℕ) :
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

private theorem postSeedPref_div_pow_tdd (a : ℕ → ℕ) :
    ∀ k x, postSeedPref a x → postSeedPref a (x / 10 ^ k) := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact postSeedPref_div_tdd a _ (ih x hx)

private theorem lt_ten_pow_D_len_tdd (z : ℕ) : z < 10 ^ (D z).length := by
  simpa only [D, List.length_reverse] using
    (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl

private theorem seed_lt_thousand {a : ℕ → ℕ} (ha : IsLexEarliest a) {i : ℕ} (hi : i < 12) :
    a i < 1000 := by
  have hseed := (actual_queue ha).1.1 i (by omega)
  rw [hseed]
  interval_cases i <;> decide

/-! ### Part 1: Guarded nonzero-extension term exposure and missing-term cone obstruction -/

/-- **Guarded nonzero-extension term exposure**:
on OEIS A301743, if `x > 0` has ANY nonzero single-digit right extension `10 * x + d`
(`1 ≤ d < 10`) in `postSeedPref a`, then `x` MUST appear as an actual term `a i = x`. -/
theorem guarded_nz_ext_implies_mem_range {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {x d : ℕ} (hx : 0 < x) (hd1 : 1 ≤ d) (hd10 : d < 10)
    (hpost : postSeedPref a (10 * x + d)) :
    ∃ i, a i = x := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut := Inventory.guards ha hv
  obtain ⟨n, hn12, hpre⟩ := hpost
  have hD : D (10 * x + d) = D x ++ [d] := by
    have hdig := Nat.digits_add 10 (by decide : 1 < 10) d x hd10 (Or.inl (by omega))
    rw [Nat.add_comm] at hdig
    unfold D
    rw [hdig, List.reverse_cons]
  obtain ⟨v, hv_eq⟩ := hpre
  have hfull : D (a n) = D x ++ d :: v := by
    change (D (10 * x + d)) ++ v = D (a n) at hv_eq
    rw [← hv_eq, hD, List.append_assoc]
    rfl
  obtain ⟨i, _, hi⟩ := cut n hn12 x d v hx (by omega) hfull
  exact ⟨i, hi⟩

/-- Any missing positive integer `m ∉ Set.range a` has NO nonzero right extension in `postSeedPref a`. -/
theorem missing_term_forbids_nz_ext {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m) {d : ℕ} (hd1 : 1 ≤ d) (hd10 : d < 10) :
    ¬ postSeedPref a (10 * m + d) := by
  intro hpost
  obtain ⟨i, hi⟩ := guarded_nz_ext_implies_mem_range ha hm hd1 hd10 hpost
  exact hmiss i hi

/-- Any missing positive integer `m ∉ Set.range a` forbids the ENTIRE decimal cone
`(10 * m + d) * 10^k + r` (`1 ≤ d < 10`, `r < 10^k`) from `postSeedPref a`. -/
theorem missing_term_forbids_cone_prefix {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m)
    {d k r : ℕ} (hd1 : 1 ≤ d) (hd10 : d < 10) (hr : r < 10 ^ k) :
    ¬ postSeedPref a ((10 * m + d) * 10 ^ k + r) := by
  intro hpost
  have hdiv := postSeedPref_div_pow_tdd a k _ hpost
  have hq : ((10 * m + d) * 10 ^ k + r) / 10 ^ k = 10 * m + d := by
    rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [hq] at hdiv
  exact missing_term_forbids_nz_ext ha hm hmiss hd1 hd10 hdiv

/-- For `k ≥ 2`, the entire decimal cone `(10 * m + d) * 10^k + r` (`1 ≤ d < 10`, `r < 10^k`)
is completely disjoint from `Set.range a` (including all seed terms `a 0..a 11`). -/
theorem missing_term_forbids_cone_range {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m)
    {d k r : ℕ} (hd1 : 1 ≤ d) (hd10 : d < 10) (hk2 : 2 ≤ k) (hr : r < 10 ^ k) :
    ∀ i, a i ≠ (10 * m + d) * 10 ^ k + r := by
  intro i hi
  by_cases hi12 : i < 12
  · have hlt := seed_lt_thousand ha hi12
    have hpow : 100 ≤ 10 ^ k := by
      calc 100 = 10 ^ 2 := by decide
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk2
    have hge : 1100 ≤ (10 * m + d) * 10 ^ k + r := by nlinarith
    omega
  · have hpost : postSeedPref a ((10 * m + d) * 10 ^ k + r) :=
      ⟨i, by omega, by rw [hi]⟩
    exact missing_term_forbids_cone_prefix ha hm hmiss hd1 hd10 hr hpost

/-- **Explicit positive missing-term density from a single omitted integer**:
if `m > 0` never appears in OEIS A301743, then at every scale `n ≥ (D m).length + 3`,
`9 * 10^(n - (D m).length - 1) ≤ 10^n - (termsBelow a n).card`, and hence
`9 * 10^n ≤ 10^((D m).length + 1) * (10^n - (termsBelow a n).card)`. -/
theorem missing_term_forces_pos_missing_density {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m) {n : ℕ} (hn : (D m).length + 3 ≤ n) :
    9 * 10 ^ (n - (D m).length - 1) ≤ 10 ^ n - (termsBelow a n).card ∧
      9 * 10 ^ n ≤ 10 ^ ((D m).length + 1) * (10 ^ n - (termsBelow a n).card) := by
  let L := (D m).length
  let k := n - L - 1
  have hk2 : 2 ≤ k := by dsimp only [k, L]; omega
  let S := Finset.Ico 1 10 ×ˢ Finset.range (10 ^ k)
  let Cone := S.image (fun p : ℕ × ℕ => (10 * m + p.1) * 10 ^ k + p.2)
  let Miss := (Finset.range (10 ^ n)).filter (fun x => ¬ ∃ i, a i = x)
  have hpart : (termsBelow a n).card + Miss.card = 10 ^ n := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not (Finset.range (10 ^ n))
      (fun x => ∃ i, a i = x)
    rw [Finset.card_range] at h
    exact h
  have hsub : Cone ⊆ Miss := by
    intro y hy
    obtain ⟨⟨d, r⟩, hdr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hd, hr⟩ := Finset.mem_product.mp hdr
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd10 : d < 10 := (Finset.mem_Ico.mp hd).2
    have hr_lt : r < 10 ^ k := Finset.mem_range.mp hr
    have hm_lt : m < 10 ^ L := lt_ten_pow_D_len_tdd m
    have hmd_lt : 10 * m + d < 10 ^ (L + 1) := by rw [pow_succ']; omega
    have hy_lt : (10 * m + d) * 10 ^ k + r < 10 ^ n := by
      have h1 : (10 * m + d) * 10 ^ k + r < (10 * m + d + 1) * 10 ^ k := by nlinarith
      have h2 : (10 * m + d + 1) * 10 ^ k ≤ 10 ^ (L + 1) * 10 ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 10 ^ (L + 1) * 10 ^ k = 10 ^ n := by
        rw [← pow_add, show L + 1 + k = n by dsimp only [k, L]; omega]
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, ?_⟩
    rintro ⟨i, hi⟩
    exact missing_term_forbids_cone_range ha hm hmiss hd1 hd10 hk2 hr_lt i hi
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (10 * m + p.1) * 10 ^ k + p.2) ↑S := by
    intro p1 hp1 p2 hp2 heq
    have hr1 : p1.2 < 10 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hr2 : p2.2 < 10 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    dsimp only at heq
    have hrem : p1.2 = p2.2 := by
      have h1 := congrArg (· % 10 ^ k) heq
      rw [Nat.mul_comm _ (10 ^ k), Nat.mul_comm _ (10 ^ k),
        Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
      exact h1
    have hquot : 10 * m + p1.1 = 10 * m + p2.1 := by
      have hpos : 0 < 10 ^ k := by positivity
      have h1 : (10 * m + p1.1) * 10 ^ k = (10 * m + p2.1) * 10 ^ k := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos h1
    exact Prod.ext (by omega) hrem
  have hcard : Cone.card = 9 * 10 ^ k := by
    dsimp only [Cone]
    rw [Finset.card_image_of_injOn hinj]
    dsimp only [S]
    rw [Finset.card_product, Nat.card_Ico, Finset.card_range]
  have h1 : 9 * 10 ^ k ≤ 10 ^ n - (termsBelow a n).card := by
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega
  have h2 : 9 * 10 ^ n ≤ 10 ^ (L + 1) * (10 ^ n - (termsBelow a n).card) := by
    have hmul := Nat.mul_le_mul_left (10 ^ (L + 1)) h1
    have hlhs : 10 ^ (L + 1) * (9 * 10 ^ k) = 9 * 10 ^ n := by
      calc
        10 ^ (L + 1) * (9 * 10 ^ k) = 9 * (10 ^ (L + 1) * 10 ^ k) := by ring
        _ = 9 * 10 ^ n := by rw [← pow_add, show L + 1 + k = n by dsimp only [k, L]; omega]
    rw [hlhs] at hmul
    exact hmul
  exact ⟨h1, h2⟩

/-! ### Part 2: `noNzExt` Kraft bound and unconditional `o(10^n)` term-vs-prefix equality -/

/-- Every prefix in `noNzExt P n` accounts for at least `9` missing extensions. -/
theorem nine_mul_noNzExt_le_missingExtSum (P : ℕ → Prop) (n : ℕ) :
    9 * (noNzExt P n).card ≤ missingExtSum P n := by
  unfold missingExtSum
  have hsub : noNzExt P n ⊆ prefSet P n := by
    intro x hx; simp only [noNzExt, Finset.mem_filter] at hx; exact hx.1
  calc
    9 * (noNzExt P n).card
        = ∑ _x ∈ noNzExt P n, 9 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ x ∈ noNzExt P n, missingExtCount P x := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [noNzExt, Finset.mem_filter] at hx
          have hIco : Finset.Ico 1 10 ⊆ (Finset.range 10).filter (fun d => ¬ P (10 * x + d)) := by
            intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
            have hd10 : d < 10 := (Finset.mem_Ico.mp hd).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd10, hx.2 d hd1 hd10⟩
          unfold missingExtCount
          have hcard := Finset.card_le_card hIco
          simpa [Nat.card_Ico] using hcard
    _ ≤ ∑ x ∈ prefSet P n, missingExtCount P x :=
          Finset.sum_le_sum_of_subset hsub

/-- **Kraft bound for `noNzExt`**: for every prefix-closed `P` and `n : ℕ`,
`(prefSet P n).card + 9 * ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (noNzExt P t).card ≤ 10 ^ n`. -/
theorem kraft_noNzExt_nat (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (n : ℕ) :
    (prefSet P n).card +
      9 * ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (noNzExt P t).card ≤ 10 ^ n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.add_zero, pow_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ n ih =>
    have hstep := A_succ_add_missingExtSum_eq P hdiv n
    have h9 := nine_mul_noNzExt_le_missingExtSum P n
    have h10ih := Nat.mul_le_mul_left 10 ih
    rw [Nat.mul_add, ← pow_succ'] at h10ih
    have hsum_eq : 9 * ∑ t ∈ Finset.range (n + 1), 10 ^ (n - t) * (noNzExt P t).card =
        10 * (9 * ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (noNzExt P t).card) +
          9 * (noNzExt P n).card := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.mul_add]
      congr 1
      rw [show 10 * (9 * ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (noNzExt P t).card) =
          9 * (10 * ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (noNzExt P t).card) by ring]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t < n := Finset.mem_range.mp ht
      rw [← Nat.mul_assoc, ← pow_succ', show n - 1 - t + 1 = n - t by omega]
    have hsimp : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsimp, hsum_eq]
    omega

/-- **Unconditional `|noNzExt P t| = o(10^t)`** for ANY prefix-closed `P`. -/
theorem unconditional_noNzExt_vanishing_pow10 (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) :
    ∀ M, ∃ N, ∀ t ≥ N, M * (noNzExt P t).card ≤ 10 ^ t := by
  intro M
  obtain ⟨N, hN⟩ := unconditional_R_vanishing_pow10 P hdiv M
  refine ⟨N, fun t ht => ?_⟩
  have hsub : noNzExt P t ⊆ rightDef P t := by
    intro x hx
    simp only [noNzExt, rightDef, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, 1, by decide, hx.2 1 (by decide) (by decide)⟩
  exact (Nat.mul_le_mul_left M (Finset.card_le_card hsub)).trans (hN t ht)

/-- Upper sandwich: `(termsBelow a n).card ≤ (prefSet (postSeedPref a) n).card + 12`. -/
theorem termsBelow_le_prefSet_add_seed (a : ℕ → ℕ) (n : ℕ) :
    (termsBelow a n).card ≤ (prefSet (postSeedPref a) n).card + 12 := by
  have hsub : termsBelow a n ⊆ prefSet (postSeedPref a) n ∪ (Finset.range 12).image a := by
    intro x hx
    obtain ⟨hx_lt, i, hi⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_union]
    by_cases hi12 : i < 12
    · right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi12, hi⟩
    · left
      exact Finset.mem_filter.mpr ⟨hx_lt, ⟨i, by omega, by rw [hi]⟩⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hseed : ((Finset.range 12).image a).card ≤ 12 :=
    Finset.card_image_le.trans (by simp)
  omega

/-- Lower sandwich: on OEIS A301743, every positive prefix outside `noNzExt` is an actual term of `a`:
`(prefSet (postSeedPref a) n).card ≤ (termsBelow a n).card + (noNzExt (postSeedPref a) n).card + 1`. -/
theorem prefSet_le_termsBelow_add_noNzExt_add_one {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    (prefSet (postSeedPref a) n).card ≤
      (termsBelow a n).card + (noNzExt (postSeedPref a) n).card + 1 := by
  have hsub : prefSet (postSeedPref a) n ⊆
      termsBelow a n ∪ noNzExt (postSeedPref a) n ∪ {0} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases hx0 : x = 0
    · right; exact hx0
    · left
      by_cases hnz : ∃ d, 1 ≤ d ∧ d < 10 ∧ postSeedPref a (10 * x + d)
      · left
        obtain ⟨d, hd1, hd10, hpost⟩ := hnz
        have hmem := guarded_nz_ext_implies_mem_range ha (Nat.pos_of_ne_zero hx0) hd1 hd10 hpost
        have hx_lt : x < 10 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hmem⟩
      · right
        push Not at hnz
        simp only [noNzExt, Finset.mem_filter]
        exact ⟨hx, hnz⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (termsBelow a n) (noNzExt (postSeedPref a) n)
  simp only [Finset.card_singleton] at h1
  omega

/-- **Unconditional `o(10^n)` term-vs-prefix density equality on OEIS A301743**:
for EVERY `M`, eventually both `M * (|A n| - |termsBelow a n|) ≤ 10^n` and
`M * (|termsBelow a n| - |A n|) ≤ 10^n`. -/
theorem term_prefix_gap_vanishing {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ∀ M, ∃ N, ∀ n ≥ N,
      M * ((prefSet (postSeedPref a) n).card - (termsBelow a n).card) ≤ 10 ^ n ∧
      M * ((termsBelow a n).card - (prefSet (postSeedPref a) n).card) ≤ 10 ^ n := by
  intro M
  obtain ⟨N1, hN1⟩ := unconditional_noNzExt_vanishing_pow10 (postSeedPref a)
    (postSeedPref_div_tdd a) (2 * M)
  refine ⟨max N1 (12 * M + 2), fun n hn => ?_⟩
  have hpow_big : 12 * M + 2 ≤ 10 ^ n :=
    (show 12 * M + 2 ≤ n by omega).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  have hup := termsBelow_le_prefSet_add_seed a n
  have hlo := prefSet_le_termsBelow_add_noNzExt_add_one ha n
  have hno := hN1 n ((le_max_left _ _).trans hn)
  constructor
  · have hdiff : (prefSet (postSeedPref a) n).card - (termsBelow a n).card ≤
        (noNzExt (postSeedPref a) n).card + 1 := by omega
    have hmul : 2 * M * ((prefSet (postSeedPref a) n).card - (termsBelow a n).card) ≤
        2 * M * (noNzExt (postSeedPref a) n).card + 2 * M := by
      have := Nat.mul_le_mul_left (2 * M) hdiff
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have h2eq : 2 * M * ((prefSet (postSeedPref a) n).card - (termsBelow a n).card) =
        2 * (M * ((prefSet (postSeedPref a) n).card - (termsBelow a n).card)) := by ring
    omega
  · have hdiff : (termsBelow a n).card - (prefSet (postSeedPref a) n).card ≤ 12 := by omega
    have hmul : M * ((termsBelow a n).card - (prefSet (postSeedPref a) n).card) ≤ 12 * M := by
      calc M * ((termsBelow a n).card - (prefSet (postSeedPref a) n).card) ≤ M * 12 :=
            Nat.mul_le_mul_left M hdiff
        _ = 12 * M := by ring
    omega

/-! ### Part 3: Term-density equivalences, 0-or-positive missing-term dichotomy, and closures -/

private theorem termsBelow_card_pos_of_pos {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (termsBelow a n).card := by
  have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  have h1lt : 1 < 10 ^ n := by
    calc 1 < 10 ^ 1 := by decide
    _ ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1lt, ⟨0, ha0⟩⟩⟩

/-- **Exact equivalence**: positive upper term density along `10^n` ↔ positive lower prefix density. -/
theorem pos_upper_term_density_iff_pos_lower_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card) ↔
      (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card) := by
  constructor
  · rintro ⟨c, hc, hup⟩
    have hupper_pref : ∃ c' > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c' * (prefSet (postSeedPref a) n).card := by
      refine ⟨2 * c, by omega, fun N => ?_⟩
      obtain ⟨n, hn, htn⟩ := hup (max N (24 * c))
      refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
      have hseed := termsBelow_le_prefSet_add_seed a n
      have h24 : 24 * c ≤ 10 ^ n :=
        (show 24 * c ≤ n by omega).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
      have hmul : 2 * c * (termsBelow a n).card ≤
          2 * c * (prefSet (postSeedPref a) n).card + 24 * c := by
        have := Nat.mul_le_mul_left (2 * c) hseed
        rw [Nat.mul_add] at this
        have h24eq : 2 * c * 12 = 24 * c := by ring
        omega
      have h2t : 2 * 10 ^ n ≤ 2 * c * (termsBelow a n).card := by
        have := Nat.mul_le_mul_left 2 htn
        have h2eq : 2 * (c * (termsBelow a n).card) = 2 * c * (termsBelow a n).card := by ring
        omega
      omega
    obtain ⟨c', hc', hdens⟩ :=
      (pos_upper_density_iff_pos_lower_density (postSeedPref a) (postSeedPref_div_tdd a)).mp hupper_pref
    exact ⟨c', hc', hdens⟩
  · rintro ⟨c, hc, hdens⟩
    obtain ⟨N0, hN0⟩ := term_prefix_gap_vanishing ha (2 * c)
    refine ⟨2 * c, by omega, fun N => ?_⟩
    let n := max N N0
    refine ⟨n, le_max_left _ _, ?_⟩
    have hgap := (hN0 n (le_max_right _ _)).1
    have hAn := hdens n
    have h2A : 2 * 10 ^ n ≤ 2 * c * (prefSet (postSeedPref a) n).card := by
      have := Nat.mul_le_mul_left 2 hAn
      have h2eq : 2 * (c * (prefSet (postSeedPref a) n).card) =
          2 * c * (prefSet (postSeedPref a) n).card := by ring
      omega
    have hsplit : (prefSet (postSeedPref a) n).card ≤
        (termsBelow a n).card + ((prefSet (postSeedPref a) n).card - (termsBelow a n).card) := by
      omega
    have hmul := Nat.mul_le_mul_left (2 * c) hsplit
    rw [Nat.mul_add] at hmul
    omega

/-- **Exact equivalence**: positive lower term density (`∀ n ≥ 1`) ↔ positive lower prefix density. -/
theorem pos_lower_term_density_iff_pos_lower_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ n ≥ 1, 10 ^ n ≤ c * (termsBelow a n).card) ↔
      (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card) := by
  constructor
  · rintro ⟨c, hc, hlo⟩
    exact (pos_upper_term_density_iff_pos_lower_prefix_density ha).mp
      ⟨c, hc, fun N => ⟨max N 1, le_max_left _ _, hlo _ (le_max_right _ _)⟩⟩
  · rintro ⟨c, hc, hdens⟩
    obtain ⟨N0, hN0⟩ := term_prefix_gap_vanishing ha (2 * c)
    refine ⟨max (2 * c) (10 ^ N0), by positivity, fun n hn1 => ?_⟩
    by_cases hn : n < N0
    · have hpos := termsBelow_card_pos_of_pos ha hn1
      calc
        10 ^ n ≤ 10 ^ N0 := Nat.pow_le_pow_right (by decide) hn.le
        _ ≤ max (2 * c) (10 ^ N0) := le_max_right _ _
        _ = max (2 * c) (10 ^ N0) * 1 := (Nat.mul_one _).symm
        _ ≤ max (2 * c) (10 ^ N0) * (termsBelow a n).card := Nat.mul_le_mul_left _ hpos
    · have hgap := (hN0 n (Nat.le_of_not_lt hn)).1
      have hAn := hdens n
      have h2A : 2 * 10 ^ n ≤ 2 * c * (prefSet (postSeedPref a) n).card := by
        have := Nat.mul_le_mul_left 2 hAn
        have h2eq : 2 * (c * (prefSet (postSeedPref a) n).card) =
            2 * c * (prefSet (postSeedPref a) n).card := by ring
        omega
      have hsplit : (prefSet (postSeedPref a) n).card ≤
          (termsBelow a n).card + ((prefSet (postSeedPref a) n).card - (termsBelow a n).card) := by
        omega
      have hmul := Nat.mul_le_mul_left (2 * c) hsplit
      rw [Nat.mul_add] at hmul
      have h2c : 10 ^ n ≤ 2 * c * (termsBelow a n).card := by omega
      exact h2c.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- **Exact equivalence**: on OEIS A301743, positive UPPER term density along `10^n` is
equivalent to positive LOWER term density along `10^n`. -/
theorem pos_upper_term_density_iff_pos_lower_term_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card) ↔
      (∃ c > 0, ∀ n ≥ 1, 10 ^ n ≤ c * (termsBelow a n).card) :=
  (pos_upper_term_density_iff_pos_lower_prefix_density ha).trans
    (pos_lower_term_density_iff_pos_lower_prefix_density ha).symm

/-- **Exact equivalence**: positive upper term density ↔ summable relative right-branching deficit. -/
theorem pos_upper_term_density_iff_sum_R_div_A_bounded {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card) ↔
      (∃ M : ℚ, ∀ N,
        ∑ n ∈ Finset.range N,
          ((rightDef (postSeedPref a) n).card : ℚ) / (prefSet (postSeedPref a) n).card ≤ M) :=
  (pos_upper_term_density_iff_pos_lower_prefix_density ha).trans
    (pos_density_iff_sum_R_div_A_bounded (postSeedPref a) (postSeedPref_zero_tdd a)
      (postSeedPref_div_tdd a))

/-- **Upper term density `1` along powers of `10` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem upper_term_density_one_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hup : ∀ L, ∃ N, ∃ n ≥ N, L * (10 ^ n - (termsBelow a n).card) ≤ 10 ^ n) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m hm
  by_contra hmiss
  push Not at hmiss
  let L0 := (D m).length
  obtain ⟨_, n, _, hLn⟩ := hup (10 ^ (L0 + 3))
  have h0not : 0 ∉ termsBelow a n := by
    simp only [termsBelow, Finset.mem_filter, not_and]
    rintro _ ⟨i, hi⟩
    have := hv.1 i
    omega
  have hlt_pow : (termsBelow a n).card < 10 ^ n := by
    have hssub : termsBelow a n ⊂ Finset.range (10 ^ n) := by
      have hsub : termsBelow a n ⊆ Finset.range (10 ^ n) := Finset.filter_subset _ _
      rw [Finset.ssubset_iff_of_subset hsub]
      exact ⟨0, Finset.mem_range.mpr (by positivity), h0not⟩
    have h := Finset.card_lt_card hssub
    simpa [Finset.card_range] using h
  have hdiff_pos : 1 ≤ 10 ^ n - (termsBelow a n).card := by omega
  have hpow_ge : 10 ^ (L0 + 3) ≤ 10 ^ n := by
    calc 10 ^ (L0 + 3) = 10 ^ (L0 + 3) * 1 := (Nat.mul_one _).symm
    _ ≤ 10 ^ (L0 + 3) * (10 ^ n - (termsBelow a n).card) := Nat.mul_le_mul_left _ hdiff_pos
    _ ≤ 10 ^ n := hLn
  have hn_ge : L0 + 3 ≤ n := by
    by_contra! hlt
    have hpow_lt : 10 ^ n < 10 ^ (L0 + 3) := Nat.pow_lt_pow_right (by decide : 1 < 10) hlt
    omega
  have hcone := (missing_term_forces_pos_missing_density ha hm hmiss hn_ge).2
  have hle_L : 10 ^ (L0 + 1) ≤ 10 ^ (L0 + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h9 : 9 * 10 ^ n ≤ 10 ^ (L0 + 3) * (10 ^ n - (termsBelow a n).card) :=
    hcone.trans (Nat.mul_le_mul_right _ hle_L)
  have h10pos : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by decide)
  omega

/-- **Exact 3-way term-density permutation equivalence on OEIS A301743**:
permutation of `ℕ+` ↔ lower term density `1` ↔ upper term density `1` along powers of `10`. -/
theorem permutation_iff_term_density_one {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ((Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ↔
      (∀ L, ∃ N, ∀ n ≥ N, L * (10 ^ n - (termsBelow a n).card) ≤ 10 ^ n)) ∧
    ((∀ L, ∃ N, ∀ n ≥ N, L * (10 ^ n - (termsBelow a n).card) ≤ 10 ^ n) ↔
      (∀ L, ∃ n, L * (10 ^ n - (termsBelow a n).card) ≤ 10 ^ n)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hperm_to_lo : (∀ m : ℕ, 0 < m → ∃ n, a n = m) →
      ∀ L, ∃ N, ∀ n ≥ N, L * (10 ^ n - (termsBelow a n).card) ≤ 10 ^ n := by
    intro hsurj L
    refine ⟨L + 1, fun n hn => ?_⟩
    have hset : termsBelow a n = Finset.Ico 1 (10 ^ n) := by
      ext x
      simp only [termsBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, i, rfl⟩
        exact ⟨hv.1 i, hx⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨hx2, hsurj x hx1⟩
    have hcard : (termsBelow a n).card = 10 ^ n - 1 := by
      rw [hset, Nat.card_Ico]
    have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by decide)
    have hdiff : 10 ^ n - (termsBelow a n).card = 1 := by omega
    rw [hdiff, Nat.mul_one]
    exact (show L ≤ n by omega).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  constructor
  · constructor
    · intro hperm; exact hperm_to_lo hperm.2.2
    · intro hlo
      exact upper_term_density_one_implies_permutation ha
        (fun L => by obtain ⟨N, hN⟩ := hlo L; exact ⟨N, N, le_rfl, hN N le_rfl⟩)
  · constructor
    · intro hlo L; obtain ⟨N, hN⟩ := hlo L; exact ⟨N, hN N le_rfl⟩
    · intro hup
      have hperm := upper_term_density_one_implies_permutation ha
        (fun L => by obtain ⟨n, hn⟩ := hup L; exact ⟨0, n, Nat.zero_le n, hn⟩)
      exact hperm_to_lo hperm.2.2

/-- **CROWN JEWEL — Sharp 0-or-positive missing-term cone dichotomy on OEIS A301743**:
either OEIS A301743 is a permutation of `ℕ+` (`(termsBelow a n).card = 10^n - 1` for all `n ≥ 1`),
OR there exists an explicit omitted positive integer `m > 0` whose decimal cone forces
`9 * 10^n ≤ 10^((D m).length + 1) * (10^n - (termsBelow a n).card)` at EVERY scale `n ≥ (D m).length + 3`. -/
theorem zero_or_positive_missing_term_dichotomy {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ((Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ∧
      ∀ n ≥ 1, (termsBelow a n).card = 10 ^ n - 1) ∨
    (∃ m > 0, (∀ i, a i ≠ m) ∧ ∀ n ≥ (D m).length + 3,
      9 * 10 ^ n ≤ 10 ^ ((D m).length + 1) * (10 ^ n - (termsBelow a n).card)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  by_cases hsurj : ∀ m : ℕ, 0 < m → ∃ n, a n = m
  · left
    refine ⟨⟨hv.2.1, hv.1, hsurj⟩, fun n _ => ?_⟩
    have hset : termsBelow a n = Finset.Ico 1 (10 ^ n) := by
      ext x
      simp only [termsBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, i, rfl⟩; exact ⟨hv.1 i, hx⟩
      · rintro ⟨hx1, hx2⟩; exact ⟨hx2, hsurj x hx1⟩
    rw [hset, Nat.card_Ico]
  · right
    push Not at hsurj
    obtain ⟨m, hm, hmiss⟩ := hsurj
    exact ⟨m, hm, hmiss, fun n hn => (missing_term_forces_pos_missing_density ha hm hmiss hn).2⟩

/-- **Positive upper term density alone forces disjunctivity, unbounded `v10`,
unbounded `maxNineRun`, and universal modular non-constancy on OEIS A301743**. -/
theorem pos_upper_term_density_implies_disjunctive_and_runs {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card) :
    (∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n) ∧
    (∀ r N, ∃ i ≥ N, 10 ^ r ∣ a i) ∧
    (∀ K N, ∃ i ≥ N, K ≤ maxNineRun (D (a i))) ∧
    (∀ q c0 N, 2 ≤ q → ∃ i ≥ N, a i % q ≠ c0 % q) := by
  obtain ⟨c', hc', hdens⟩ :=
    (pos_upper_term_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact ⟨fun w hw => pos_density_implies_raw_disjunctive hc' hdens hw,
    fun r N => pos_density_implies_v10_unbounded ha hdens r N,
    fun K N => pos_density_implies_maxNineRun_unbounded hdens K N,
    fun q c0 N hq => pos_density_rules_out_eventual_const_mod ha hdens hq N⟩

/-- **Direct 2-hypothesis permutation closure from positive upper term density + `S0 = o(A)`**. -/
theorem pos_upper_term_density_and_S0_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card)
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_upper_term_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact pos_density_and_S0_implies_permutation ha hdens hS0

/-- **Dual 2-hypothesis permutation closure from positive upper term density + `S1 = o(A)`**. -/
theorem pos_upper_term_density_and_S1_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S1 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_upper_term_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact pos_density_and_S1_implies_permutation ha hdens hS1

end Sum301.TermDensityDichotomy
