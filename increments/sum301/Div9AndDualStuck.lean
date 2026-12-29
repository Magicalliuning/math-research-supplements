import Div7Collapse
import ExactFlow

/-!
# Universal carry-start bounds, AM-GM quartic queue ceiling, unified `{3, 7, 9}` `v10` lock,
eventual `9 ∣ a i` exact channel collapse, and 4-way minimal-stuck / failed-shift equivalence
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Establishes four new structural pillars for OEIS A301743:

1. **Universal base-10 carry-to-`nzDeficit` + `carryStarts` law and AM-GM `(1/16) n⁴` queue ceiling
   (`carries_le_zeroCarries_add_carryContinueOverlap_add_carryStarts`,
   `carries_le_nzDeficit_add_carryStarts`,
   `carries_le_nzDeficit_add_freeCarryDeaths_add_carryAbsorbs`,
   `queue_zeroRun_le_sumZeroRun`, `queue_len_amgm_sum_nz`, `queue_len_le_quartic_sharp`)**:
   - Unconditionally for ALL `x, y : ℕ`,
     `carries x y ≤ zeroCarries x y + carryContinueOverlap x y + carryStarts x y`,
     whence `carries x y ≤ nzDeficit x y + carryStarts x y = nzDeficit x y + freeCarryDeaths x y + carryAbsorbs x y`.
   - Applying AM-GM to `ZeroCarries.sumZeroRun_add_queue_nz_le` yields the exact quadratic
     coupling `4 * (D r).length ≤ (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i)) ^ 2` and sharpens the
     unconditional quartic queue-length ceiling by `8×` to
     `16 * (D r).length ≤ (n * (n + 1) + 4) ^ 2`.

2. **Unified `q ∈ {3, 7, 9}` common-tail non-increasing `v10` law
   (`v10_add_nz_le_len`, `v10_add_eq_min_of_tail_div3_7_9`,
   `v10_add_eq_min_of_tail_div3_7_9_of_nz`, `greedy_div3_7_9_v10_eq_min_of_nz`)**:
   - Unconditionally for every `z > 0`, `v10 z + nz z ≤ (D z).length`.
   - For ANY `q ∈ {3, 7, 9}`, if `x, y > 0` have all digits past left-index `L` divisible by `q`
     and `min (v10 x) (v10 y) + (L + 1) < min (D x).length (D y).length` (in particular whenever
     `L + 1 < nz x` and `L + 1 < nz y`), then `v10 (x + y) = min (v10 x) (v10 y)`.

3. **Eventual `9 ∣ a i` (`{0, 9}`-tail) exact channel collapse
   (`bad9_queue_conservation`, `noCarryOverlap_le_of_tail_zero_nine`,
   `carryAbsorbs_le_of_tail_zero_nine`, `carryStarts_add_freeCarryDeaths_le_bad9_of_tail_zero_nine`,
   `carries_le_nzDeficit_add_bad9_of_tail_zero_nine`, `div9_linear_noCarryOverlap_and_carryAbsorbs`,
   `div9_sum_carryStarts_freeDeaths_le_queue_bad9`,
   `div9_sum_carries_le_nzDeficit_add_queue_bad9`)**:
   - In any `{0, 9}`-tail past `L`, both `noCarryOverlap` and `carryAbsorbs` are `≤ 2 * (L + 1)`,
     every carry start produces digit `8` and every free carry death produces digit `1` in
     disjoint columns (`carryStarts x y + freeCarryDeaths x y ≤ bad9 (x + y) + 2 * (L + 1)`),
     and `carries x y ≤ nzDeficit x y + bad9 (x + y) + 2 * (L + 1)`.
   - On A301743 under eventual `9 ∣ a i`, cumulative `noCarryOverlap + carryAbsorbs` collapses
     to linear `O(n)`, cumulative `carryStarts + freeCarryDeaths` is capped by `bad9 r + O(n)`,
     and cumulative `carries` is locked 1-to-1 to `∑ nzDeficit + bad9 r + O(n)`.

4. **Dual `S1` transfer and unconditional/conditional 4-way minimal-stuck equivalence
   (`stBelow_eq_S0_add_S1`, `stBelow_le_failedShiftBelow`, `S1_step_bound`,
   `S0_and_R_vanishing_implies_S1_vanishing`, `stuck_four_way_equivalence`,
   `S0_and_R_exp9_implies_stBelow_n_mul_exp9`)**:
   - Unconditionally, `(stBelow P n).card = (S0 P n).card + (S1 P n).card` and
     `(stBelow P n).card ≤ (failedShiftBelow P n).card ≤ 9 * (stBelow P n).card`.
   - For any right-truncation-closed `P`,
     `(S1 P (t + 1)).card ≤ 9 + 9 * (S0 P t).card + 9 * (S1 P t).card + 81 * t * (rightDef P t).card`.
   - Under `P 0`, right-truncation closure, and `(n + 1) * (rightDef P n).card = o(|A P n|)`,
     all four vanishing notions `S0 = o(A)`, `S1 = o(A)`, `stBelow = o(A)`, and
     `failedShiftBelow = o(A)` are equivalent (via the `18/19` geometric contraction).
-/

namespace Sum301.Div9AndDualStuck
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ModObstructions Sum301.Transport
open Sum301.ZeroCarries Sum301.ExactFlow Sum301.StuckTransfer Sum301.Div7Collapse
open Sum301.NzLengthTradeoff
open scoped Classical

/-! ### Part 1: Universal base-10 carry-start ceiling and AM-GM `(1/16) n⁴` queue bound -/

/-- **Universal columnwise base-10 carry decomposition bound**:
for ALL `x, y : ℕ`, every carry column is either a zero-producing carry, a carry-continuing
overlap, or a carry start:
`carries x y ≤ zeroCarries x y + carryContinueOverlap x y + carryStarts x y`. -/
theorem carries_le_zeroCarries_add_carryContinueOverlap_add_carryStarts (x y : ℕ) :
    carries x y ≤ zeroCarries x y + carryContinueOverlap x y + carryStarts x y := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  rw [← sum_carryAt_eq_carries hxy_lt]
  unfold zeroCarries zc carryContinueOverlap carryContinueOverlapM carryStarts carryStartM
  change ∑ k ∈ Finset.range M, carryAt x y (k + 1) ≤
    (∑ k ∈ Finset.range M, if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) +
    (∑ k ∈ Finset.range M, if digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y k = 1 ∧ carryAt x y (k + 1) = 1 then 1 else 0) +
    (∑ k ∈ Finset.range M, if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hstep := digit_add_carryAt x y k
  have hdx_lt : digit x k < 10 := Nat.mod_lt _ (by decide)
  have hdy_lt : digit y k < 10 := Nat.mod_lt _ (by decide)
  have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
  have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-- **Universal carry-to-`nzDeficit` + `carryStarts` bound**:
for ALL `x, y : ℕ`, `carries x y ≤ nzDeficit x y + carryStarts x y`. -/
theorem carries_le_nzDeficit_add_carryStarts (x y : ℕ) :
    carries x y ≤ nzDeficit x y + carryStarts x y := by
  have h1 := carries_le_zeroCarries_add_carryContinueOverlap_add_carryStarts x y
  have h2 := nzDeficit_eq_four_terms x y
  omega

/-- **Universal carry-to-`nzDeficit` + `freeCarryDeaths` + `carryAbsorbs` bound**:
for ALL `x, y : ℕ`, `carries x y ≤ nzDeficit x y + freeCarryDeaths x y + carryAbsorbs x y`. -/
theorem carries_le_nzDeficit_add_freeCarryDeaths_add_carryAbsorbs (x y : ℕ) :
    carries x y ≤ nzDeficit x y + freeCarryDeaths x y + carryAbsorbs x y := by
  have h1 := carries_le_nzDeficit_add_carryStarts x y
  have h2 := carryStarts_eq_freeDeaths_add_absorbs x y
  omega

/-- **Queue-remainder zero-run ceiling**: for any `Lag a (n + 1) r` on A301743,
`maxZeroRun (D r) ≤ sumZeroRun a n`. -/
theorem queue_zeroRun_le_sumZeroRun {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (lag : Lag a (n + 1) r) :
    maxZeroRun (D r) ≤ sumZeroRun a n := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hinf : D r <:+: digitStr (sums a) n := by
    refine ⟨digitStr a (n + 1), [], ?_⟩
    have hlag : digitStr (sums a) n = digitStr a (n + 1) ++ D r := by
      unfold Lag at lag
      simpa using lag
    simpa using hlag.symm
  have hpos_sum : ∀ i, 0 < sums a i := fun i => Nat.add_pos_left (hv.1 i) _
  exact (maxZeroRun_mono hinf).trans (maxZeroRun_digitStr_le hpos_sum n)

/-- **Unconditional AM-GM quadratic coupling between queue length and cumulative `nz`**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`4 * (D r).length ≤ (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i)) ^ 2`. -/
theorem queue_len_amgm_sum_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    4 * (D r).length ≤ (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i)) ^ 2 := by
  have hlen : (D r).length ≤ nz r * (maxZeroRun (D r) + 1) :=
    len_le_nz_mul_maxZeroRun_succ r
  have hzr : maxZeroRun (D r) ≤ sumZeroRun a n := queue_zeroRun_le_sumZeroRun ha lag
  have hjoint := sumZeroRun_add_queue_nz_le ha hn lag
  have hsum : nz r + (maxZeroRun (D r) + 1) ≤ 3 + ∑ i ∈ Finset.Ico 1 n, nz (a i) := by omega
  have hamgm : 4 * (nz r * (maxZeroRun (D r) + 1)) ≤ (nz r + (maxZeroRun (D r) + 1)) ^ 2 := by
    nlinarith [sq_nonneg ((nz r : ℤ) - (maxZeroRun (D r) + 1 : ℤ))]
  have hsq : (nz r + (maxZeroRun (D r) + 1)) ^ 2 ≤ (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i)) ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  calc
    4 * (D r).length ≤ 4 * (nz r * (maxZeroRun (D r) + 1)) := Nat.mul_le_mul_left 4 hlen
    _ ≤ (nz r + (maxZeroRun (D r) + 1)) ^ 2 := hamgm
    _ ≤ (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i)) ^ 2 := hsq

/-- **Sharpened `(1/16) n⁴` unconditional quartic queue-length ceiling**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`16 * (D r).length ≤ (n * (n + 1) + 4) ^ 2` (an `8×` constant improvement over `PolyLength.queue_len_le_quartic`). -/
theorem queue_len_le_quartic_sharp {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    16 * (D r).length ≤ (n * (n + 1) + 4) ^ 2 := by
  have hamgm := queue_len_amgm_sum_nz ha hn lag
  have hsum_ico : 2 * ∑ i ∈ Finset.Ico 1 n, nz (a i) ≤ n * (n + 1) - 2 := by
    have hle : ∑ i ∈ Finset.Ico 1 n, nz (a i) ≤ ∑ i ∈ Finset.Ico 1 n, (i + 1) :=
      Finset.sum_le_sum (fun i _ => greedy_nz_le_index_all ha i)
    have hid : 2 * ∑ i ∈ Finset.Ico 1 n, (i + 1) + 2 = n * (n + 1) := by
      clear hle hamgm lag
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
        nlinarith
    have hmul : 2 * ∑ i ∈ Finset.Ico 1 n, nz (a i) ≤ 2 * ∑ i ∈ Finset.Ico 1 n, (i + 1) :=
      Nat.mul_le_mul_left 2 hle
    omega
  have h2sum : 2 * (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i)) ≤ n * (n + 1) + 4 := by
    have hge2 : 2 ≤ n * (n + 1) := by nlinarith
    omega
  calc
    16 * (D r).length = 4 * (4 * (D r).length) := by ring
    _ ≤ 4 * (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i)) ^ 2 := Nat.mul_le_mul_left 4 hamgm
    _ = (2 * (3 + ∑ i ∈ Finset.Ico 1 n, nz (a i))) ^ 2 := by ring
    _ ≤ (n * (n + 1) + 4) ^ 2 := Nat.pow_le_pow_left h2sum 2

/-! ### Part 2: Unified `q ∈ {3, 7, 9}` common-tail non-increasing `v10` law -/

private theorem digit_eq_getD_digits_u (z k : ℕ) :
    digit z k = (Nat.digits 10 z).getD k 0 := by
  induction k generalizing z with
  | zero =>
    by_cases hz : z = 0
    · subst hz; simp [digit]
    · have hcons := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hz)
      rw [hcons]
      simp [digit]
  | succ k ih =>
    by_cases hz : z = 0
    · subst hz; simp [digit]
    · have hcons := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hz)
      have hdig : digit z (k + 1) = digit (z / 10) k := by
        unfold digit
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hdig, ih (z / 10), hcons]
      simp

private theorem digit_eq_D_getElem_u {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  have hk' : k < (Nat.digits 10 z).length := by simpa [D] using hk
  rw [digit_eq_getD_digits_u, List.getD_eq_getElem _ _ hk']
  have hrev :
      ((Nat.digits 10 z).reverse)[(Nat.digits 10 z).reverse.length - 1 - k]'(by rw [List.length_reverse]; omega) =
      (Nat.digits 10 z)[(Nat.digits 10 z).length - 1 - ((Nat.digits 10 z).reverse.length - 1 - k)]'(by rw [List.length_reverse]; omega) :=
    List.getElem_reverse (by rw [List.length_reverse]; omega)
  change (Nat.digits 10 z)[k]'hk' =
    ((Nat.digits 10 z).reverse)[(Nat.digits 10 z).reverse.length - 1 - k]'(by rw [List.length_reverse]; omega)
  rw [hrev]
  congr 1
  rw [List.length_reverse]
  omega

private theorem digit_eq_zero_of_len_le_u {z k : ℕ} (hk : (D z).length ≤ k) :
    digit z k = 0 := by
  have hdig : (Nat.digits 10 z).length ≤ k := by simpa [D] using hk
  have hlt : z < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp hdig
  unfold digit
  rw [Nat.div_eq_of_lt hlt]

private theorem nz_eq_sum_digit_u (z : ℕ) :
    nz z = ∑ k ∈ Finset.range (D z).length, if digit z k ≠ 0 then 1 else 0 := by
  have hlt : z < 10 ^ (D z).length := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl
  have h : nzM z (D z).length = nz z := by
    have haux : ∀ M z, z < 10 ^ M → nzM z M = nz z := by
      intro M
      induction M with
      | zero =>
        intro z hz
        have hz0 : z = 0 := by simp at hz; omega
        subst hz0; simp [nzM, nz_zero]
      | succ M ih =>
        intro z hz
        unfold nzM
        rw [Finset.sum_range_succ']
        have h0 : digit z 0 = z % 10 := by simp [digit]
        have hshift : ∀ k, digit z (k + 1) = digit (z / 10) k := by
          intro k; simp [digit, pow_succ', Nat.div_div_eq_div_mul]
        have hq : z / 10 < 10 ^ M := by
          rw [pow_succ'] at hz
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact hz)
        simp_rw [hshift]
        change nzM (z / 10) M + (if digit z 0 ≠ 0 then 1 else 0) = nz z
        rw [ih (z / 10) hq, h0]
        have hdiv := nz_div_add_mod z
        by_cases hm : z % 10 = 0
        · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero] at hdiv ⊢
          exact hdiv.symm
        · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte] at hdiv ⊢
          omega
    exact haux (D z).length z hlt
  simpa [nzM] using h.symm

/-- **Unconditional trailing-zero + nonzero-digit disjointness**:
for every `z > 0`, `v10 z + nz z ≤ (D z).length`. -/
theorem v10_add_nz_le_len {z : ℕ} (hz : 0 < z) :
    v10 z + nz z ≤ (D z).length := by
  have hdvd : 10 ^ v10 z ∣ z := (v10_exact hz).1
  have hpow_le : 10 ^ v10 z ≤ z := Nat.le_of_dvd hz hdvd
  have hz_lt : z < 10 ^ (D z).length := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl
  have hv_lt : v10 z < (D z).length := by
    by_contra! hge
    have hp : 10 ^ (D z).length ≤ 10 ^ v10 z := Nat.pow_le_pow_right (by decide) hge
    omega
  rw [nz_eq_sum_digit_u]
  have hsplit : Finset.range (D z).length = Finset.range (v10 z) ∪ Finset.Ico (v10 z) (D z).length := by
    ext k; simp; omega
  have hdisj : Disjoint (Finset.range (v10 z)) (Finset.Ico (v10 z) (D z).length) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ k ∈ Finset.range (v10 z), (if digit z k ≠ 0 then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk_lt : k < v10 z := Finset.mem_range.mp hk
    have hk1 : 10 ^ (k + 1) ∣ z :=
      (Nat.pow_dvd_pow 10 (by omega : k + 1 ≤ v10 z)).trans hdvd
    obtain ⟨q, hq⟩ := hk1
    have hdk : digit z k = 0 := by
      unfold digit
      rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    simp [hdk]
  have htail : ∑ k ∈ Finset.Ico (v10 z) (D z).length, (if digit z k ≠ 0 then 1 else 0) ≤
      (D z).length - v10 z := by
    calc
      ∑ k ∈ Finset.Ico (v10 z) (D z).length, (if digit z k ≠ 0 then 1 else 0)
          ≤ ∑ _k ∈ Finset.Ico (v10 z) (D z).length, 1 := by
            apply Finset.sum_le_sum; intro k _; split_ifs <;> omega
      _ = (D z).length - v10 z := by simp
  omega

private theorem tail_div_q_digit_dvd {q z L k : ℕ}
    (htail : ∀ p (hp : p < (D z).length), L < p → q ∣ (D z)[p]'hp)
    (hnot : k ∉ Finset.Ico ((D z).length - (L + 1)) (D z).length) :
    q ∣ digit z k := by
  by_cases hlen : (D z).length ≤ k
  · rw [digit_eq_zero_of_len_le_u hlen]; exact dvd_zero q
  · have hk_lt : k < (D z).length := by omega
    have hk_low : k < (D z).length - (L + 1) := by
      by_contra! hge
      exact hnot (Finset.mem_Ico.mpr ⟨hge, hk_lt⟩)
    rw [digit_eq_D_getElem_u hk_lt]
    exact htail ((D z).length - 1 - k) (by omega) (by omega)

/-- **Unified `q ∈ {3, 7, 9}` common-tail non-increasing `v10` law**:
if `q ∈ {3, 7, 9}`, both `x, y > 0` have all digits past left-index `L` divisible by `q`,
and `min (v10 x) (v10 y) + (L + 1) < min (D x).length (D y).length`,
then `v10 (x + y) = min (v10 x) (v10 y)`. -/
theorem v10_add_eq_min_of_tail_div3_7_9 {q x y L : ℕ}
    (hq : q = 3 ∨ q = 7 ∨ q = 9) (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : ∀ p (hp : p < (D x).length), L < p → q ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → q ∣ (D y)[p]'hp)
    (hgap_x : min (v10 x) (v10 y) + (L + 1) < (D x).length)
    (hgap_y : min (v10 x) (v10 y) + (L + 1) < (D y).length) :
    v10 (x + y) = min (v10 x) (v10 y) := by
  let m := min (v10 x) (v10 y)
  have hxm : 10 ^ m ∣ x :=
    (Nat.pow_dvd_pow 10 (min_le_left _ _)).trans (v10_exact hx0).1
  have hym : 10 ^ m ∣ y :=
    (Nat.pow_dvd_pow 10 (min_le_right _ _)).trans (v10_exact hy0).1
  have hdvd : 10 ^ m ∣ x + y := dvd_add hxm hym
  have hge : m ≤ v10 (x + y) := by
    have h := v10_exact (show 0 < x + y by omega)
    by_contra! hlt
    have h1 : 10 ^ (v10 (x + y) + 1) ∣ x + y :=
      (Nat.pow_dvd_pow 10 (by omega : v10 (x + y) + 1 ≤ m)).trans hdvd
    exact h.2 h1
  have hnot_succ : ¬ (10 ^ (m + 1) ∣ x + y) := by
    intro hdvd1
    have hdx_dvd : q ∣ digit x m := by
      apply tail_div_q_digit_dvd hx
      intro hmem
      have h1 := (Finset.mem_Ico.mp hmem).1
      omega
    have hdy_dvd : q ∣ digit y m := by
      apply tail_div_q_digit_dvd hy
      intro hmem
      have h1 := (Finset.mem_Ico.mp hmem).1
      omega
    have hsum_dvd : q ∣ digit x m + digit y m := dvd_add hdx_dvd hdy_dvd
    have hc0 : carryAt x y m = 0 := by
      unfold carryAt
      rw [Nat.mod_eq_zero_of_dvd hxm, Nat.mod_eq_zero_of_dvd hym]
      simp
    have hxy0 : digit (x + y) m = 0 := by
      unfold digit
      obtain ⟨t, ht⟩ := hdvd1
      rw [ht, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    have hstep := digit_add_carryAt x y m
    have hdx_lt : digit x m < 10 := Nat.mod_lt _ (by decide)
    have hdy_lt : digit y m < 10 := Nat.mod_lt _ (by decide)
    have hboth0 : digit x m = 0 ∧ digit y m = 0 := by
      have hmul10 : digit x m + digit y m = 0 ∨ digit x m + digit y m = 10 := by
        have hc1_le : carryAt x y (m + 1) ≤ 1 := carryAt_le_one x y (m + 1)
        omega
      rcases hmul10 with h0 | h10
      · omega
      · rw [h10] at hsum_dvd
        rcases hq with rfl | rfl | rfl <;> norm_num at hsum_dvd
    rcases le_total (v10 x) (v10 y) with hle | hle
    · have hmeq : m = v10 x := min_eq_left hle
      have hdx0 : (x / 10 ^ v10 x) % 10 = 0 := by rw [← hmeq]; exact hboth0.1
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hdx0
      have hsucc : 10 ^ (v10 x + 1) ∣ x := by
        refine ⟨t, ?_⟩
        calc
          x = 10 ^ v10 x * (x / 10 ^ v10 x) := (Nat.mul_div_cancel' (v10_exact hx0).1).symm
          _ = 10 ^ v10 x * (10 * t) := by rw [ht]
          _ = 10 ^ (v10 x + 1) * t := by rw [pow_succ, Nat.mul_assoc]
      exact (v10_exact hx0).2 hsucc
    · have hmeq : m = v10 y := min_eq_right hle
      have hdy0 : (y / 10 ^ v10 y) % 10 = 0 := by rw [← hmeq]; exact hboth0.2
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hdy0
      have hsucc : 10 ^ (v10 y + 1) ∣ y := by
        refine ⟨t, ?_⟩
        calc
          y = 10 ^ v10 y * (y / 10 ^ v10 y) := (Nat.mul_div_cancel' (v10_exact hy0).1).symm
          _ = 10 ^ v10 y * (10 * t) := by rw [ht]
          _ = 10 ^ (v10 y + 1) * t := by rw [pow_succ, Nat.mul_assoc]
      exact (v10_exact hy0).2 hsucc
  have hle : v10 (x + y) ≤ m := by
    by_contra! hgt
    have h1 : 10 ^ (m + 1) ∣ x + y :=
      (Nat.pow_dvd_pow 10 (by omega : m + 1 ≤ v10 (x + y))).trans
        (v10_exact (show 0 < x + y by omega)).1
    exact hnot_succ h1
  omega

/-- **`nz`-triggered unified `q ∈ {3, 7, 9}` non-increasing `v10` law**:
having `nz x ≥ L + 2` and `nz y ≥ L + 2` automatically pushes `min (v10 x) (v10 y)` strictly
inside the common `q`-divisible tail of both `x` and `y`. -/
theorem v10_add_eq_min_of_tail_div3_7_9_of_nz {q x y L : ℕ}
    (hq : q = 3 ∨ q = 7 ∨ q = 9) (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : ∀ p (hp : p < (D x).length), L < p → q ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → q ∣ (D y)[p]'hp)
    (hnzx : L + 1 < nz x) (hnzy : L + 1 < nz y) :
    v10 (x + y) = min (v10 x) (v10 y) := by
  have hlenx := v10_add_nz_le_len hx0
  have hleny := v10_add_nz_le_len hy0
  have hgx : min (v10 x) (v10 y) + (L + 1) < (D x).length := by
    have := min_le_left (v10 x) (v10 y); omega
  have hgy : min (v10 x) (v10 y) + (L + 1) < (D y).length := by
    have := min_le_right (v10 x) (v10 y); omega
  exact v10_add_eq_min_of_tail_div3_7_9 hq hx0 hy0 hx hy hgx hgy

/-- **Application to OEIS A301743 for every `q ∈ {3, 7, 9}`**:
under eventual `q ∣ a i`, every adjacent post-threshold pair with `nz > L + 1` satisfies
`v10 (a i + a (i + 1)) = min (v10 (a i)) (v10 (a (i + 1)))`. -/
theorem greedy_div3_7_9_v10_eq_min_of_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q N : ℕ} (hq : q = 3 ∨ q = 7 ∨ q = 9) (hdvd : ∀ i ≥ N, q ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, L + 1 < nz (a i) → L + 1 < nz (a (i + 1)) →
      v10 (a i + a (i + 1)) = min (v10 (a i)) (v10 (a (i + 1))) := by
  intro S L i hi hnx hny
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have htail := greedy_div3_7_9_tail_digits ha hq hdvd
  exact v10_add_eq_min_of_tail_div3_7_9_of_nz hq (hv.1 i) (hv.1 (i + 1))
    (htail i hi) (htail (i + 1) (by omega)) hnx hny

/-! ### Part 3: Eventual `9 ∣ a i` (`{0, 9}`-tail) exact channel collapse -/

/-- Count of digits outside `{0, 9}` in a digit list. -/
def bad9List (l : List ℕ) : ℕ :=
  (l.filter (fun d => decide (d ≠ 0 ∧ d ≠ 9))).length

/-- Count of base-10 digits of `z` outside `{0, 9}`. -/
def bad9 (z : ℕ) : ℕ := bad9List (D z)

private theorem bad9List_append (l1 l2 : List ℕ) :
    bad9List (l1 ++ l2) = bad9List l1 + bad9List l2 := by
  unfold bad9List
  rw [List.filter_append, List.length_append]

private theorem bad9List_reverse (l : List ℕ) : bad9List l.reverse = bad9List l := by
  unfold bad9List
  rw [List.filter_reverse, List.length_reverse]

private theorem bad9List_digitStr (g : ℕ → ℕ) (n : ℕ) :
    bad9List (digitStr g n) = ∑ i ∈ Finset.range n, bad9 (g i) := by
  induction n with
  | zero => simp [digitStr, bad9List]
  | succ n ih =>
    have hstep : digitStr g (n + 1) = digitStr g n ++ D (g n) := by
      unfold digitStr D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep, bad9List_append, ih, Finset.sum_range_succ, bad9]

private theorem bad9List_eq_sum_getD (l : List ℕ) :
    bad9List l = ∑ i ∈ Finset.range l.length,
      if l.getD i 0 ≠ 0 ∧ l.getD i 0 ≠ 9 then 1 else 0 := by
  induction l with
  | nil => simp [bad9List]
  | cons d t ih =>
    unfold bad9List at ih ⊢
    rw [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← ih]
    by_cases hd : d ≠ 0 ∧ d ≠ 9
    · rw [if_pos (by simpa using hd), if_pos hd, List.length_cons]
    · rw [if_neg (by simpa using hd), if_neg hd]
      omega

/-- Exact column-sum formula for `bad9 z`. -/
theorem bad9_eq_sum_digit (z : ℕ) :
    bad9 z = ∑ k ∈ Finset.range (D z).length, if digit z k ≠ 0 ∧ digit z k ≠ 9 then 1 else 0 := by
  have h1 : bad9 z = bad9List (Nat.digits 10 z) := by
    unfold bad9 D; exact bad9List_reverse _
  rw [h1, bad9List_eq_sum_getD]
  have hlen : (Nat.digits 10 z).length = (D z).length := by simp [D]
  rw [hlen]
  apply Finset.sum_congr rfl
  intro k _
  rw [digit_eq_getD_digits_u]

/-- Any integer whose digits past left-index `L` are divisible by `9` has `bad9 z ≤ L + 1`. -/
theorem tail_zero_nine_bad9_le {z L : ℕ}
    (htail : ∀ p (hp : p < (D z).length), L < p → 9 ∣ (D z)[p]'hp) :
    bad9 z ≤ L + 1 := by
  unfold bad9
  rw [bad9List_eq_sum_getD]
  have hsplit : ∑ i ∈ Finset.range (D z).length,
      (if (D z).getD i 0 ≠ 0 ∧ (D z).getD i 0 ≠ 9 then 1 else 0) ≤
      ∑ i ∈ Finset.range (D z).length, if i ≤ L then 1 else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi_lt : i < (D z).length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hi_lt]
    by_cases hiL : i ≤ L
    · rw [if_pos hiL]
      split_ifs <;> omega
    · rw [if_neg hiL]
      have hdvd : 9 ∣ (D z)[i]'hi_lt := htail i hi_lt (by omega)
      have hlt10 : (D z)[i]'hi_lt < 10 := by
        have hmem : (D z)[i]'hi_lt ∈ Nat.digits 10 z :=
          List.mem_reverse.mp (List.getElem_mem hi_lt)
        exact Nat.digits_lt_base (by decide : 1 < 10) hmem
      have hneg : ¬ ((D z)[i]'hi_lt ≠ 0 ∧ (D z)[i]'hi_lt ≠ 9) := by
        obtain ⟨t, ht⟩ := hdvd; omega
      rw [if_neg hneg]
  have hcard : (∑ i ∈ Finset.range (D z).length, if i ≤ L then 1 else 0) ≤ L + 1 := by
    rw [← Finset.card_filter]
    have hsub : (Finset.range (D z).length).filter (fun i => i ≤ L) ⊆ Finset.range (L + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  exact hsplit.trans hcard

private theorem tail_zero_nine_digit_in {z L k : ℕ}
    (htail : ∀ p (hp : p < (D z).length), L < p → 9 ∣ (D z)[p]'hp)
    (hnot : k ∉ Finset.Ico ((D z).length - (L + 1)) (D z).length) :
    digit z k = 0 ∨ digit z k = 9 := by
  have hdvd : 9 ∣ digit z k := tail_div_q_digit_dvd htail hnot
  have hlt10 : digit z k < 10 := Nat.mod_lt _ (by decide)
  obtain ⟨t, ht⟩ := hdvd
  omega

/-- **Exact `bad9` queue conservation on OEIS A301743**:
`bad9 r + ∑ i ∈ Finset.range (n + 1), bad9 (a i) = ∑ i ∈ Finset.range n, bad9 (a i + a (i + 1))`. -/
theorem bad9_queue_conservation {a : ℕ → ℕ} {n r : ℕ} (lag : Lag a (n + 1) r) :
    bad9 r + ∑ i ∈ Finset.range (n + 1), bad9 (a i) =
      ∑ i ∈ Finset.range n, bad9 (a i + a (i + 1)) := by
  unfold Lag at lag
  have h1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [h1] at lag
  have hlen := congrArg bad9List lag
  rw [bad9List_append, bad9List_digitStr, bad9List_digitStr] at hlen
  change bad9List (D r) + ∑ i ∈ Finset.range (n + 1), bad9 (a i) = _
  unfold sums at hlen
  omega

/-- **No-carry overlap impossibility in `{0, 9}`-tails**:
since `9 + 9 = 18 ≥ 10`, `noCarryOverlap x y ≤ 2 * (L + 1)`. -/
theorem noCarryOverlap_le_of_tail_zero_nine {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 9 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 9 ∣ (D y)[p]'hp) :
    noCarryOverlap x y ≤ 2 * (L + 1) := by
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold noCarryOverlap noCarryOverlapM
  have hle_bad : ∑ k ∈ Finset.range (D (x + y)).length,
      (if digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y (k + 1) = 0 then 1 else 0) ≤
      ∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      have hdx := tail_zero_nine_digit_in hx (fun h => hk (Finset.mem_union_left _ h))
      have hdy := tail_zero_nine_digit_in hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
      have hno : ¬ (digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y (k + 1) = 0) := by omega
      rw [if_neg hno]
  have hcard : (∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  exact hle_bad.trans (hcard.trans hBad)

/-- **Carry-absorption impossibility in `{0, 9}`-tails**:
since `9 + 0 + 1 = 10` and `9 + 9 + 1 = 19` both carry, `carryAbsorbs x y ≤ 2 * (L + 1)`. -/
theorem carryAbsorbs_le_of_tail_zero_nine {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 9 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 9 ∣ (D y)[p]'hp) :
    carryAbsorbs x y ≤ 2 * (L + 1) := by
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryAbsorbs carryAbsorbM
  have hle_bad : ∑ k ∈ Finset.range (D (x + y)).length,
      (if carryAt x y k = 1 ∧ (digit x k ≠ 0 ∨ digit y k ≠ 0) ∧ carryAt x y (k + 1) = 0 then 1 else 0) ≤
      ∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      have hdx := tail_zero_nine_digit_in hx (fun h => hk (Finset.mem_union_left _ h))
      have hdy := tail_zero_nine_digit_in hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
      have hno : ¬ (carryAt x y k = 1 ∧ (digit x k ≠ 0 ∨ digit y k ≠ 0) ∧ carryAt x y (k + 1) = 0) := by
        omega
      rw [if_neg hno]
  have hcard : (∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  exact hle_bad.trans (hcard.trans hBad)

/-- **Joint `carryStarts + freeCarryDeaths` ceiling from `bad9 (x + y)` in `{0, 9}`-tails**:
outside `Bad`, carry starts occur ONLY at `(9, 9, 0) → dz = 8` and free carry deaths occur
ONLY at `(0, 0, 1) → dz = 1` (disjoint columns, both outside `{0, 9}`!), yielding
`carryStarts x y + freeCarryDeaths x y ≤ bad9 (x + y) + 2 * (L + 1)`. -/
theorem carryStarts_add_freeCarryDeaths_le_bad9_of_tail_zero_nine {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 9 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 9 ∣ (D y)[p]'hp) :
    carryStarts x y + freeCarryDeaths x y ≤ bad9 (x + y) + 2 * (L + 1) := by
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryStarts carryStartM freeCarryDeaths freeDeathM
  rw [bad9_eq_sum_digit]
  have hle : ∑ k ∈ Finset.range (D (x + y)).length,
      ((if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) +
       (if carryAt x y k = 1 ∧ digit x k = 0 ∧ digit y k = 0 then 1 else 0)) ≤
      ∑ k ∈ Finset.range (D (x + y)).length,
      ((if digit (x + y) k ≠ 0 ∧ digit (x + y) k ≠ 9 then 1 else 0) +
       (if k ∈ Bad then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]
      have hdisj : ¬ ((carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1) ∧
          (carryAt x y k = 1 ∧ digit x k = 0 ∧ digit y k = 0)) := by omega
      split_ifs <;> omega
    · rw [if_neg hk]
      have hdx := tail_zero_nine_digit_in hx (fun h => hk (Finset.mem_union_left _ h))
      have hdy := tail_zero_nine_digit_in hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
      have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
      have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
  have hcard : (∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  omega

/-- **1-to-1 carry-to-`nzDeficit` lock in `{0, 9}`-tails**:
`carries x y ≤ nzDeficit x y + bad9 (x + y) + 2 * (L + 1)`. -/
theorem carries_le_nzDeficit_add_bad9_of_tail_zero_nine {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 9 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 9 ∣ (D y)[p]'hp) :
    carries x y ≤ nzDeficit x y + bad9 (x + y) + 2 * (L + 1) := by
  have h1 := carries_le_nzDeficit_add_carryStarts x y
  have h2 := carryStarts_add_freeCarryDeaths_le_bad9_of_tail_zero_nine hx hy
  omega

/-- **Linear collapse of `noCarryOverlap + carryAbsorbs` on A301743 under eventual `9 ∣ a i`**. -/
theorem div9_linear_noCarryOverlap_and_carryAbsorbs {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 9 ∣ a i) :
    ∃ A B : ℕ, ∀ n,
      ∑ i ∈ Finset.range n, (noCarryOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) ≤
        A * n + B := by
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  have htail := greedy_div3_7_9_tail_digits ha (q := 9) (Or.inr (Or.inr rfl)) hdvd
  let C_head := ∑ i ∈ Finset.range S,
    (noCarryOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1)))
  refine ⟨4 * (L + 1), C_head, fun n => ?_⟩
  by_cases hnS : n ≤ S
  · have hsub : Finset.range n ⊆ Finset.range S := fun i hi =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hnS)
    exact (Finset.sum_le_sum_of_subset hsub).trans (Nat.le_add_left C_head _)
  · have hsplit : Finset.range n = Finset.range S ∪ Finset.Ico S n := by
      ext i; simp; omega
    have hdisj : Disjoint (Finset.range S) (Finset.Ico S n) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail_sum : ∑ i ∈ Finset.Ico S n,
        (noCarryOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) ≤
        4 * (L + 1) * n := by
      calc
        ∑ i ∈ Finset.Ico S n,
            (noCarryOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1)))
            ≤ ∑ _i ∈ Finset.Ico S n, (4 * (L + 1)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiS : S ≤ i := (Finset.mem_Ico.mp hi).1
              have h1 := noCarryOverlap_le_of_tail_zero_nine (htail i hiS) (htail (i + 1) (by omega))
              have h2 := carryAbsorbs_le_of_tail_zero_nine (htail i hiS) (htail (i + 1) (by omega))
              change noCarryOverlap (a i) (a (i + 1)) ≤ 2 * (L + 1) at h1
              change carryAbsorbs (a i) (a (i + 1)) ≤ 2 * (L + 1) at h2
              omega
        _ = (n - S) * (4 * (L + 1)) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        _ ≤ n * (4 * (L + 1)) := Nat.mul_le_mul_right _ (Nat.sub_le n S)
        _ = 4 * (L + 1) * n := Nat.mul_comm _ _
    change C_head + _ ≤ 4 * (L + 1) * n + C_head
    omega

/-- **Cumulative `carryStarts + freeCarryDeaths` ceiling from `bad9 r` under eventual `9 ∣ a i`**. -/
theorem div9_sum_carryStarts_freeDeaths_le_queue_bad9 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 9 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      ∑ i ∈ Finset.range n, (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1))) ≤
        bad9 r + A * n + B := by
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  have htail := greedy_div3_7_9_tail_digits ha (q := 9) (Or.inr (Or.inr rfl)) hdvd
  let C_head := ∑ i ∈ Finset.range S,
    (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1)))
  let B_head := ∑ i ∈ Finset.range S, bad9 (a i)
  refine ⟨3 * (L + 1), C_head + B_head + (L + 1), fun n _ r lag => ?_⟩
  have hcons := bad9_queue_conservation lag
  by_cases hnS : n ≤ S
  · have hsub : Finset.range n ⊆ Finset.range S := fun i hi =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hnS)
    have hle : ∑ i ∈ Finset.range n,
        (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1))) ≤ C_head :=
      Finset.sum_le_sum_of_subset hsub
    omega
  · have hsplit : Finset.range n = Finset.range S ∪ Finset.Ico S n := by
      ext i; simp; omega
    have hdisj : Disjoint (Finset.range S) (Finset.Ico S n) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    have hcs_split : ∑ i ∈ Finset.range n,
        (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1))) =
        C_head + ∑ i ∈ Finset.Ico S n,
          (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1))) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hcs_tail : ∑ i ∈ Finset.Ico S n,
        (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1))) ≤
        (∑ i ∈ Finset.Ico S n, bad9 (a i + a (i + 1))) + (n - S) * (2 * (L + 1)) := by
      calc
        ∑ i ∈ Finset.Ico S n,
            (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1)))
            ≤ ∑ i ∈ Finset.Ico S n, (bad9 (a i + a (i + 1)) + 2 * (L + 1)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiS : S ≤ i := (Finset.mem_Ico.mp hi).1
              exact carryStarts_add_freeCarryDeaths_le_bad9_of_tail_zero_nine
                (htail i hiS) (htail (i + 1) (by omega))
        _ = (∑ i ∈ Finset.Ico S n, bad9 (a i + a (i + 1))) +
              ∑ _i ∈ Finset.Ico S n, (2 * (L + 1)) := Finset.sum_add_distrib
        _ = (∑ i ∈ Finset.Ico S n, bad9 (a i + a (i + 1))) + (n - S) * (2 * (L + 1)) := by
              rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hbad_sums_le : ∑ i ∈ Finset.Ico S n, bad9 (a i + a (i + 1)) ≤
        ∑ i ∈ Finset.range n, bad9 (a i + a (i + 1)) :=
      Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    have hbad_terms : ∑ i ∈ Finset.range (n + 1), bad9 (a i) ≤ B_head + (n + 1 - S) * (L + 1) := by
      have hsp : Finset.range (n + 1) = Finset.range S ∪ Finset.Ico S (n + 1) := by
        ext i; simp; omega
      have hdj : Disjoint (Finset.range S) (Finset.Ico S (n + 1)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      apply Nat.add_le_add_left
      calc
        ∑ i ∈ Finset.Ico S (n + 1), bad9 (a i)
            ≤ ∑ _i ∈ Finset.Ico S (n + 1), (L + 1) := by
              apply Finset.sum_le_sum
              intro i hi
              exact tail_zero_nine_bad9_le (htail i (Finset.mem_Ico.mp hi).1)
        _ = (n + 1 - S) * (L + 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hlin : (n - S) * (2 * (L + 1)) + (n + 1 - S) * (L + 1) ≤ 3 * (L + 1) * n + (L + 1) := by
      have h1 : (n - S) * (2 * (L + 1)) ≤ n * (2 * (L + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (n + 1 - S) * (L + 1) ≤ (n + 1) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 : n * (2 * (L + 1)) + (n + 1) * (L + 1) = 3 * (L + 1) * n + (L + 1) := by ring
      omega
    omega

/-- **Cumulative 1-to-1 carry-to-`nzDeficit` + `bad9 r` ceiling under eventual `9 ∣ a i`**:
`∑_{i < n} carries (a i) (a (i + 1)) ≤ (∑_{i < n} nzDeficit (a i) (a (i + 1))) + bad9 r + A * n + B`. -/
theorem div9_sum_carries_le_nzDeficit_add_queue_bad9 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 9 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤
        (∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1))) + bad9 r + A * n + B := by
  obtain ⟨A, B, hcs⟩ := div9_sum_carryStarts_freeDeaths_le_queue_bad9 ha hdvd
  refine ⟨A, B, fun n hn r lag => ?_⟩
  have h1 : ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤
      (∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1))) +
      ∑ i ∈ Finset.range n, (carryStarts (a i) (a (i + 1)) + freeCarryDeaths (a i) (a (i + 1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hc := carries_le_nzDeficit_add_carryStarts (a i) (a (i + 1))
    omega
  have h2 := hcs n hn r lag
  omega

/-! ### Part 4: Dual `S1` transfer and 4-way minimal-stuck / failed-shift equivalence -/

/-- Exact partition of `stBelow P n` into zero-ending (`S0`) and nonzero-ending (`S1`) prefixes. -/
theorem stBelow_eq_S0_add_S1 (P : ℕ → Prop) (n : ℕ) :
    (stBelow P n).card = (S0 P n).card + (S1 P n).card := by
  have h := Sum301.NzLengthTradeoff.card_filter_add_not (stBelow P n) (fun x => x % 10 = 0)
  have h0 : (stBelow P n).filter (fun x => x % 10 = 0) = S0 P n := by
    ext x
    simp only [stBelow, S0, Finset.mem_filter]
    tauto
  have h1 : (stBelow P n).filter (fun x => ¬ x % 10 = 0) = S1 P n := by
    ext x
    simp only [stBelow, S1, Finset.mem_filter]
    tauto
  rw [h0, h1] at h
  exact h.symm

/-- **Unconditional lower companion to `failedShiftBelow_le_nine_mul_stBelow`**:
every minimal stuck prefix `x ∈ stBelow P n` is itself a failed left shift, so
`(stBelow P n).card ≤ (failedShiftBelow P n).card`. -/
theorem stBelow_le_failedShiftBelow (P : ℕ → Prop) (n : ℕ) :
    (stBelow P n).card ≤ (failedShiftBelow P n).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [stBelow, isMinStuck, failedShiftBelow, Finset.mem_filter, Finset.mem_range] at hx ⊢
  obtain ⟨hx_lt, d, hxP, hd1, hd2, hmin⟩ := hx
  have hmod_lt : x % 10 ^ d < 10 ^ d := Nat.mod_lt x (by positivity)
  have hnotP : ¬ P (x % 10 ^ d) := hmin (x % 10 ^ d) (hmod_lt.trans_le hd1) (Nat.mod_mod _ _)
  exact ⟨hx_lt, d, hxP, hd1, hd2, hnotP⟩

/-- **Exact one-step nonzero-ending minimal-stuck transfer inequality** (dual to `S0_step_bound`):
for any right-truncation-closed `P` and `t : ℕ`,
`(S1 P (t + 1)).card ≤ 9 + 9 * (S0 P t).card + 9 * (S1 P t).card + 81 * t * (rightDef P t).card`. -/
theorem S1_step_bound (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    (S1 P (t + 1)).card ≤ 9 + 9 * (S0 P t).card + 9 * (S1 P t).card + 81 * t * (rightDef P t).card := by
  let ImgD0 := Finset.Ico 1 10
  let Img0 := (S0 P t ×ˢ Finset.Ico 1 10).image (fun p => 10 * p.1 + p.2)
  let Img1 := (S1 P t ×ˢ Finset.Ico 1 10).image (fun p => 10 * p.1 + p.2)
  let ImgR := (((rightDef P t ×ˢ Finset.range t) ×ˢ Finset.Ico 1 10) ×ˢ Finset.Ico 1 10).image
    (fun w => 10 * (10 ^ w.1.1.2 * w.1.2 + w.1.1.1 % 10 ^ w.1.1.2) + w.2)
  have hsub : S1 P (t + 1) ⊆ (ImgD0 ∪ Img0) ∪ (Img1 ∪ ImgR) := by
    intro y hy
    obtain ⟨hy_rng, hy_ne0, d, hyP, hdy1, hdy2, hmin⟩ := Finset.mem_filter.mp hy
    have hy_lt : y < 10 ^ (t + 1) := Finset.mem_range.mp hy_rng
    by_cases hd0 : d = 0
    · subst hd0
      simp only [pow_zero] at hdy1 hdy2
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_Ico.mpr ⟨hdy1, hdy2⟩))
    · have hd_pos : 1 ≤ d := by omega
      have hd_le : d ≤ t := by
        by_contra! hgt
        have hpow : 10 ^ (t + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let y' := y / 10
      let r := y % 10
      have hr1 : 1 ≤ r := by dsimp only [r]; omega
      have hr10 : r < 10 := Nat.mod_lt y (by decide)
      have hy_eq : y = 10 * y' + r := by dsimp only [y', r]; omega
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
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(y', r), ?_, hy_eq.symm⟩))
          exact Finset.mem_product.mpr ⟨hmem, Finset.mem_Ico.mpr ⟨hr1, hr10⟩⟩
        · have hmem : y' ∈ S1 P t := by
            simp only [S1, Finset.mem_filter, Finset.mem_range]; exact ⟨hy'_lt, hy'0, hy'St⟩
          refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(y', r), ?_, hy_eq.symm⟩))
          exact Finset.mem_product.mpr ⟨hmem, Finset.mem_Ico.mpr ⟨hr1, hr10⟩⟩
      · push Not at hstuck
        obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
        have hnotP : ¬ P (10 * z' + r) := by
          have hlt : 10 * z' + r < y := by omega
          have hmod : (10 * z' + r) % 10 ^ d = y % 10 ^ d := by
            have hz_rem : 10 * (z' % 10 ^ (d - 1)) + r < 10 ^ d := by
              have := Nat.mod_lt z' (show 0 < 10 ^ (d - 1) by positivity)
              rw [hpow_d]; omega
            have hy_rem : 10 * (y' % 10 ^ (d - 1)) + r < 10 ^ d := by
              have := Nat.mod_lt y' (show 0 < 10 ^ (d - 1) by positivity)
              rw [hpow_d]; omega
            have h1 : (10 * z' + r) % 10 ^ d = 10 * (z' % 10 ^ (d - 1)) + r := by
              have heq : 10 * z' + r =
                  10 ^ d * (z' / 10 ^ (d - 1)) + (10 * (z' % 10 ^ (d - 1)) + r) := by
                have hdiv_z := Nat.div_add_mod z' (10 ^ (d - 1))
                rw [hpow_d]; linarith
              rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hz_rem]
            have h2 : y % 10 ^ d = 10 * (y' % 10 ^ (d - 1)) + r := by
              have heq : y =
                  10 ^ d * (y' / 10 ^ (d - 1)) + (10 * (y' % 10 ^ (d - 1)) + r) := by
                have hdiv_y := Nat.div_add_mod y' (10 ^ (d - 1))
                rw [hy_eq, hpow_d]; linarith
              rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hy_rem]
            rw [h1, h2, hz'mod]
          exact hmin (10 * z' + r) hlt hmod
        have hz'R : z' ∈ rightDef P t := by
          simp only [rightDef, prefSet, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨hz'lt.trans hy'_lt, hz'P⟩, ⟨r, hr10, hnotP⟩⟩
        let c := y' / 10 ^ (d - 1)
        have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hc10 : c < 10 :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
        have hrec : 10 * (10 ^ (d - 1) * c + z' % 10 ^ (d - 1)) + r = y := by
          have hdm : 10 ^ (d - 1) * c + y' % 10 ^ (d - 1) = y' := Nat.div_add_mod y' (10 ^ (d - 1))
          rw [hz'mod, hdm, ← hy_eq]
        refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(((z', d - 1), c), r), ?_, hrec⟩))
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨hz'R, Finset.mem_range.mpr (show d - 1 < t by omega)⟩,
          Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩,
          Finset.mem_Ico.mpr ⟨hr1, hr10⟩⟩
  have hImgD0 : ImgD0.card = 9 := by simp [ImgD0]
  have hImg0 : Img0.card ≤ 9 * (S0 P t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; omega
  have hImg1 : Img1.card ≤ 9 * (S1 P t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; omega
  have hImgR : ImgR.card ≤ 81 * t * (rightDef P t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Nat.card_Ico]
    have hmul : (rightDef P t).card * t * (10 - 1) * (10 - 1) = 81 * t * (rightDef P t).card := by
      ring
    omega
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu1 := Finset.card_union_le ImgD0 Img0
  have hu2 := Finset.card_union_le Img1 ImgR
  omega

/-- **Dual vanishing transfer `S0 = o(A) ∧ (n+1) * R = o(A) → S1 = o(A)`**
via the `18/19` geometric contraction (`19 * A t ≤ 2 * A (t + 1)` and `2 * 18 ^ 13 ≤ 19 ^ 13`). -/
theorem S0_and_R_vanishing_implies_S1_vanishing (P : ℕ → Prop)
    (h0 : P 0) (hdiv : ∀ x, P x → P (x / 10))
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card)
    (hR : ∀ L, ∃ N, ∀ n ≥ N, L * (n + 1) * (rightDef P n).card ≤ (prefSet P n).card) :
    ∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card := by
  intro L
  let L' := max (2 * L) 1
  have hL' : 1 ≤ L' := le_max_right (2 * L) 1
  obtain ⟨N1, hN1⟩ := hS0 (54 * L')
  obtain ⟨N2, hN2⟩ := hR (486 * L')
  let N_base := max N1 N2
  have hA_grow_base : ∀ t ≥ N_base,
      19 * (prefSet P t).card ≤ 2 * (prefSet P (t + 1)).card := by
    intro t ht
    have hRt := hN2 t ((le_max_right N1 N2).trans ht)
    have hcoef : 20 ≤ 486 * L' * (t + 1) := by nlinarith
    have h20R : 20 * (rightDef P t).card ≤ (prefSet P t).card :=
      (Nat.mul_le_mul_right _ hcoef).trans hRt
    have hstep := A_succ_add_ten_R_ge P t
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
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N_base ≤ t by omega)
    have hm : 54 * L' ≤ m := by omega
    have hpow : 54 * L' ≤ 9 ^ m := hm.trans (Nat.lt_pow_self (by decide : 1 < 9)).le
    exact hpow.trans (hA_ge_pow9 m)
  have hA_grow : ∀ t ≥ N0, 19 * (prefSet P t).card ≤ 2 * (prefSet P (t + 1)).card :=
    fun t ht => hA_grow_base t (by omega)
  have hAN0_pos : 1 ≤ (prefSet P N0).card := by
    have := hA_ge_54 N0 le_rfl; omega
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
      have hstep := S1_step_bound P hdiv t
      have hS0t := hN1 t (by dsimp only [t, N0, N_base]; omega)
      have hRt := hN2 t (by dsimp only [t, N0, N_base]; omega)
      have hg := hA_grow t (by omega)
      have h54t := hA_ge_54 t (by omega)
      have h9_le : 3 * (2 * L' * 9) ≤ (prefSet P t).card := by omega
      have hS0_le : 3 * (2 * L' * (9 * (S0 P t).card)) ≤ (prefSet P t).card := by
        have heq : 3 * (2 * L' * (9 * (S0 P t).card)) = 54 * L' * (S0 P t).card := by ring
        omega
      have hR_le : 3 * (2 * L' * (81 * t * (rightDef P t).card)) ≤ (prefSet P t).card := by
        have htm : 3 * (2 * L' * (81 * t * (rightDef P t).card)) ≤
            486 * L' * (t + 1) * (rightDef P t).card := by
          have heq : 3 * (2 * L' * (81 * t * (rightDef P t).card)) =
              486 * L' * t * (rightDef P t).card := by ring
          rw [heq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ t))
        exact htm.trans hRt
      have hcomb : 2 * L' * (9 + 9 * (S0 P t).card + 81 * t * (rightDef P t).card) ≤
          (prefSet P t).card := by
        have hcd : 2 * L' * (9 + 9 * (S0 P t).card + 81 * t * (rightDef P t).card) =
            2 * L' * 9 + 2 * L' * (9 * (S0 P t).card) + 2 * L' * (81 * t * (rightDef P t).card) := by
          ring
        omega
      have hmul := Nat.mul_le_mul_left (2 * L') hstep
      have h9ih := Nat.mul_le_mul_left 9 ih
      change 9 * (2 * L' * (S1 P t).card) ≤
        9 * (9 ^ k * (2 * L' * (S1 P N0).card) + 2 * (prefSet P t).card) at h9ih
      have hpow9 : 9 * (9 ^ k * (2 * L' * (S1 P N0).card)) =
          9 ^ (k + 1) * (2 * L' * (S1 P N0).card) := by
        rw [pow_succ']; ring
      have h9ih_dist : 9 * (9 ^ k * (2 * L' * (S1 P N0).card) + 2 * (prefSet P t).card) =
          9 ^ (k + 1) * (2 * L' * (S1 P N0).card) + 18 * (prefSet P t).card := by
        rw [Nat.mul_add, hpow9]; ring
      have h19 : 19 * (prefSet P t).card ≤ 2 * (prefSet P (t + 1)).card := hg
      have heq_t : N0 + (k + 1) = t + 1 := by omega
      rw [heq_t]
      have hdist : 2 * L' * (9 + 9 * (S0 P t).card + 9 * (S1 P t).card + 81 * t * (rightDef P t).card) =
          9 * (2 * L' * (S1 P t).card) +
          2 * L' * (9 + 9 * (S0 P t).card + 81 * t * (rightDef P t).card) := by ring
      omega
  let M0 := 2 * L' * (S1 P N0).card
  let K := 13 * M0
  refine ⟨N0 + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N0 ≤ n by omega)
  have h13M : 13 * M0 ≤ k := by omega
  have hratio13 : 2 * 18 ^ 13 ≤ 19 ^ 13 := by decide
  have hM0_ratio : M0 * 18 ^ k ≤ 19 ^ k := by
    have h1 : M0 * 18 ^ (13 * M0) ≤ 19 ^ (13 * M0) := by
      have h2m : M0 ≤ 2 ^ M0 := (Nat.lt_pow_self (by decide : 1 < 2)).le
      calc
        M0 * 18 ^ (13 * M0) ≤ 2 ^ M0 * 18 ^ (13 * M0) := Nat.mul_le_mul_right _ h2m
        _ = 2 ^ M0 * (18 ^ 13) ^ M0 := by rw [pow_mul 18 13 M0]
        _ = (2 * 18 ^ 13) ^ M0 := (mul_pow 2 (18 ^ 13) M0).symm
        _ ≤ (19 ^ 13) ^ M0 := Nat.pow_le_pow_left hratio13 M0
        _ = 19 ^ (13 * M0) := by rw [← pow_mul 19 13 M0]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h13M
    calc
      M0 * 18 ^ (13 * M0 + d) = (M0 * 18 ^ (13 * M0)) * 18 ^ d := by
        rw [pow_add 18 (13 * M0) d, ← Nat.mul_assoc]
      _ ≤ 19 ^ (13 * M0) * 19 ^ d :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by decide) d)
      _ = 19 ^ (13 * M0 + d) := (pow_add 19 (13 * M0) d).symm
  have hind := hS1_ind k
  have h2k_ind := Nat.mul_le_mul_left (2 ^ k) hind
  have h18k : 2 ^ k * (9 ^ k * M0) = M0 * 18 ^ k := by
    have : 2 ^ k * 9 ^ k = 18 ^ k := by rw [← mul_pow]; norm_num
    calc
      2 ^ k * (9 ^ k * M0) = M0 * (2 ^ k * 9 ^ k) := by ring
      _ = M0 * 18 ^ k := by rw [this]
  have hA19 := hA_19 k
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
  have h4L : 4 * L * (S1 P (N0 + k)).card ≤ 2 * L' * (S1 P (N0 + k)).card := by
    have : 4 * L ≤ 2 * L' := by omega
    exact Nat.mul_le_mul_right _ this
  have h4L_eq : 4 * (L * (S1 P (N0 + k)).card) = 4 * L * (S1 P (N0 + k)).card := by ring
  omega

/-- **Four-way equivalence of minimal-stuck and failed-shift vanishing**:
under `P 0`, right-truncation closure, and `(n + 1) * (rightDef P n).card = o(|prefSet P n|)`,
all four vanishing conditions (`S0`, `S1`, `stBelow`, `failedShiftBelow`) are equivalent! -/
theorem stuck_four_way_equivalence (P : ℕ → Prop)
    (h0 : P 0) (hdiv : ∀ x, P x → P (x / 10))
    (hR : ∀ L, ∃ N, ∀ n ≥ N, L * (n + 1) * (rightDef P n).card ≤ (prefSet P n).card) :
    ((∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card)) ∧
    ((∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card)) ∧
    ((∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card) ↔
     (∀ L, ∃ N, ∀ n ≥ N, L * (failedShiftBelow P n).card ≤ (prefSet P n).card)) := by
  have h01 : (∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card) ↔
      (∀ L, ∃ N, ∀ n ≥ N, L * (S1 P n).card ≤ (prefSet P n).card) :=
    ⟨fun hS0 => S0_and_R_vanishing_implies_S1_vanishing P h0 hdiv hS0 hR,
     fun hS1 => S0_vanishing_of_S1_and_R P hdiv h0 hS1 hR⟩
  have h0st : (∀ L, ∃ N, ∀ n ≥ N, L * (S0 P n).card ≤ (prefSet P n).card) ↔
      (∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card) := by
    constructor
    · intro hS0 L
      have hS1 := h01.mp hS0
      obtain ⟨N0, hN0⟩ := hS0 (2 * L)
      obtain ⟨N1, hN1⟩ := hS1 (2 * L)
      refine ⟨max N0 N1, fun n hn => ?_⟩
      have hpart := stBelow_eq_S0_add_S1 P n
      have h0n := hN0 n ((le_max_left N0 N1).trans hn)
      have h1n := hN1 n ((le_max_right N0 N1).trans hn)
      have hmul : 2 * (L * (stBelow P n).card) =
          2 * L * (S0 P n).card + 2 * L * (S1 P n).card := by rw [hpart]; ring
      omega
    · intro hst L
      obtain ⟨N, hN⟩ := hst L
      refine ⟨N, fun n hn => ?_⟩
      have hpart := stBelow_eq_S0_add_S1 P n
      have hle : (S0 P n).card ≤ (stBelow P n).card := by omega
      exact (Nat.mul_le_mul_left L hle).trans (hN n hn)
  have hstfs : (∀ L, ∃ N, ∀ n ≥ N, L * (stBelow P n).card ≤ (prefSet P n).card) ↔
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
  exact ⟨h01, h0st, hstfs⟩

/-- **Exponential `O(n · 9^n)` transfer from `S0` and `R` to `S1`, `stBelow`, and `failedShiftBelow`**:
if `(S0 P t).card ≤ C * 9^t` and `t * (rightDef P t).card ≤ C * 9^t` for all `t`, then
`(S1 P n).card ≤ ((S1 P 0).card + (9 + 90 * C) * n) * 9^n` for every `n`, and consequently
`(stBelow P n).card ≤ ((S1 P 0).card + 9 + 91 * C) * (n + 1) * 9^n`. -/
theorem S0_and_R_exp9_implies_stBelow_n_mul_exp9 (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) {C : ℕ}
    (hS0 : ∀ t, (S0 P t).card ≤ C * 9 ^ t)
    (hR : ∀ t, t * (rightDef P t).card ≤ C * 9 ^ t) :
    (∀ n, (S1 P n).card ≤ ((S1 P 0).card + (9 + 90 * C) * n) * 9 ^ n) ∧
    (∀ n, (stBelow P n).card ≤ ((S1 P 0).card + 9 + 91 * C) * (n + 1) * 9 ^ n) := by
  have hS1 : ∀ n, (S1 P n).card ≤ ((S1 P 0).card + (9 + 90 * C) * n) * 9 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ t ih =>
      have hstep := S1_step_bound P hdiv t
      have hS0t := hS0 t
      have hRt := hR t
      have h9pow : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by decide)
      have h9_le : 9 ≤ 9 * 9 ^ t := by nlinarith
      have h9S0 : 9 * (S0 P t).card ≤ 9 * C * 9 ^ t := by nlinarith
      have h81R : 81 * t * (rightDef P t).card ≤ 81 * C * 9 ^ t := by
        have : 81 * t * (rightDef P t).card = 81 * (t * (rightDef P t).card) := by ring
        rw [this]; exact (Nat.mul_le_mul_left 81 hRt).trans_eq (by ring)
      have h9S1 : 9 * (S1 P t).card ≤ 9 * (((S1 P 0).card + (9 + 90 * C) * t) * 9 ^ t) :=
        Nat.mul_le_mul_left 9 ih
      have hrhs :
          9 * 9 ^ t + 9 * C * 9 ^ t +
          9 * (((S1 P 0).card + (9 + 90 * C) * t) * 9 ^ t) + 81 * C * 9 ^ t ≤
          ((S1 P 0).card + (9 + 90 * C) * (t + 1)) * 9 ^ (t + 1) := by
        rw [pow_succ']
        nlinarith [Nat.zero_le (9 ^ t)]
      omega
  refine ⟨hS1, fun n => ?_⟩
  have hpart := stBelow_eq_S0_add_S1 P n
  have h0n := hS0 n
  have h1n := hS1 n
  have hcomb : C * 9 ^ n + ((S1 P 0).card + (9 + 90 * C) * n) * 9 ^ n ≤
      ((S1 P 0).card + 9 + 91 * C) * (n + 1) * 9 ^ n := by
    have hcoeff : C + ((S1 P 0).card + (9 + 90 * C) * n) ≤
        ((S1 P 0).card + 9 + 91 * C) * (n + 1) := by nlinarith
    have hfac : C * 9 ^ n + ((S1 P 0).card + (9 + 90 * C) * n) * 9 ^ n =
        (C + ((S1 P 0).card + (9 + 90 * C) * n)) * 9 ^ n := by ring
    rw [hfac]
    exact Nat.mul_le_mul_right (9 ^ n) hcoeff
  omega

end Sum301.Div9AndDualStuck
