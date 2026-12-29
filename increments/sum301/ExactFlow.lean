import ZeroCarries

/-!
# Exact base-10 nonzero-digit flow, overlap conservation, and adjacent-nonzero carry bounds
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Proves the exact universal conservation laws governing base-10 addition and
adjacent-sum digit flow on OEIS A301743:

1. **Exact pointwise base-10 addition balance (`nz_add_overlap_add_zeroCarries_eq`)**:
   For ALL `x, y : ℕ`,
   `nz (x + y) + overlap x y + zeroCarries x y = nz x + nz y + freeCarryDeaths x y`.
2. **Exact four-term nonnegative decomposition of `nzDeficit` (`nz_four_term_exact`,
   `nzDeficit_eq_four_terms`, `zero_nzDeficit_iff`)**:
   For ALL `x, y : ℕ`,
   `nzDeficit x y = zeroCarries x y + noCarryOverlap x y + carryContinueOverlap x y + carryAbsorbs x y`,
   together with the exact carry-run and overlap partitions
   `carryStarts x y = freeCarryDeaths x y + carryAbsorbs x y` and
   `overlap x y = carryStarts x y + noCarryOverlap x y + carryContinueOverlap x y`.
3. **Universal free-carry-death ≤ zero-carry + adjacent-nonzero law
   (`freeCarryDeaths_le_zeroCarries_add_adjNz`, `nz_add_overlap_le_add_adjNz`)**:
   For ALL `x, y : ℕ`,
   `freeCarryDeaths x y ≤ zeroCarries x y + adjNz (x + y)`,
   and consequently
   `nz (x + y) + overlap x y ≤ nz x + nz y + adjNz (x + y)`.
4. **Exact unconditional conservation laws on OEIS A301743
   (`exact_nz_conservation_law`, `exact_overlap_balance_law`,
   `sumZeroRun_add_queue_nz_add_rest_le`, `greedy_overlap_budget_le_nz_add_adjNz`)**:
   For every `n ≥ 11` with `Lag a (n + 1) r`:
   - `nz r + ∑ i < n, (zeroCarries + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1)) = ∑ i ∈ Ico 1 n, nz (a i)`,
   - `sumZeroRun a n + nz r + ∑ i < n, (noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1)) ≤ 2 + ∑ i ∈ Ico 1 n, nz (a i)`,
   - `nz r + ∑ i < n, overlap (a i) (a (i+1)) ≤ ∑ i ∈ Ico 1 n, nz (a i) + ∑ i < n, adjNz (a i + a (i+1))`.
5. **Linear adjacent-nonzero ceiling under eventual `10 ∣ a i`
   (`adjNz_le_of_no_adj_nz`, `adjNzList_digitStr_div10_le`)**:
   Under `NoAdjNz L z`, `adjNz z ≤ L`; under eventual `10 ∣ a i` on OEIS A301743,
   no late term boundary creates an adjacent nonzero pair, so
   `adjNzList (digitStr a m) ≤ adjNzList (digitStr a S) + L * m` and every
   `n` with `digitStr (sums a) n <+: digitStr a m` obeys
   `∑ i < n, adjNz (a i + a (i+1)) ≤ adjNzList (digitStr a S) + L * m`.
-/

namespace Sum301.ExactFlow
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.Transport
open scoped Classical

/-! ### Part 1: Prefix-wise exact base-10 addition invariants -/

/-- Positions `k < M` where both `x` and `y` have a nonzero decimal digit. -/
def overlapM (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if digit x k ≠ 0 ∧ digit y k ≠ 0 then 1 else 0

/-- Positions `k < M` where an incoming carry dies into `0 + 0 + 1 = 1`. -/
def freeDeathM (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if carryAt x y k = 1 ∧ digit x k = 0 ∧ digit y k = 0 then 1 else 0

/-- Positions `k < M` where both digits are nonzero and no outgoing carry is produced. -/
def noCarryOverlapM (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M,
    if digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y (k + 1) = 0 then 1 else 0

/-- Positions `k < M` where both digits are nonzero and an incoming carry continues. -/
def carryContinueOverlapM (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M,
    if digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y k = 1 ∧ carryAt x y (k + 1) = 1 then 1 else 0

/-- Positions `k < M` where an incoming carry is absorbed by at least one nonzero digit. -/
def carryAbsorbM (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M,
    if carryAt x y k = 1 ∧ (digit x k ≠ 0 ∨ digit y k ≠ 0) ∧ carryAt x y (k + 1) = 0 then 1 else 0

/-- Positions `k < M` where a new carry run starts (`c_in = 0, c_out = 1`). -/
def carryStartM (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0

/-- Positions `k < M` where an active carry run terminates (`c_in = 1, c_out = 0`). -/
def carryEndM (x y M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0 then 1 else 0

/-- Exact pointwise prefix balance:
`nzM (x + y) M + overlapM x y M + zc x y M = nzM x M + nzM y M + freeDeathM x y M`. -/
theorem nzM_add_overlapM_add_zc_eq (x y M : ℕ) :
    nzM (x + y) M + overlapM x y M + zc x y M =
      nzM x M + nzM y M + freeDeathM x y M := by
  induction M with
  | zero => simp [nzM, overlapM, zc, freeDeathM]
  | succ M ih =>
    unfold nzM overlapM zc freeDeathM at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := digit_add_carryAt x y M
    have hdx_lt : digit x M < 10 := Nat.mod_lt _ (by decide)
    have hdy_lt : digit y M < 10 := Nat.mod_lt _ (by decide)
    have hdz_lt : digit (x + y) M < 10 := Nat.mod_lt _ (by decide)
    have hcM_le : carryAt x y M ≤ 1 := carryAt_le_one x y M
    have hcM1_le : carryAt x y (M + 1) ≤ 1 := carryAt_le_one x y (M + 1)
    have hloc :
        (if digit (x + y) M ≠ 0 then 1 else 0) +
        (if digit x M ≠ 0 ∧ digit y M ≠ 0 then 1 else 0) +
        (if digit (x + y) M = 0 ∧ carryAt x y (M + 1) = 1 then 1 else 0) =
        (if digit x M ≠ 0 then 1 else 0) +
        (if digit y M ≠ 0 then 1 else 0) +
        (if carryAt x y M = 1 ∧ digit x M = 0 ∧ digit y M = 0 then 1 else 0) := by
      split_ifs <;> omega
    omega

/-- Exact four-term prefix identity for nonzero-digit loss plus active outgoing carry. -/
theorem nzM_four_term_exact (x y M : ℕ) :
    nzM (x + y) M + carryAt x y M + zc x y M +
      noCarryOverlapM x y M + carryContinueOverlapM x y M + carryAbsorbM x y M =
      nzM x M + nzM y M := by
  induction M with
  | zero =>
    simp [nzM, zc, noCarryOverlapM, carryContinueOverlapM, carryAbsorbM, carryAt_zero]
  | succ M ih =>
    unfold nzM zc noCarryOverlapM carryContinueOverlapM carryAbsorbM at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := digit_add_carryAt x y M
    have hdx_lt : digit x M < 10 := Nat.mod_lt _ (by decide)
    have hdy_lt : digit y M < 10 := Nat.mod_lt _ (by decide)
    have hdz_lt : digit (x + y) M < 10 := Nat.mod_lt _ (by decide)
    have hcM_le : carryAt x y M ≤ 1 := carryAt_le_one x y M
    have hcM1_le : carryAt x y (M + 1) ≤ 1 := carryAt_le_one x y (M + 1)
    have hloc :
        (if digit (x + y) M ≠ 0 then 1 else 0) + carryAt x y (M + 1) +
        (if digit (x + y) M = 0 ∧ carryAt x y (M + 1) = 1 then 1 else 0) +
        (if digit x M ≠ 0 ∧ digit y M ≠ 0 ∧ carryAt x y (M + 1) = 0 then 1 else 0) +
        (if digit x M ≠ 0 ∧ digit y M ≠ 0 ∧ carryAt x y M = 1 ∧ carryAt x y (M + 1) = 1 then 1 else 0) +
        (if carryAt x y M = 1 ∧ (digit x M ≠ 0 ∨ digit y M ≠ 0) ∧ carryAt x y (M + 1) = 0 then 1 else 0) =
        (if digit x M ≠ 0 then 1 else 0) + (if digit y M ≠ 0 then 1 else 0) + carryAt x y M := by
      split_ifs <;> omega
    omega

/-- Carry-run balance on prefixes: `carryStartM = carryEndM + carryAt`. -/
theorem carryStartM_eq_carryEndM_add_carryAt (x y M : ℕ) :
    carryStartM x y M = carryEndM x y M + carryAt x y M := by
  induction M with
  | zero => simp [carryStartM, carryEndM, carryAt_zero]
  | succ M ih =>
    unfold carryStartM carryEndM at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hcM_le : carryAt x y M ≤ 1 := carryAt_le_one x y M
    have hcM1_le : carryAt x y (M + 1) ≤ 1 := carryAt_le_one x y (M + 1)
    have hloc :
        (if carryAt x y M = 0 ∧ carryAt x y (M + 1) = 1 then 1 else 0) + carryAt x y M =
        (if carryAt x y M = 1 ∧ carryAt x y (M + 1) = 0 then 1 else 0) + carryAt x y (M + 1) := by
      split_ifs <;> omega
    omega

/-- Every carry termination is either a free carry death (`0 + 0 + 1`) or a carry absorption. -/
theorem carryEndM_eq_freeDeathM_add_absorbM (x y M : ℕ) :
    carryEndM x y M = freeDeathM x y M + carryAbsorbM x y M := by
  unfold carryEndM freeDeathM carryAbsorbM
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hstep := digit_add_carryAt x y k
  have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-- Every overlap position is uniquely a carry start, a no-carry overlap, or a
carry-continuing overlap. -/
theorem overlapM_eq_three_terms (x y M : ℕ) :
    overlapM x y M = carryStartM x y M + noCarryOverlapM x y M + carryContinueOverlapM x y M := by
  unfold overlapM carryStartM noCarryOverlapM carryContinueOverlapM
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hstep := digit_add_carryAt x y k
  have hdx_lt : digit x k < 10 := Nat.mod_lt _ (by decide)
  have hdy_lt : digit y k < 10 := Nat.mod_lt _ (by decide)
  have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
  have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-! ### Part 2: Global exact base-10 addition laws -/

def overlap (x y : ℕ) : ℕ := overlapM x y (D (x + y)).length
def freeCarryDeaths (x y : ℕ) : ℕ := freeDeathM x y (D (x + y)).length
def noCarryOverlap (x y : ℕ) : ℕ := noCarryOverlapM x y (D (x + y)).length
def carryContinueOverlap (x y : ℕ) : ℕ := carryContinueOverlapM x y (D (x + y)).length
def carryAbsorbs (x y : ℕ) : ℕ := carryAbsorbM x y (D (x + y)).length
def carryStarts (x y : ℕ) : ℕ := carryStartM x y (D (x + y)).length

private theorem nzM_eq_nz' {z M : ℕ} (h : z < 10 ^ M) : nzM z M = nz z := by
  induction M generalizing z with
  | zero =>
    have hz : z = 0 := by simp at h; omega
    subst hz; simp [nzM, nz_zero]
  | succ M ih =>
    unfold nzM
    rw [Finset.sum_range_succ']
    have h0 : digit z 0 = z % 10 := by simp [digit]
    have hshift : ∀ k, digit z (k + 1) = digit (z / 10) k := by
      intro k; simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    have hq : z / 10 < 10 ^ M := by
      rw [pow_succ'] at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact h)
    simp_rw [hshift]
    change nzM (z / 10) M + (if digit z 0 ≠ 0 then 1 else 0) = nz z
    rw [ih hq, h0]
    have hdiv := nz_div_add_mod z
    by_cases hm : z % 10 = 0
    · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero] at hdiv ⊢
      exact hdiv.symm
    · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte] at hdiv ⊢
      omega

/-- **Exact universal base-10 addition balance**:
for ALL `x, y : ℕ`,
`nz (x + y) + overlap x y + zeroCarries x y = nz x + nz y + freeCarryDeaths x y`. -/
theorem nz_add_overlap_add_zeroCarries_eq (x y : ℕ) :
    nz (x + y) + overlap x y + zeroCarries x y =
      nz x + nz y + freeCarryDeaths x y := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have h := nzM_add_overlapM_add_zc_eq x y M
  rw [nzM_eq_nz' hxy_lt,
    nzM_eq_nz' (lt_of_le_of_lt (Nat.le_add_right x y) hxy_lt),
    nzM_eq_nz' (lt_of_le_of_lt (Nat.le_add_left y x) hxy_lt)] at h
  exact h

/-- **Exact four-term nonnegative decomposition of nonzero-digit flow**:
for ALL `x, y : ℕ`,
`nz (x + y) + zeroCarries x y + noCarryOverlap x y + carryContinueOverlap x y + carryAbsorbs x y = nz x + nz y`. -/
theorem nz_four_term_exact (x y : ℕ) :
    nz (x + y) + zeroCarries x y + noCarryOverlap x y +
      carryContinueOverlap x y + carryAbsorbs x y = nz x + nz y := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have h := nzM_four_term_exact x y M
  rw [carryAt_eq_zero_of_lt hxy_lt, Nat.add_zero,
    nzM_eq_nz' hxy_lt,
    nzM_eq_nz' (lt_of_le_of_lt (Nat.le_add_right x y) hxy_lt),
    nzM_eq_nz' (lt_of_le_of_lt (Nat.le_add_left y x) hxy_lt)] at h
  exact h

theorem nzDeficit_eq_four_terms (x y : ℕ) :
    nzDeficit x y =
      zeroCarries x y + noCarryOverlap x y + carryContinueOverlap x y + carryAbsorbs x y := by
  have h := nz_four_term_exact x y
  unfold nzDeficit
  omega

theorem carryStarts_eq_freeDeaths_add_absorbs (x y : ℕ) :
    carryStarts x y = freeCarryDeaths x y + carryAbsorbs x y := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have h1 := carryStartM_eq_carryEndM_add_carryAt x y M
  rw [carryAt_eq_zero_of_lt hxy_lt, Nat.add_zero, carryEndM_eq_freeDeathM_add_absorbM] at h1
  exact h1

theorem overlap_eq_three_terms (x y : ℕ) :
    overlap x y = carryStarts x y + noCarryOverlap x y + carryContinueOverlap x y :=
  overlapM_eq_three_terms x y (D (x + y)).length

theorem freeCarryDeaths_le_overlap (x y : ℕ) :
    freeCarryDeaths x y ≤ overlap x y := by
  have h1 := carryStarts_eq_freeDeaths_add_absorbs x y
  have h2 := overlap_eq_three_terms x y
  omega

theorem zero_nzDeficit_iff (x y : ℕ) :
    nzDeficit x y = 0 ↔
      zeroCarries x y = 0 ∧ noCarryOverlap x y = 0 ∧
      carryContinueOverlap x y = 0 ∧ carryAbsorbs x y = 0 := by
  rw [nzDeficit_eq_four_terms]
  omega

/-! ### Part 3: Adjacent nonzero digit pairs and universal free-carry-death bound -/

/-- Number of adjacent nonzero decimal digit pairs `(k, k + 1)` in `z`. -/
def adjNz (z : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D z).length,
    if digit z k ≠ 0 ∧ digit z (k + 1) ≠ 0 then 1 else 0

/-- **Universal free-carry-death ≤ zero-carry + adjacent-nonzero law**:
every free carry death at position `j + 1` (`0 + 0 + 1 = 1`) forces
`digit (x + y) (j + 1) = 1 ≠ 0`, so position `j` is either a zero-producing carry
(when `digit (x + y) j = 0`) or an adjacent nonzero pair of `x + y` (when
`digit (x + y) j ≠ 0`). Holds unconditionally for ALL `x, y : ℕ`. -/
theorem freeCarryDeaths_le_zeroCarries_add_adjNz (x y : ℕ) :
    freeCarryDeaths x y ≤ zeroCarries x y + adjNz (x + y) := by
  unfold freeCarryDeaths freeDeathM zeroCarries zc adjNz
  cases hM : (D (x + y)).length with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : carryAt x y 0 = 0 := carryAt_zero x y
    simp only [h0, zero_ne_one, false_and, ↓reduceIte, Nat.add_zero]
    rw [← Finset.sum_add_distrib]
    have hsub :
        ∑ j ∈ Finset.range m,
          (if carryAt x y (j + 1) = 1 ∧ digit x (j + 1) = 0 ∧ digit y (j + 1) = 0 then 1 else 0) ≤
        ∑ j ∈ Finset.range m,
          ((if digit (x + y) j = 0 ∧ carryAt x y (j + 1) = 1 then 1 else 0) +
           (if digit (x + y) j ≠ 0 ∧ digit (x + y) (j + 1) ≠ 0 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hfd : carryAt x y (j + 1) = 1 ∧ digit x (j + 1) = 0 ∧ digit y (j + 1) = 0
      · rcases hfd with ⟨hc, hdx, hdy⟩
        have hstep := digit_add_carryAt x y (j + 1)
        have hdz_lt : digit (x + y) (j + 1) < 10 := Nat.mod_lt _ (by decide)
        have hc2_le : carryAt x y (j + 2) ≤ 1 := carryAt_le_one x y (j + 2)
        have hdz1 : digit (x + y) (j + 1) = 1 := by omega
        by_cases hj0 : digit (x + y) j = 0
        · simp [hc, hdx, hdy, hj0]
        · simp [hc, hdx, hdy, hj0, hdz1]
      · simp [hfd]
    exact hsub.trans (by
      rw [Finset.sum_range_succ]
      omega)

/-- **Universal overlap/adjacent-nonzero inequality**:
for ALL `x, y : ℕ`, `nz (x + y) + overlap x y ≤ nz x + nz y + adjNz (x + y)`. -/
theorem nz_add_overlap_le_add_adjNz (x y : ℕ) :
    nz (x + y) + overlap x y ≤ nz x + nz y + adjNz (x + y) := by
  have h1 := nz_add_overlap_add_zeroCarries_eq x y
  have h2 := freeCarryDeaths_le_zeroCarries_add_adjNz x y
  omega

/-! ### Part 4: Exact unconditional conservation laws on OEIS A301743 -/

/-- **Exact unconditional four-term nonzero-digit conservation law on OEIS A301743**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`nz r + ∑ i < n, (zeroCarries + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1)) = ∑ i ∈ Ico 1 n, nz (a i)`. -/
theorem exact_nz_conservation_law {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    nz r + ∑ i ∈ Finset.range n,
      (zeroCarries (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
       carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) =
      ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
  have h := queue_nz_conservation ha hn lag
  have hcongr : ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) =
      ∑ i ∈ Finset.range n,
        (zeroCarries (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) :=
    Finset.sum_congr rfl (fun i _ => nzDeficit_eq_four_terms (a i) (a (i + 1)))
  rwa [← hcongr]

/-- **Exact unconditional overlap / free-carry-death balance on OEIS A301743**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`nz r + ∑ i < n, (overlap + zeroCarries)(a i, a (i+1)) = ∑ i ∈ Ico 1 n, nz (a i) + ∑ i < n, freeCarryDeaths (a i) (a (i+1))`. -/
theorem exact_overlap_balance_law {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    nz r + ∑ i ∈ Finset.range n, (overlap (a i) (a (i + 1)) + zeroCarries (a i) (a (i + 1))) =
      (∑ i ∈ Finset.Ico 1 n, nz (a i)) +
        ∑ i ∈ Finset.range n, freeCarryDeaths (a i) (a (i + 1)) := by
  have hcons := queue_nz_conservation ha hn lag
  have hpair : ∑ i ∈ Finset.range n, (overlap (a i) (a (i + 1)) + zeroCarries (a i) (a (i + 1))) =
      (∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, freeCarryDeaths (a i) (a (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h1 := nz_add_overlap_add_zeroCarries_eq (a i) (a (i + 1))
    have h2 := nz_four_term_exact (a i) (a (i + 1))
    have h3 := nzDeficit_eq_four_terms (a i) (a (i + 1))
    omega
  omega

/-- **Sharpened joint `sumZeroRun + nz + overlap/absorb` conservation ceiling**:
strictly improves `ZeroCarries.sumZeroRun_add_queue_nz_le` by adding the three
extra nonnegative channels `noCarryOverlap + carryContinueOverlap + carryAbsorbs`. -/
theorem sumZeroRun_add_queue_nz_add_rest_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    sumZeroRun a n + nz r +
      ∑ i ∈ Finset.range n,
        (noCarryOverlap (a i) (a (i + 1)) + carryContinueOverlap (a i) (a (i + 1)) +
         carryAbsorbs (a i) (a (i + 1))) ≤
      2 + ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
  have hzc := sumZeroRun_le_zeroCarries ha hn
  have hico_le : ∑ i ∈ Finset.Ico 11 n, zeroCarries (a i) (a (i + 1)) ≤
      ∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1)) :=
    Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
  have hcons := exact_nz_conservation_law ha hn lag
  have hsplit :
      ∑ i ∈ Finset.range n,
        (zeroCarries (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) =
      (∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1))) +
      ∑ i ∈ Finset.range n,
        (noCarryOverlap (a i) (a (i + 1)) + carryContinueOverlap (a i) (a (i + 1)) +
         carryAbsorbs (a i) (a (i + 1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; omega
  omega

/-- **Unconditional cumulative overlap budget on OEIS A301743**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`nz r + ∑ i < n, overlap (a i) (a (i+1)) ≤ ∑ i ∈ Ico 1 n, nz (a i) + ∑ i < n, adjNz (a i + a (i+1))`. -/
theorem greedy_overlap_budget_le_nz_add_adjNz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    nz r + ∑ i ∈ Finset.range n, overlap (a i) (a (i + 1)) ≤
      (∑ i ∈ Finset.Ico 1 n, nz (a i)) +
        ∑ i ∈ Finset.range n, adjNz (a i + a (i + 1)) := by
  have hbal := exact_overlap_balance_law ha hn lag
  have hfd : ∑ i ∈ Finset.range n, freeCarryDeaths (a i) (a (i + 1)) ≤
      (∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, adjNz (a i + a (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => freeCarryDeaths_le_zeroCarries_add_adjNz (a i) (a (i + 1)))
  have hsplit : ∑ i ∈ Finset.range n, (overlap (a i) (a (i + 1)) + zeroCarries (a i) (a (i + 1))) =
      (∑ i ∈ Finset.range n, overlap (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1)) := Finset.sum_add_distrib
  omega

/-! ### Part 5: Adjacent nonzero pairs on digit lists and linear ceiling under `10 ∣ a i` -/

/-- Count of adjacent nonzero digit pairs in a decimal digit list. -/
def adjNzList : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) + adjNzList (b :: t)

theorem adjNzList_reverse (l : List ℕ) : adjNzList l.reverse = adjNzList l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [adjNzList]
    | cons b u =>
      have haux : ∀ (xs : List ℕ) (x y : ℕ),
          adjNzList (xs ++ [y, x]) = adjNzList (xs ++ [y]) + (if x ≠ 0 ∧ y ≠ 0 then 1 else 0) := by
        intro xs
        induction xs with
        | nil =>
          intro x y
          simp only [List.nil_append, adjNzList, Nat.add_zero, Nat.zero_add]
          split_ifs <;> omega
        | cons c rest ih_xs =>
          intro x y
          cases rest with
          | nil =>
            simp only [List.cons_append, List.nil_append, adjNzList, Nat.add_zero]
            split_ifs <;> omega
          | cons d rest' =>
            simp only [List.cons_append, adjNzList]
            have hrec := ih_xs x y
            simp only [List.cons_append] at hrec
            omega
      have hrev : (a :: b :: u).reverse = u.reverse ++ [b, a] := by
        simp [List.reverse_cons, List.append_assoc]
      have hrev_bt : (b :: u).reverse = u.reverse ++ [b] := by
        simp [List.reverse_cons]
      rw [hrev, haux u.reverse a b, ← hrev_bt, ih]
      simp only [adjNzList]
      omega

theorem adjNzList_append_ge (u v : List ℕ) :
    adjNzList u + adjNzList v ≤ adjNzList (u ++ v) := by
  induction u with
  | nil => simp [adjNzList]
  | cons a t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => simp [adjNzList]
      | cons b w => simp [adjNzList]
    | cons b u' =>
      simp only [List.cons_append, adjNzList] at ih ⊢
      omega

theorem adjNzList_append_of_ends_zero {u v : List ℕ} (h0 : u.getLast? = some 0) :
    adjNzList (u ++ v) = adjNzList u + adjNzList v := by
  induction u with
  | nil => simp at h0
  | cons a t ih =>
    cases t with
    | nil =>
      have ha0 : a = 0 := by simpa using h0
      subst ha0
      cases v with
      | nil => simp [adjNzList]
      | cons b w => simp [adjNzList]
    | cons b u' =>
      have h0' : (b :: u').getLast? = some 0 := by simpa using h0
      have hrec := ih h0'
      simp only [List.cons_append, adjNzList] at hrec ⊢
      omega

theorem adjNzList_mono_prefix {u v : List ℕ} (h : u <+: v) :
    adjNzList u ≤ adjNzList v := by
  obtain ⟨w, rfl⟩ := h
  have := adjNzList_append_ge u w
  omega

private theorem adjNzList_digits_eq_adjNz (z : ℕ) :
    adjNzList (Nat.digits 10 z) = adjNz z := by
  have haux : ∀ n, ∀ z, (Nat.digits 10 z).length = n → adjNzList (Nat.digits 10 z) = adjNz z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have hnil : Nat.digits 10 z = [] := List.length_eq_zero_iff.mp hz
      have hz0 : z = 0 := Nat.digits_eq_nil_iff_eq_zero.mp hnil
      subst hz0
      simp [adjNz, adjNzList, D]
    | succ n ih =>
      intro z hz
      have hz_ne : z ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp (by
        intro hnil; rw [hnil] at hz; simp at hz)
      have hdig : Nat.digits 10 z = z % 10 :: Nat.digits 10 (z / 10) :=
        Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hz_ne)
      have hq_len : (Nat.digits 10 (z / 10)).length = n := by
        rw [hdig, List.length_cons] at hz; omega
      have hlen_D : (D z).length = n + 1 := by simp [D, hz]
      have hlen_Dq : (D (z / 10)).length = n := by simp [D, hq_len]
      have hshift : ∀ k, digit z (k + 1) = digit (z / 10) k := by
        intro k; simp [digit, pow_succ', Nat.div_div_eq_div_mul]
      have h0 : digit z 0 = z % 10 := by simp [digit]
      have h1 : digit z 1 = (z / 10) % 10 := by simp [digit]
      have hadj_succ : adjNz z =
          (if z % 10 ≠ 0 ∧ (z / 10) % 10 ≠ 0 then 1 else 0) + adjNz (z / 10) := by
        unfold adjNz
        rw [hlen_D, hlen_Dq, Finset.sum_range_succ', h0, h1]
        simp_rw [hshift]
        omega
      rw [hadj_succ, ← ih (z / 10) hq_len, hdig]
      cases hqt : Nat.digits 10 (z / 10) with
      | nil =>
        have hq0 : z / 10 = 0 := Nat.digits_eq_nil_iff_eq_zero.mp hqt
        simp [adjNzList, hq0]
      | cons b rest =>
        have hq_pos : 0 < z / 10 := by
          apply Nat.pos_of_ne_zero
          intro h0q
          rw [h0q, Nat.digits_zero] at hqt
          exact List.cons_ne_nil b rest hqt.symm
        have hb : b = (z / 10) % 10 := by
          have hqdef := Nat.digits_def' (by decide : 1 < 10) hq_pos
          rw [hqt] at hqdef
          exact (List.cons.inj hqdef).1
        rw [hb]
        simp [adjNzList]
  exact haux (Nat.digits 10 z).length z rfl

theorem adjNzList_D_eq_adjNz (z : ℕ) : adjNzList (D z) = adjNz z := by
  unfold D
  rw [adjNzList_reverse, adjNzList_digits_eq_adjNz]

/-- Under `NoAdjNz L z`, at most `L` adjacent nonzero digit pairs occur in `z`. -/
theorem adjNz_le_of_no_adj_nz {L z : ℕ} (hsp : NoAdjNz L z) : adjNz z ≤ L := by
  unfold adjNz
  let M := (D z).length
  have hzero_top : digit z M = 0 := by
    have hz_lt : z < 10 ^ M := by
      simpa only [M, D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl
    simp [digit, Nat.div_eq_of_lt hz_lt]
  have hsum_le :
      ∑ k ∈ Finset.range M, (if digit z k ≠ 0 ∧ digit z (k + 1) ≠ 0 then 1 else 0) ≤
      ∑ k ∈ Finset.range M, (if M ≤ k + 1 + L ∧ k + 1 < M then 1 else 0) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    by_cases htop : k + 1 = M
    · rw [htop, hzero_top]
      simp
    · by_cases hsp_k : k + 1 + L < M
      · rcases hsp k hsp_k with h0 | h1
        · simp [h0]
        · simp [h1]
      · have hcond : M ≤ k + 1 + L ∧ k + 1 < M := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte]
        split_ifs <;> omega
  refine hsum_le.trans ?_
  have hfilt : (Finset.range M).filter (fun k => M ≤ k + 1 + L ∧ k + 1 < M) ⊆
      Finset.Ico (M - 1 - L) (M - 1) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    ∑ k ∈ Finset.range M, (if M ≤ k + 1 + L ∧ k + 1 < M then 1 else 0)
        = ((Finset.range M).filter (fun k => M ≤ k + 1 + L ∧ k + 1 < M)).card := by
          rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ (Finset.Ico (M - 1 - L) (M - 1)).card := Finset.card_le_card hfilt
    _ = (M - 1) - (M - 1 - L) := Nat.card_Ico _ _
    _ ≤ L := by omega

private theorem D_getLast_zero_of_div10 {z : ℕ} (hz : 0 < z) (h10 : 10 ∣ z) :
    (D z).getLast? = some 0 := by
  have hmod : z % 10 = 0 := Nat.mod_eq_zero_of_dvd h10
  have hdef : Nat.digits 10 z = 0 :: Nat.digits 10 (z / 10) := by
    rw [Nat.digits_def' (by decide : 1 < 10) hz, hmod]
  unfold D
  rw [hdef, List.reverse_cons]
  simp

/-- Under eventual `10 ∣ a i` on OEIS A301743, no late term boundary creates an
adjacent nonzero digit pair and every late term contributes at most `L` pairs,
so `adjNzList (digitStr a m)` grows at most linearly in `m`. -/
theorem adjNzList_digitStr_div10_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (h10 : ∀ i ≥ N, 10 ∣ a i) :
    let S := max 12 N
    let L := (D ((Finset.range N).sup a)).length
    ∀ m, adjNzList (digitStr a m) ≤ adjNzList (digitStr a (S + 1)) + L * m := by
  intro S L m
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := Inventory.guards ha hv
  have hsp := no_adj_nz_of_div10 hv cut h10
  by_cases hm : m ≤ S + 1
  · exact (adjNzList_mono_prefix (digitStr_prefix_le hm)).trans (Nat.le_add_right _ _)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show S + 1 ≤ m by omega)
    clear hm
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show S + 1 + (t + 1) = (S + 1 + t) + 1 by omega, step a]
      have hlast_ds : (digitStr a (S + 1 + t)).getLast? = some 0 := by
        rw [show S + 1 + t = (S + t) + 1 by omega, step a]
        have hlast_term : (D (a (S + t))).getLast? = some 0 :=
          D_getLast_zero_of_div10 (hv.1 (S + t)) (h10 (S + t) (by dsimp only [S]; omega))
        have hne : D (a (S + t)) ≠ [] :=
          List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (hv.1 (S + t)).ne')
        rw [List.getLast?_append_of_ne_nil _ hne]
        exact hlast_term
      rw [adjNzList_append_of_ends_zero hlast_ds, adjNzList_D_eq_adjNz]
      have hterm_le : adjNz (a (S + 1 + t)) ≤ L :=
        adjNz_le_of_no_adj_nz (hsp (S + 1 + t) (by dsimp only [S]; omega))
      have hmul : L * (S + 1 + t) + L = L * (S + 1 + t + 1) := by ring
      omega

/-- Cumulative adjacent-nonzero pairs of the first `n` adjacent sums are bounded
linearly by the consuming index `m` under eventual `10 ∣ a i`. -/
theorem sum_adjNz_div10_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (h10 : ∀ i ≥ N, 10 ∣ a i) :
    let S := max 12 N
    let L := (D ((Finset.range N).sup a)).length
    ∀ n m, digitStr (sums a) n <+: digitStr a m →
      ∑ i ∈ Finset.range n, adjNz (a i + a (i + 1)) ≤
        adjNzList (digitStr a (S + 1)) + L * m := by
  intro S L n m hpre
  have hsum_le : ∀ k, ∑ i ∈ Finset.range k, adjNz (a i + a (i + 1)) ≤
      adjNzList (digitStr (sums a) k) := by
    intro k
    induction k with
    | zero => simp [digitStr, adjNzList]
    | succ k ih =>
      rw [Finset.sum_range_succ, step (sums a) k]
      have h1 := adjNzList_append_ge (digitStr (sums a) k) (D (sums a k))
      rw [adjNzList_D_eq_adjNz] at h1
      exact (Nat.add_le_add_right ih _).trans h1
  exact (hsum_le n).trans ((adjNzList_mono_prefix hpre).trans (adjNzList_digitStr_div10_le ha h10 m))

end Sum301.ExactFlow
