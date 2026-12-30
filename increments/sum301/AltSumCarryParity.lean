import TailWordAvoidance

/-!
# Exact alternating digit-sum carry-parity laws, high-column carry-ripple localization,
and `v10` / `maxNineRun` carry bridges on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Establishes three unifying structural laws for base-10 addition and OEIS A301743:

1. **Exact even/odd column digit-sum & alternating-sum carry-parity laws**
   (`dsEven_add_dsOdd_eq_digitSum`, `evenCarries_add_oddCarries_eq_carries`,
    `dsEven_add_carry_eq`, `dsOdd_add_carry_eq`, `altSum_add_eq`, `eleven_dvd_sub_altSum`,
    `evenCarries_add_evenCarryEnds_eq`, `evenCarries_add_oddCarryStarts_eq`,
    `altSum_add_eq_carryStarts_ends`, `abs_evenCarries_sub_oddCarries_le_carryStarts`,
    `abs_altSum_defect_le_eleven_carryStarts`, `carries_le_two_evenCarries_add_carryStarts`,
    `carries_le_two_oddCarries_add_carryStarts`, `two_mul_carryStarts_le_min_len_add_one`,
    `two_mul_abs_altSum_defect_le_min_len`):
   - Splitting base-10 digits and carries by column parity yields the exact `ℕ` identities:
     `dsEven x + dsEven y + oddCarries x y = dsEven (x + y) + 10 * evenCarries x y` and
     `dsOdd x + dsOdd y + evenCarries x y = dsOdd (x + y) + 10 * oddCarries x y`.
   - Subtracting gives the exact alternating digit-sum addition law in `ℤ`:
     `altSum x + altSum y = altSum (x + y) + 11 * ((evenCarries x y : ℤ) - oddCarries x y)`,
     together with `11 ∣ (z : ℤ) - altSum z`.
   - Alternating-sign telescoping on `c_{k+1} - c_k` yields the exact parity-balance identities:
     `evenCarries x y + evenCarryEnds x y = oddCarries x y + evenCarryStarts x y`,
     `evenCarries x y + oddCarryStarts x y = oddCarries x y + oddCarryEnds x y`, and
     `altSum x + altSum y = altSum (x + y) + 11 * ((evenCarryStarts x y : ℤ) - evenCarryEnds x y)`.
   - Consequently, carry-parity imbalance and alternating-sum defect depend ONLY on the number
     of carry starts (not carry-run lengths!):
     `|(evenCarries x y : ℤ) - oddCarries x y| ≤ carryStarts x y`,
     `|altSum x + altSum y - altSum (x + y)| ≤ 11 * carryStarts x y`, and
     `2 * carryStarts x y ≤ min (D x).length (D y).length + 1` (sharp!).

2. **High-column carry-ripple contiguity & run-length localization**
   (`highCarries_le_maxZeroRun`, `highCarries_le_max_maxNineRun`,
    `carries_le_min_len_add_maxZeroRun`, `carries_le_min_len_add_max_maxNineRun`):
   - Above `m = min (D x).length (D y).length`, `carryAt x y (k + 1)` is monotone non-increasing,
     so the `h = highCarries x y` high carries form a SINGLE contiguous block `m .. m + h - 1`
     of `9`-digits in the longer operand turning into `0`-digits in `D (x + y)`.
   - Unconditionally for ALL `x, y : ℕ`:
     `highCarries x y ≤ maxZeroRun (D (x + y))`,
     `highCarries x y ≤ max (maxNineRun (D x)) (maxNineRun (D y))`,
     `carries x y ≤ min (D x).length (D y).length + maxZeroRun (D (x + y))`, and
     `carries x y ≤ min (D x).length (D y).length + max (maxNineRun (D x)) (maxNineRun (D y))`.

3. **OEIS A301743 carry-ripple, `div3` alternating-sum, and `maxNineRun` bridges**
   (`greedy_sum_maxZeroRun_le_sup_v10`, `greedy_highCarries_le_sup_v10`,
    `greedy_bounded_v10_implies_bounded_highCarries`,
    `div3_sum_abs_altSum_defect_le_queue_bad3`,
    `pos_density_implies_maxNineRun_unbounded`,
    `fullGrowth_implies_maxNineRun_unbounded`):
   - Every adjacent sum `D (a i + a (i + 1))` sits inside `digitStr a K`, whose `maxZeroRun`
     cannot cross nonzero term heads and is bounded by `max 1 (sup_{t < K} v10 (a t))`; hence
     `highCarries (a i) (a (i + 1)) ≤ max 1 (sup_{t < K} v10 (a t))`, and bounded `v10`
     forces uniformly bounded `highCarries` and `carries ≤ min-len + O(1)` on A301743!
   - Under eventual `3 ∣ a i`, cumulative alternating-sum defects are locked by queue `bad3`:
     `2 * ∑_{i < n} |altSum (a i) + altSum (a (i + 1)) - altSum (a i + a (i + 1))| ≤ 11 * (bad3 r + O(n))`.
   - Both positive lower prefix density and `FullGrowth` force unbounded `maxNineRun (D (a i))`.
-/

namespace Sum301.AltSumCarryParity
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.Transport Sum301.PolyLength Sum301.ExactFlow Sum301.ParentChain
open Sum301.Div7Collapse Sum301.Div9AndDualStuck Sum301.ZeroDigitBalance
open Sum301.NineDigitFlow Sum301.Div3Collapse Sum301.PrefixDensityClosure
open Sum301.TailWordAvoidance Sum301.StuckTransfer
open scoped Classical

/-! ### Part 1: Even/odd column digit sums, alternating digit sum, and carry parity -/

/-- Sum of even-indexed (`k % 2 = 0`) base-10 digits of `z` below `M`. -/
def dsEvenM (z M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if k % 2 = 0 then digit z k else 0

/-- Sum of odd-indexed (`k % 2 = 1`) base-10 digits of `z` below `M`. -/
def dsOddM (z M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if k % 2 = 1 then digit z k else 0

/-- Sum of even-indexed base-10 digits of `z` (`k = 0, 2, 4, ...`). -/
def dsEven (z : ℕ) : ℕ := dsEvenM z (D z).length

/-- Sum of odd-indexed base-10 digits of `z` (`k = 1, 3, 5, ...`). -/
def dsOdd (z : ℕ) : ℕ := dsOddM z (D z).length

/-- Signed alternating base-10 digit sum: `∑ (-1)^k * digit z k = dsEven z - dsOdd z`. -/
def altSum (z : ℕ) : ℤ := (dsEven z : ℤ) - (dsOdd z : ℤ)

/-- Number of carries generated at even columns (`k % 2 = 0`, carrying into `k + 1`). -/
def evenCarries (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length, if k % 2 = 0 then carryAt x y (k + 1) else 0

/-- Number of carries generated at odd columns (`k % 2 = 1`, carrying into `k + 1`). -/
def oddCarries (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length, if k % 2 = 1 then carryAt x y (k + 1) else 0

/-- Number of carry starts at even columns (`k % 2 = 0`, `c_k = 0`, `c_{k+1} = 1`). -/
def evenCarryStarts (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if k % 2 = 0 ∧ carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0

/-- Number of carry starts at odd columns (`k % 2 = 1`, `c_k = 0`, `c_{k+1} = 1`). -/
def oddCarryStarts (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if k % 2 = 1 ∧ carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0

/-- Number of carry ends at even columns (`k % 2 = 0`, `c_k = 1`, `c_{k+1} = 0`). -/
def evenCarryEnds (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if k % 2 = 0 ∧ carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0 then 1 else 0

/-- Number of carry ends at odd columns (`k % 2 = 1`, `c_k = 1`, `c_{k+1} = 0`). -/
def oddCarryEnds (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if k % 2 = 1 ∧ carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0 then 1 else 0

/-- Maximum length of a contiguous run of `9` digits in a list `l`. -/
noncomputable def maxNineRun (l : List ℕ) : ℕ :=
  ((Finset.range (l.length + 1)).filter (fun t => List.replicate t 9 <:+: l)).sup id

private theorem lt_ten_pow_D_len (z : ℕ) : z < 10 ^ (D z).length := by
  simpa only [D, List.length_reverse] using
    (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl

private theorem digit_eq_zero_of_D_len_le {z k : ℕ} (hk : (D z).length ≤ k) :
    digit z k = 0 := by
  have hz : z < 10 ^ k := lt_of_lt_of_le (lt_ten_pow_D_len z) (Nat.pow_le_pow_right (by decide) hk)
  simp [digit, Nat.div_eq_of_lt hz]

private theorem len_le_len_add_left_acp (x y : ℕ) : (D x).length ≤ (D (x + y)).length := by
  by_contra! hgt
  have hlt : x < 10 ^ (D (x + y)).length := lt_of_le_of_lt (Nat.le_add_right x y) (lt_ten_pow_D_len (x + y))
  have hle : (D x).length ≤ (D (x + y)).length := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hlt
  omega

private theorem dsEvenM_eq_dsEven_of_le {z M : ℕ} (hM : (D z).length ≤ M) :
    dsEvenM z M = dsEven z := by
  unfold dsEven dsEvenM
  symm
  apply Finset.sum_subset (Finset.range_mono hM)
  intro k _ hk
  have hge : (D z).length ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
  simp [digit_eq_zero_of_D_len_le hge]

private theorem dsOddM_eq_dsOdd_of_le {z M : ℕ} (hM : (D z).length ≤ M) :
    dsOddM z M = dsOdd z := by
  unfold dsOdd dsOddM
  symm
  apply Finset.sum_subset (Finset.range_mono hM)
  intro k _ hk
  have hge : (D z).length ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
  simp [digit_eq_zero_of_D_len_le hge]

private theorem sum_incoming_even_eq_oddCarries (x y : ℕ) :
    (∑ k ∈ Finset.range (D (x + y)).length, if k % 2 = 0 then carryAt x y k else 0) =
      oddCarries x y := by
  let M := (D (x + y)).length
  have hcM : carryAt x y M = 0 := carryAt_eq_zero_of_lt (lt_ten_pow_D_len (x + y))
  have h1 : (∑ k ∈ Finset.range (M + 1), if k % 2 = 0 then carryAt x y k else 0) =
      ∑ k ∈ Finset.range M, if k % 2 = 0 then carryAt x y k else 0 := by
    rw [Finset.sum_range_succ, hcM]; split_ifs <;> omega
  have h2 : (∑ k ∈ Finset.range (M + 1), if k % 2 = 0 then carryAt x y k else 0) =
      oddCarries x y := by
    rw [Finset.sum_range_succ', carryAt_zero]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.add_zero]
    unfold oddCarries
    apply Finset.sum_congr rfl
    intro k _
    have hpar : (k + 1) % 2 = 0 ↔ k % 2 = 1 := by omega
    simp only [hpar]
  exact h1.symm.trans h2

private theorem sum_incoming_odd_eq_evenCarries (x y : ℕ) :
    (∑ k ∈ Finset.range (D (x + y)).length, if k % 2 = 1 then carryAt x y k else 0) =
      evenCarries x y := by
  let M := (D (x + y)).length
  have hcM : carryAt x y M = 0 := carryAt_eq_zero_of_lt (lt_ten_pow_D_len (x + y))
  have h1 : (∑ k ∈ Finset.range (M + 1), if k % 2 = 1 then carryAt x y k else 0) =
      ∑ k ∈ Finset.range M, if k % 2 = 1 then carryAt x y k else 0 := by
    rw [Finset.sum_range_succ, hcM]; split_ifs <;> omega
  have h2 : (∑ k ∈ Finset.range (M + 1), if k % 2 = 1 then carryAt x y k else 0) =
      evenCarries x y := by
    rw [Finset.sum_range_succ', carryAt_zero]
    simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte, Nat.add_zero]
    unfold evenCarries
    apply Finset.sum_congr rfl
    intro k _
    have hpar : (k + 1) % 2 = 1 ↔ k % 2 = 0 := by omega
    simp only [hpar]
  exact h1.symm.trans h2

/-- Even and odd column digit sums partition `digitSum z`. -/
theorem dsEven_add_dsOdd_eq_digitSum (z : ℕ) :
    dsEven z + dsOdd z = digitSum z := by
  unfold dsEven dsOdd dsEvenM dsOddM
  rw [← Finset.sum_add_distrib]
  have hcongr : (∑ k ∈ Finset.range (D z).length,
      ((if k % 2 = 0 then digit z k else 0) + (if k % 2 = 1 then digit z k else 0))) =
      ∑ k ∈ Finset.range (D z).length, digit z k := by
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> omega
  rw [hcongr]
  exact sum_digits_eq_digitSum (lt_ten_pow_D_len z)

/-- Even and odd column carries partition `carries x y`. -/
theorem evenCarries_add_oddCarries_eq_carries (x y : ℕ) :
    evenCarries x y + oddCarries x y = carries x y := by
  unfold evenCarries oddCarries
  rw [← Finset.sum_add_distrib]
  have hcongr : (∑ k ∈ Finset.range (D (x + y)).length,
      ((if k % 2 = 0 then carryAt x y (k + 1) else 0) +
        (if k % 2 = 1 then carryAt x y (k + 1) else 0))) =
      ∑ k ∈ Finset.range (D (x + y)).length, carryAt x y (k + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> omega
  rw [hcongr]
  exact sum_carryAt_eq_carries (lt_ten_pow_D_len (x + y))

/-- **Exact even-column digit-sum and carry-parity identity**:
`dsEven x + dsEven y + oddCarries x y = dsEven (x + y) + 10 * evenCarries x y`. -/
theorem dsEven_add_carry_eq (x y : ℕ) :
    dsEven x + dsEven y + oddCarries x y = dsEven (x + y) + 10 * evenCarries x y := by
  let M := (D (x + y)).length
  have hxle : (D x).length ≤ M := len_le_len_add_left_acp x y
  have hyle : (D y).length ≤ M := by
    dsimp only [M]; rw [Nat.add_comm]; exact len_le_len_add_left_acp y x
  rw [← dsEvenM_eq_dsEven_of_le hxle, ← dsEvenM_eq_dsEven_of_le hyle,
    ← sum_incoming_even_eq_oddCarries x y]
  unfold dsEven dsEvenM evenCarries
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hstep := digit_add_carryAt x y k
  split_ifs <;> omega

/-- **Exact odd-column digit-sum and carry-parity identity**:
`dsOdd x + dsOdd y + evenCarries x y = dsOdd (x + y) + 10 * oddCarries x y`. -/
theorem dsOdd_add_carry_eq (x y : ℕ) :
    dsOdd x + dsOdd y + evenCarries x y = dsOdd (x + y) + 10 * oddCarries x y := by
  let M := (D (x + y)).length
  have hxle : (D x).length ≤ M := len_le_len_add_left_acp x y
  have hyle : (D y).length ≤ M := by
    dsimp only [M]; rw [Nat.add_comm]; exact len_le_len_add_left_acp y x
  rw [← dsOddM_eq_dsOdd_of_le hxle, ← dsOddM_eq_dsOdd_of_le hyle,
    ← sum_incoming_odd_eq_evenCarries x y]
  unfold dsOdd dsOddM oddCarries
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hstep := digit_add_carryAt x y k
  split_ifs <;> omega

/-- **Exact alternating digit-sum addition law**:
`altSum x + altSum y = altSum (x + y) + 11 * ((evenCarries x y : ℤ) - oddCarries x y)`. -/
theorem altSum_add_eq (x y : ℕ) :
    altSum x + altSum y = altSum (x + y) + 11 * ((evenCarries x y : ℤ) - (oddCarries x y : ℤ)) := by
  have he := dsEven_add_carry_eq x y
  have ho := dsOdd_add_carry_eq x y
  unfold altSum
  omega

private theorem sum_digit_mul_ten_pow {z M : ℕ} (h : z < 10 ^ M) :
    ∑ k ∈ Finset.range M, digit z k * 10 ^ k = z := by
  induction M generalizing z with
  | zero =>
    have hz : z = 0 := by simp at h; omega
    subst hz; simp
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have h0 : digit z 0 * 10 ^ 0 = z % 10 := by simp [digit]
    have hshift : ∀ k, digit z (k + 1) * 10 ^ (k + 1) = (digit (z / 10) k * 10 ^ k) * 10 := by
      intro k
      simp only [digit, pow_succ', Nat.div_div_eq_div_mul]
      ring
    have hq : z / 10 < 10 ^ M := by
      rw [pow_succ'] at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact h)
    simp_rw [hshift]
    rw [← Finset.sum_mul, ih hq, h0]
    have hdm := Nat.div_add_mod z 10
    omega

private theorem eleven_dvd_ten_pow_sub_sign (k : ℕ) :
    (11 : ℤ) ∣ (10 : ℤ) ^ k - (if k % 2 = 0 then (1 : ℤ) else -1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, ↓reduceIte] at hq
      simp only [hk1, ↓reduceIte]
      refine ⟨10 * q + 1, ?_⟩
      rw [pow_succ']
      linarith
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ↓reduceIte] at hq
      simp only [hk1, ↓reduceIte]
      refine ⟨10 * q - 1, ?_⟩
      rw [pow_succ']
      linarith

/-- **Exact divisibility-by-11 congruence for `altSum`**: `11 ∣ (z : ℤ) - altSum z`. -/
theorem eleven_dvd_sub_altSum (z : ℕ) :
    (11 : ℤ) ∣ (z : ℤ) - altSum z := by
  let M := (D z).length
  have hz_eq : (z : ℤ) = ∑ k ∈ Finset.range M, (digit z k : ℤ) * (10 : ℤ) ^ k := by
    have h := sum_digit_mul_ten_pow (lt_ten_pow_D_len z)
    exact_mod_cast h.symm
  have halt_eq : altSum z =
      ∑ k ∈ Finset.range M, (digit z k : ℤ) * (if k % 2 = 0 then (1 : ℤ) else -1) := by
    unfold altSum dsEven dsOdd dsEvenM dsOddM
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> omega
  rw [hz_eq, halt_eq, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro k _
  have hfac : (digit z k : ℤ) * (10 : ℤ) ^ k -
      (digit z k : ℤ) * (if k % 2 = 0 then (1 : ℤ) else -1) =
      (digit z k : ℤ) * ((10 : ℤ) ^ k - (if k % 2 = 0 then (1 : ℤ) else -1)) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_right (eleven_dvd_ten_pow_sub_sign k) _

/-! ### Part 2: Exact carry-parity start/end telescoping and sharp carry-start bounds -/

private theorem evenCarryStarts_add_oddCarryStarts (x y : ℕ) :
    evenCarryStarts x y + oddCarryStarts x y = carryStarts x y := by
  unfold evenCarryStarts oddCarryStarts carryStarts carryStartM
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> omega

private theorem evenCarryEnds_add_oddCarryEnds (x y : ℕ) :
    evenCarryEnds x y + oddCarryEnds x y = carryStarts x y := by
  let M := (D (x + y)).length
  have htel : (∑ k ∈ Finset.range M,
      ((carryAt x y (k + 1) : ℤ) - (carryAt x y k : ℤ))) = 0 := by
    have h1 : (∑ k ∈ Finset.range M,
        ((carryAt x y (k + 1) : ℤ) - (carryAt x y k : ℤ))) =
        (carryAt x y M : ℤ) - (carryAt x y 0 : ℤ) := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [h1, carryAt_eq_zero_of_lt (lt_ten_pow_D_len (x + y)), carryAt_zero]
    simp
  have hdiff : (∑ k ∈ Finset.range M,
      ((carryAt x y (k + 1) : ℤ) - (carryAt x y k : ℤ))) =
      (carryStarts x y : ℤ) - ((evenCarryEnds x y : ℤ) + (oddCarryEnds x y : ℤ)) := by
    unfold carryStarts carryStartM evenCarryEnds oddCarryEnds
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hc0 := carryAt_le_one x y k
    have hc1 := carryAt_le_one x y (k + 1)
    split_ifs <;> omega
  omega

private theorem two_mul_carry_parity_imbalance_eq (x y : ℕ) :
    2 * ((evenCarries x y : ℤ) - (oddCarries x y : ℤ)) =
      ((evenCarryStarts x y : ℤ) - (oddCarryStarts x y : ℤ)) -
        ((evenCarryEnds x y : ℤ) - (oddCarryEnds x y : ℤ)) := by
  let M := (D (x + y)).length
  have hOut : (∑ k ∈ Finset.range M,
      (if k % 2 = 0 then (1 : ℤ) else -1) * (carryAt x y (k + 1) : ℤ)) =
      (evenCarries x y : ℤ) - (oddCarries x y : ℤ) := by
    unfold evenCarries oddCarries
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> omega
  have hIn : (∑ k ∈ Finset.range M,
      (if k % 2 = 0 then (1 : ℤ) else -1) * (carryAt x y k : ℤ)) =
      (oddCarries x y : ℤ) - (evenCarries x y : ℤ) := by
    rw [← sum_incoming_even_eq_oddCarries x y, ← sum_incoming_odd_eq_evenCarries x y]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> omega
  have hRHS : (∑ k ∈ Finset.range M,
      (if k % 2 = 0 then (1 : ℤ) else -1) *
        ((carryAt x y (k + 1) : ℤ) - (carryAt x y k : ℤ))) =
      ((evenCarryStarts x y : ℤ) - (oddCarryStarts x y : ℤ)) -
        ((evenCarryEnds x y : ℤ) - (oddCarryEnds x y : ℤ)) := by
    unfold evenCarryStarts oddCarryStarts evenCarryEnds oddCarryEnds
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hc0 := carryAt_le_one x y k
    have hc1 := carryAt_le_one x y (k + 1)
    split_ifs <;> omega
  have hsub : (∑ k ∈ Finset.range M,
      (if k % 2 = 0 then (1 : ℤ) else -1) *
        ((carryAt x y (k + 1) : ℤ) - (carryAt x y k : ℤ))) =
      (∑ k ∈ Finset.range M,
        (if k % 2 = 0 then (1 : ℤ) else -1) * (carryAt x y (k + 1) : ℤ)) -
      (∑ k ∈ Finset.range M,
        (if k % 2 = 0 then (1 : ℤ) else -1) * (carryAt x y k : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsub, hOut, hIn] at hRHS
  omega

/-- **Exact carry-parity balance in `ℕ` (even starts/ends)**:
`evenCarries x y + evenCarryEnds x y = oddCarries x y + evenCarryStarts x y`. -/
theorem evenCarries_add_evenCarryEnds_eq (x y : ℕ) :
    evenCarries x y + evenCarryEnds x y = oddCarries x y + evenCarryStarts x y := by
  have h1 := two_mul_carry_parity_imbalance_eq x y
  have h2 := evenCarryStarts_add_oddCarryStarts x y
  have h3 := evenCarryEnds_add_oddCarryEnds x y
  omega

/-- **Exact carry-parity balance in `ℕ` (odd starts/ends)**:
`evenCarries x y + oddCarryStarts x y = oddCarries x y + oddCarryEnds x y`. -/
theorem evenCarries_add_oddCarryStarts_eq (x y : ℕ) :
    evenCarries x y + oddCarryStarts x y = oddCarries x y + oddCarryEnds x y := by
  have h1 := two_mul_carry_parity_imbalance_eq x y
  have h2 := evenCarryStarts_add_oddCarryStarts x y
  have h3 := evenCarryEnds_add_oddCarryEnds x y
  omega

/-- **Exact alternating digit-sum addition law in terms of even carry starts/ends**:
`altSum x + altSum y = altSum (x + y) + 11 * ((evenCarryStarts x y : ℤ) - evenCarryEnds x y)`. -/
theorem altSum_add_eq_carryStarts_ends (x y : ℕ) :
    altSum x + altSum y =
      altSum (x + y) + 11 * ((evenCarryStarts x y : ℤ) - (evenCarryEnds x y : ℤ)) := by
  have ha := altSum_add_eq x y
  have hb := evenCarries_add_evenCarryEnds_eq x y
  omega

/-- **Carry-parity imbalance bound**: `|(evenCarries x y : ℤ) - oddCarries x y| ≤ carryStarts x y`,
independent of all carry-run lengths. -/
theorem abs_evenCarries_sub_oddCarries_le_carryStarts (x y : ℕ) :
    |(evenCarries x y : ℤ) - (oddCarries x y : ℤ)| ≤ (carryStarts x y : ℤ) := by
  have h1 := evenCarries_add_evenCarryEnds_eq x y
  have h2 := evenCarryStarts_add_oddCarryStarts x y
  have h3 := evenCarryEnds_add_oddCarryEnds x y
  rw [abs_le]
  omega

/-- **Alternating digit-sum defect bound**:
`|altSum x + altSum y - altSum (x + y)| ≤ 11 * carryStarts x y`. -/
theorem abs_altSum_defect_le_eleven_carryStarts (x y : ℕ) :
    |altSum x + altSum y - altSum (x + y)| ≤ 11 * (carryStarts x y : ℤ) := by
  have ha := altSum_add_eq x y
  have hb := abs_evenCarries_sub_oddCarries_le_carryStarts x y
  rw [abs_le] at hb ⊢
  omega

/-- Total carries bounded by twice even carries plus carry starts. -/
theorem carries_le_two_evenCarries_add_carryStarts (x y : ℕ) :
    carries x y ≤ 2 * evenCarries x y + carryStarts x y := by
  have hsum := evenCarries_add_oddCarries_eq_carries x y
  have habs := abs_evenCarries_sub_oddCarries_le_carryStarts x y
  rw [abs_le] at habs
  omega

/-- Total carries bounded by twice odd carries plus carry starts. -/
theorem carries_le_two_oddCarries_add_carryStarts (x y : ℕ) :
    carries x y ≤ 2 * oddCarries x y + carryStarts x y := by
  have hsum := evenCarries_add_oddCarries_eq_carries x y
  have habs := abs_evenCarries_sub_oddCarries_le_carryStarts x y
  rw [abs_le] at habs
  omega

private theorem two_mul_sum_no_adj_ones {f : ℕ → ℕ}
    (hf1 : ∀ k, f k ≤ 1) (hfadj : ∀ k, f k + f (k + 1) ≤ 1) (m : ℕ) :
    2 * (∑ k ∈ Finset.range m, f k) ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp
    | 1 =>
      simp only [Finset.sum_range_one]
      have := hf1 0
      omega
    | m + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hih := ih m (by omega)
      have hadj := hfadj m
      omega

/-- **Sharp half-`min`-length carry-start bound**:
no carry can start at or above `min (D x).length (D y).length` and no two consecutive columns can
both start a carry, so `2 * carryStarts x y ≤ min (D x).length (D y).length + 1`. -/
theorem two_mul_carryStarts_le_min_len_add_one (x y : ℕ) :
    2 * carryStarts x y ≤ min (D x).length (D y).length + 1 := by
  let m := min (D x).length (D y).length
  let M := (D (x + y)).length
  have hmM : m ≤ M := le_trans (min_le_left _ _) (len_le_len_add_left_acp x y)
  let f : ℕ → ℕ := fun k => if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0
  have hcs : carryStarts x y = ∑ k ∈ Finset.range m, f k := by
    unfold carryStarts carryStartM
    symm
    apply Finset.sum_subset (Finset.range_mono hmM)
    intro k _ hk
    have hge : m ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
    have hor0 : digit x k = 0 ∨ digit y k = 0 := by
      dsimp only [m] at hge
      rcases le_total (D x).length (D y).length with hle | hle
      · rw [min_eq_left hle] at hge
        exact Or.inl (digit_eq_zero_of_D_len_le hge)
      · rw [min_eq_right hle] at hge
        exact Or.inr (digit_eq_zero_of_D_len_le hge)
    have hstep := digit_add_carryAt x y k
    have hdx_lt : digit x k < 10 := Nat.mod_lt _ (by decide)
    have hdy_lt : digit y k < 10 := Nat.mod_lt _ (by decide)
    have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
    dsimp only [f]
    split_ifs <;> omega
  rw [hcs]
  apply two_mul_sum_no_adj_ones
  · intro k; dsimp only [f]; split_ifs <;> omega
  · intro k; dsimp only [f]; split_ifs <;> omega

/-- Alternating digit-sum defect bounded strictly by half the shorter operand length. -/
theorem two_mul_abs_altSum_defect_le_min_len (x y : ℕ) :
    2 * |altSum x + altSum y - altSum (x + y)| ≤
      11 * ((min (D x).length (D y).length : ℤ) + 1) := by
  have h1 := abs_altSum_defect_le_eleven_carryStarts x y
  have h2 := two_mul_carryStarts_le_min_len_add_one x y
  omega

/-! ### Part 3: High-column carry-ripple contiguity and run-length localization -/

theorem le_maxNineRun_of_infix {l : List ℕ} {t : ℕ} (h : List.replicate t 9 <:+: l) :
    t ≤ maxNineRun l := by
  have hlen : t ≤ l.length := by
    simpa [List.length_replicate] using h.length_le
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)

private theorem digit_eq_getElem_digits_acp {z k : ℕ} (hk : k < (Nat.digits 10 z).length) :
    digit z k = (Nat.digits 10 z)[k]'hk := by
  induction k generalizing z with
  | zero =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    simp only [Nat.digits_def' (by decide : 1 < 10) hz, digit, pow_zero, Nat.div_one,
      List.getElem_cons_zero]
  | succ k ih =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    have hdef := Nat.digits_def' (by decide : 1 < 10) hz
    have hlt' : k < (Nat.digits 10 (z / 10)).length := by
      rw [hdef, List.length_cons] at hk; omega
    have hshift : digit z (k + 1) = digit (z / 10) k := by
      simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, ih hlt']
    simp only [hdef, List.getElem_cons_succ]

private theorem digit_eq_getElem_D_acp {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  have hk' : k < (Nat.digits 10 z).length := by simpa [D] using hk
  rw [digit_eq_getElem_digits_acp hk']
  unfold D
  rw [List.getElem_reverse]
  congr 1
  simp [List.length_reverse]
  omega

private theorem replicate_infix_D_of_const_digits {z m h d : ℕ}
    (hmh : m + h ≤ (D z).length)
    (hdig : ∀ j < h, digit z (m + j) = d) :
    List.replicate h d <:+: D z := by
  let L := (D z).length
  let start := L - m - h
  have hsub : ((D z).drop start).take h <:+: D z :=
    (List.take_prefix h ((D z).drop start)).isInfix.trans (List.drop_suffix start (D z)).isInfix
  have heq : ((D z).drop start).take h = List.replicate h d := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_replicate]
      omega
    · intro i hi1 _
      have hi : i < h := by
        simp only [List.length_take, List.length_drop] at hi1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
      let j := h - 1 - i
      have hj : j < h := by omega
      have hmj : m + j < (D z).length := by omega
      have hidx : (D z).length - 1 - (m + j) = start + i := by
        dsimp only [start, L, j]
        omega
      have hd := hdig j hj
      rw [digit_eq_getElem_D_acp hmj] at hd
      convert hd using 2
      exact hidx.symm
  rw [heq] at hsub
  exact hsub

private theorem mono_indicator_prefix_ones {f : ℕ → ℕ} {L : ℕ}
    (hf1 : ∀ j, f j ≤ 1) (hanti : ∀ j, f (j + 1) ≤ f j)
    {j : ℕ} (hj : j < ∑ i ∈ Finset.range L, f i) :
    f j = 1 := by
  have hsum_le : ∑ i ∈ Finset.range L, f i ≤ L := by
    calc
      ∑ i ∈ Finset.range L, f i ≤ ∑ _i ∈ Finset.range L, 1 := Finset.sum_le_sum (fun i _ => hf1 i)
      _ = L := by simp
  have hjL : j < L := lt_of_lt_of_le hj hsum_le
  by_contra hne
  have hfj0 : f j = 0 := by have := hf1 j; omega
  have hzero : ∀ i ≥ j, f i = 0 := by
    intro i hi
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction t with
    | zero => simpa using hfj0
    | succ t ih =>
      rw [show j + (t + 1) = (j + t) + 1 by omega]
      have := hanti (j + t)
      omega
  have hsplit : Finset.range L = Finset.range j ∪ Finset.Ico j L := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j L) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hsum_eq : ∑ i ∈ Finset.range L, f i = ∑ i ∈ Finset.range j, f i := by
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ i ∈ Finset.Ico j L, f i = 0 :=
      Finset.sum_eq_zero (fun i hi => hzero i (Finset.mem_Ico.mp hi).1)
    omega
  have hle_j : ∑ i ∈ Finset.range j, f i ≤ j := by
    calc
      ∑ i ∈ Finset.range j, f i ≤ ∑ _i ∈ Finset.range j, 1 := Finset.sum_le_sum (fun i _ => hf1 i)
      _ = j := by simp
  omega

private theorem highCarries_carryAt_one_of_lt (x y : ℕ) {j : ℕ} (hj : j < highCarries x y) :
    carryAt x y (min (D x).length (D y).length + j + 1) = 1 := by
  let m := min (D x).length (D y).length
  let M := (D (x + y)).length
  have hmM : m ≤ M := le_trans (min_le_left _ _) (len_le_len_add_left_acp x y)
  have hsum_eq : highCarries x y = ∑ i ∈ Finset.range (M - m), carryAt x y (m + i + 1) := by
    unfold highCarries
    have hbij : Finset.Ico m M = (Finset.range (M - m)).image (fun i => m + i) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - m, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [hsum_eq] at hj
  refine mono_indicator_prefix_ones (f := fun i => carryAt x y (m + i + 1)) (L := M - m)
    (fun i => carryAt_le_one x y _) (fun i => ?_) hj
  have hor0 : digit x (m + i + 1) = 0 ∨ digit y (m + i + 1) = 0 := by
    rcases le_total (D x).length (D y).length with hle | hle
    · exact Or.inl (digit_eq_zero_of_D_len_le (by dsimp only [m]; rw [min_eq_left hle]; omega))
    · exact Or.inr (digit_eq_zero_of_D_len_le (by dsimp only [m]; rw [min_eq_right hle]; omega))
  have hstep := digit_add_carryAt x y (m + i + 1)
  have hdx_lt : digit x (m + i + 1) < 10 := Nat.mod_lt _ (by decide)
  have hdy_lt : digit y (m + i + 1) < 10 := Nat.mod_lt _ (by decide)
  have hdz_lt : digit (x + y) (m + i + 1) < 10 := Nat.mod_lt _ (by decide)
  have hc1 := carryAt_le_one x y (m + i + 1)
  have hc2 := carryAt_le_one x y (m + i + 2)
  have hEq : m + (i + 1) + 1 = m + i + 1 + 1 := by omega
  rw [hEq]
  omega

/-- **High-column carry ripple produces a contiguous zero run in `D (x + y)`**:
unconditionally for ALL `x, y : ℕ`, `highCarries x y ≤ maxZeroRun (D (x + y))`. -/
theorem highCarries_le_maxZeroRun (x y : ℕ) :
    highCarries x y ≤ maxZeroRun (D (x + y)) := by
  let m := min (D x).length (D y).length
  let M := (D (x + y)).length
  have hmM : m ≤ M := le_trans (min_le_left _ _) (len_le_len_add_left_acp x y)
  have hh_le : highCarries x y ≤ M - m := by
    unfold highCarries
    calc
      ∑ k ∈ Finset.Ico m M, carryAt x y (k + 1)
          ≤ ∑ _k ∈ Finset.Ico m M, 1 := Finset.sum_le_sum (fun k _ => carryAt_le_one x y _)
      _ = M - m := by simp
  apply le_maxZeroRun_of_infix
  apply replicate_infix_D_of_const_digits (m := m) (by omega)
  intro j hj
  have hc1 : carryAt x y (m + j + 1) = 1 := highCarries_carryAt_one_of_lt x y hj
  have hor0 : digit x (m + j) = 0 ∨ digit y (m + j) = 0 := by
    rcases le_total (D x).length (D y).length with hle | hle
    · exact Or.inl (digit_eq_zero_of_D_len_le (by dsimp only [m]; rw [min_eq_left hle]; omega))
    · exact Or.inr (digit_eq_zero_of_D_len_le (by dsimp only [m]; rw [min_eq_right hle]; omega))
  have hstep := digit_add_carryAt x y (m + j)
  have hdx_lt : digit x (m + j) < 10 := Nat.mod_lt _ (by decide)
  have hdy_lt : digit y (m + j) < 10 := Nat.mod_lt _ (by decide)
  have hdz_lt : digit (x + y) (m + j) < 10 := Nat.mod_lt _ (by decide)
  have hc0 := carryAt_le_one x y (m + j)
  omega

private theorem highCarries_le_maxNineRun_of_len_le {x y : ℕ}
    (hlen : (D y).length ≤ (D x).length) :
    highCarries x y ≤ maxNineRun (D x) := by
  by_cases hh0 : highCarries x y = 0
  · rw [hh0]; exact Nat.zero_le _
  let m := (D y).length
  have hm_eq : min (D x).length (D y).length = m := min_eq_right hlen
  have hdig9 : ∀ j < highCarries x y, digit x (m + j) = 9 := by
    intro j hj
    have hc1 := highCarries_carryAt_one_of_lt x y hj
    rw [hm_eq] at hc1
    have hdy0 : digit y (m + j) = 0 := digit_eq_zero_of_D_len_le (by dsimp only [m]; omega)
    have hstep := digit_add_carryAt x y (m + j)
    have hdx_lt : digit x (m + j) < 10 := Nat.mod_lt _ (by decide)
    have hdz_lt : digit (x + y) (m + j) < 10 := Nat.mod_lt _ (by decide)
    have hc0 := carryAt_le_one x y (m + j)
    omega
  have hmh : m + highCarries x y ≤ (D x).length := by
    have hlast := hdig9 (highCarries x y - 1) (by omega)
    by_contra! hgt
    have h0 := digit_eq_zero_of_D_len_le (z := x) (k := m + (highCarries x y - 1)) (by omega)
    omega
  exact le_maxNineRun_of_infix (replicate_infix_D_of_const_digits (m := m) hmh hdig9)

private theorem highCarries_comm (x y : ℕ) : highCarries x y = highCarries y x := by
  unfold highCarries carryAt
  rw [Nat.add_comm y x, min_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm (x % 10 ^ (k + 1))]

/-- **High-column carry ripple requires a contiguous `9`-run in the longer operand**:
unconditionally for ALL `x, y : ℕ`,
`highCarries x y ≤ max (maxNineRun (D x)) (maxNineRun (D y))`. -/
theorem highCarries_le_max_maxNineRun (x y : ℕ) :
    highCarries x y ≤ max (maxNineRun (D x)) (maxNineRun (D y)) := by
  rcases le_total (D y).length (D x).length with hle | hle
  · exact (highCarries_le_maxNineRun_of_len_le hle).trans (le_max_left _ _)
  · rw [highCarries_comm]
    exact (highCarries_le_maxNineRun_of_len_le hle).trans (le_max_right _ _)

private theorem carries_le_min_len_add_highCarries (x y : ℕ) :
    carries x y ≤ min (D x).length (D y).length + highCarries x y := by
  let m := min (D x).length (D y).length
  let M := (D (x + y)).length
  have hmM : m ≤ M := le_trans (min_le_left _ _) (len_le_len_add_left_acp x y)
  rw [← sum_carryAt_eq_carries (lt_ten_pow_D_len (x + y))]
  have hsplit : Finset.range M = Finset.range m ∪ Finset.Ico m M := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m M) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  change ∑ k ∈ Finset.range M, carryAt x y (k + 1) ≤ m + highCarries x y
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : ∑ k ∈ Finset.range m, carryAt x y (k + 1) ≤ m := by
    calc
      ∑ k ∈ Finset.range m, carryAt x y (k + 1)
          ≤ ∑ _k ∈ Finset.range m, 1 := Finset.sum_le_sum (fun k _ => carryAt_le_one x y _)
      _ = m := by simp
  exact Nat.add_le_add_right hlow _

/-- **Universal `min`-length + `maxZeroRun (D (x + y))` carry bound**:
`carries x y ≤ min (D x).length (D y).length + maxZeroRun (D (x + y))`. -/
theorem carries_le_min_len_add_maxZeroRun (x y : ℕ) :
    carries x y ≤ min (D x).length (D y).length + maxZeroRun (D (x + y)) :=
  (carries_le_min_len_add_highCarries x y).trans (Nat.add_le_add_left (highCarries_le_maxZeroRun x y) _)

/-- **Universal `min`-length + `maxNineRun` carry bound**:
`carries x y ≤ min (D x).length (D y).length + max (maxNineRun (D x)) (maxNineRun (D y))`. -/
theorem carries_le_min_len_add_max_maxNineRun (x y : ℕ) :
    carries x y ≤ min (D x).length (D y).length + max (maxNineRun (D x)) (maxNineRun (D y)) :=
  (carries_le_min_len_add_highCarries x y).trans
    (Nat.add_le_add_left (highCarries_le_max_maxNineRun x y) _)

/-! ### Part 4: OEIS A301743 carry-ripple, `div3` alternating-sum, and `maxNineRun` bridges -/

private theorem maxZeroRun_digitStr_le_sup {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) (K : ℕ) :
    maxZeroRun (digitStr a K) ≤ (Finset.range K).sup (fun j => maxZeroRun (D (a j))) := by
  induction K with
  | zero =>
    simp [digitStr, maxZeroRun_nil]
  | succ K ih =>
    have hstep : digitStr a (K + 1) = digitStr a K ++ D (a K) := by
      unfold digitStr D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep]
    have hhead : ∀ d s, D (a K) = d :: s → d ≠ 0 := by
      intro d s hds
      obtain ⟨d', s', hd', hnz⟩ := starts (hpos K)
      rw [hds] at hd'
      exact (List.cons.inj hd').1 ▸ hnz
    refine (maxZeroRun_append_of_head_ne_zero hhead).trans (max_le ?_ ?_)
    · refine ih.trans (Finset.sup_mono (Finset.range_mono (Nat.le_succ K)))
    · exact Finset.le_sup (f := fun j => maxZeroRun (D (a j))) (Finset.mem_range.mpr (by omega))

private theorem digitStr_len_ge {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) (K : ℕ) :
    K ≤ (digitStr a K).length := by
  induction K with
  | zero => simp [digitStr]
  | succ K ih =>
    have hstep : digitStr a (K + 1) = digitStr a K ++ D (a K) := by
      unfold digitStr D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep, List.length_append]
    obtain ⟨d, s, hd, _⟩ := starts (hpos K)
    have hDpos : 1 ≤ (D (a K)).length := by rw [hd, List.length_cons]; omega
    omega

private theorem greedy_maxZeroRun_le_max_one_sup_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {K j : ℕ} (hj : j < K) :
    maxZeroRun (D (a j)) ≤ max 1 ((Finset.range K).sup (fun t => v10 (a t))) := by
  by_cases hj6 : j < 6
  · have hseed := (actual_queue ha).1.1 j (by omega)
    have h0 : maxZeroRun (D (a j)) ≤ 1 := by
      rw [hseed]
      have hdec : ∀ v, ¬ List.replicate 2 0 <:+: D v → maxZeroRun (D v) ≤ 1 := by
        intro v hno
        rw [maxZeroRun_le_iff]
        intro t ht
        by_contra! hge
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
        obtain ⟨u, w, huw⟩ := ht
        exact hno ⟨u, List.replicate r 0 ++ w, by
          rw [← huw, List.replicate_add]; simp [List.append_assoc]⟩
      interval_cases j <;> exact hdec _ (by decide)
    exact h0.trans (le_max_left _ _)
  · refine (greedy_maxZeroRun_le_sup_v10 ha j (by omega)).trans ?_
    refine (Finset.sup_mono ?_).trans (le_max_right 1 _)
    intro t ht
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)

/-- **Unconditional adjacent-sum zero-run ceiling by `sup v10` on OEIS A301743**:
for EVERY `i : ℕ`, letting `K = (digitStr (sums a) (i + 1)).length`,
`maxZeroRun (D (a i + a (i + 1))) ≤ max 1 ((Finset.range K).sup (fun t => v10 (a t)))`. -/
theorem greedy_sum_maxZeroRun_le_sup_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a) (i : ℕ) :
    maxZeroRun (D (a i + a (i + 1))) ≤
      max 1 ((Finset.range (digitStr (sums a) (i + 1)).length).sup (fun t => v10 (a t))) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let K := (digitStr (sums a) (i + 1)).length
  have hpref : digitStr (sums a) (i + 1) <+: digitStr a K := by
    rcases hv.2.2 K (i + 1) with h1 | h2
    · have hlen : K ≤ (digitStr a K).length := digitStr_len_ge hv.1 K
      have heq : digitStr a K = digitStr (sums a) (i + 1) :=
        h1.eq_of_length (le_antisymm h1.length_le hlen)
      rw [heq]
    · exact h2
  have hinf : D (a i + a (i + 1)) <:+: digitStr a K := by
    have hstep : digitStr (sums a) (i + 1) = digitStr (sums a) i ++ D (a i + a (i + 1)) := by
      unfold digitStr sums D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsuf : D (a i + a (i + 1)) <:+: digitStr (sums a) (i + 1) :=
      ⟨digitStr (sums a) i, [], by simp [hstep]⟩
    exact hsuf.trans hpref.isInfix
  refine (maxZeroRun_mono hinf).trans ((maxZeroRun_digitStr_le_sup hv.1 K).trans ?_)
  exact Finset.sup_le (fun j hj => greedy_maxZeroRun_le_max_one_sup_v10 ha (Finset.mem_range.mp hj))

/-- **Unconditional high-column carry ceiling by `sup v10` on OEIS A301743**:
every carry ripple above `min (D (a i)).length (D (a (i + 1))).length` is bounded by the
maximum `v10 (a t)` over the terms consuming `D (a i + a (i + 1))`. -/
theorem greedy_highCarries_le_sup_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a) (i : ℕ) :
    highCarries (a i) (a (i + 1)) ≤
      max 1 ((Finset.range (digitStr (sums a) (i + 1)).length).sup (fun t => v10 (a t))) :=
  (highCarries_le_maxZeroRun (a i) (a (i + 1))).trans (greedy_sum_maxZeroRun_le_sup_v10 ha i)

/-- **Bounded `v10` uniformly bounds `highCarries` and forces `carries ≤ min-len + O(1)` on A301743**. -/
theorem greedy_bounded_v10_implies_bounded_highCarries {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {B : ℕ} (hB : ∀ n, v10 (a n) ≤ B) (i : ℕ) :
    highCarries (a i) (a (i + 1)) ≤ max B 1 ∧
      carries (a i) (a (i + 1)) ≤
        min (D (a i)).length (D (a (i + 1))).length + max B 1 := by
  have hh : highCarries (a i) (a (i + 1)) ≤ max B 1 := by
    refine (greedy_highCarries_le_sup_v10 ha i).trans ?_
    have hsup : (Finset.range (digitStr (sums a) (i + 1)).length).sup (fun t => v10 (a t)) ≤ B :=
      Finset.sup_le (fun t _ => hB t)
    omega
  exact ⟨hh, (carries_le_min_len_add_highCarries (a i) (a (i + 1))).trans (Nat.add_le_add_left hh _)⟩

/-- **Eventual `3 ∣ a i` locks cumulative alternating-sum defects by queue `bad3` on A301743**:
`2 * ∑_{i < n} |altSum (a i) + altSum (a (i + 1)) - altSum (a i + a (i + 1))| ≤ 11 * (bad3 r + A * n + B)`. -/
theorem div3_sum_abs_altSum_defect_le_queue_bad3 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 3 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      2 * (∑ i ∈ Finset.range n,
          |altSum (a i) + altSum (a (i + 1)) - altSum (a i + a (i + 1))|) ≤
        11 * ((bad3 r : ℤ) + (A : ℤ) * (n : ℤ) + (B : ℤ)) := by
  obtain ⟨A, B, hcs⟩ := div3_two_mul_sum_carryStarts_le_queue_bad3 ha hdvd
  refine ⟨A, B, fun n hn r lag => ?_⟩
  have h1 : ∑ i ∈ Finset.range n,
      |altSum (a i) + altSum (a (i + 1)) - altSum (a i + a (i + 1))| ≤
      ∑ i ∈ Finset.range n, 11 * (carryStarts (a i) (a (i + 1)) : ℤ) :=
    Finset.sum_le_sum (fun i _ => abs_altSum_defect_le_eleven_carryStarts (a i) (a (i + 1)))
  rw [← Finset.mul_sum] at h1
  have h2 := hcs n hn r lag
  have h2z : 2 * (∑ i ∈ Finset.range n, (carryStarts (a i) (a (i + 1)) : ℤ)) ≤
      (bad3 r : ℤ) + (A : ℤ) * (n : ℤ) + (B : ℤ) := by
    exact_mod_cast h2
  linarith

/-- **Positive lower prefix density forces unbounded contiguous `9`-runs `maxNineRun (D (a i))`**. -/
theorem pos_density_implies_maxNineRun_unbounded {a : ℕ → ℕ}
    {c : ℕ} (hdens : ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card) :
    ∀ K N, ∃ i ≥ N, K ≤ maxNineRun (D (a i)) := by
  intro K N
  have hc : 0 < c := by
    have h0 := hdens 0
    by_contra! hc0
    have hc_eq : c = 0 := by omega
    subst hc_eq; simp at h0
  obtain ⟨i, hiN, hinf⟩ := pos_density_implies_term_infix_io hc hdens
    (w := List.replicate K 9) (by intro d hd; rw [List.mem_replicate] at hd; omega) N
  exact ⟨i, hiN, le_maxNineRun_of_infix hinf⟩

/-- **`FullGrowth` forces unbounded contiguous `9`-runs `maxNineRun (D (a i))`**. -/
theorem fullGrowth_implies_maxNineRun_unbounded {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfg : FullGrowth (Set.range a)) :
    ∀ K N, ∃ i ≥ N, K ≤ maxNineRun (D (a i)) := by
  intro K N
  obtain ⟨i, hiN, hinf⟩ := Sum301.DigitSumSigBounds.fullGrowth_implies_term_infix_io ha hfg
    (List.replicate K 9) (by intro d hd; rw [List.mem_replicate] at hd; omega) N
  exact ⟨i, hiN, le_maxNineRun_of_infix hinf⟩

end Sum301.AltSumCarryParity
