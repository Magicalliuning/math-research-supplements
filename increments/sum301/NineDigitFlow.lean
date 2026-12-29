import ZeroDigitBalance

/-!
# Exact 9-digit conservation, high-column carry localization (`highCarries ≤ nineCarryZero`),
and `min`-length + `zeroCarries` carry ceilings on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Establishes the exact arithmetic of base-10 `9`-digits and carries above the shorter operand
length `min (D x).length (D y).length`:

1. **Exact base-10 `9`-digit addition balance (`n9_eq_sum_digit`, `n9_add_nineLoss_eq`,
   `n9_add_le`, `nineCarryZero_le_zeroCarries`,
   `nineCarryZero_add_two_start_add_cont_le_nineLoss`)**:
   - Every `9`-digit of `x + y` is either inherited from a `9`-digit of `x` or `y`,
     created by a `noCarryOverlap` summing to `9`, or created by a `carryAbsorbs` (`8 + 0 + 1 = 9`).
   - Defining the nonnegative columnwise `9`-digit loss `nineLoss x y`:
     `n9 (x + y) + nineLoss x y = n9 x + n9 y + nineFromNoCarryOverlap x y + nineFromCarryAbsorb x y`.
   - Every `9 + 0 + 1 = 10` carry (`nineCarryZero`) consumes `1` nine-digit, every `9 + 9 + 0 = 18`
     (`nineNineStart`) consumes `2`, and every `9 + 9 + 1 = 19` (`nineNineCont`) consumes `1`,
     giving `nineCarryZero x y + 2 * nineNineStart x y + nineNineCont x y ≤ nineLoss x y`.

2. **Exact high-column carry localization (`highCarries_le_nineCarryZero`,
   `highCarries_le_zeroCarries`, `highCarries_le_n9_add`,
   `carries_le_min_len_add_nineCarryZero`, `carries_le_min_len_add_zeroCarries`)**:
   - Every carry at a column `k ≥ min (D x).length (D y).length` MUST have one operand digit `0`,
     forcing the other digit to be `9`, incoming carry `1`, and sum digit `0` (`nineCarryZero`).
   - Hence unconditionally for ALL `x, y : ℕ`:
     * `highCarries x y ≤ nineCarryZero x y ≤ zeroCarries x y`,
     * `highCarries x y ≤ n9 x + n9 y`,
     * `carries x y ≤ min (D x).length (D y).length + nineCarryZero x y`,
     * `carries x y ≤ min (D x).length (D y).length + zeroCarries x y`.

3. **Exact `9`-digit queue conservation and regime collapses on OEIS A301743
   (`n9_queue_conservation`, `exact_n9_balance_law`,
   `greedy_sum_carries_add_queue_nz_le_min_len_add_sum_nz`,
   `div7_highCarries_le`, `div9_n9_balance_ceiling`)**:
   - `n9 r + ∑_{i < n} nineLoss = (∑_{i ∈ Ico 1 n} n9 (a i)) + ∑_{i < n} (nineFromNoCarryOverlap + nineFromCarryAbsorb)`.
   - Unconditionally, `nz r + ∑_{i < n} carries (a i) (a (i+1)) ≤ ∑_{i < n} min (D (a i)).length (D (a (i+1))).length + ∑_{i ∈ Ico 1 n} nz (a i)`.
   - Under eventual `7 ∣ a i`, `highCarries (a i) (a (i+1)) ≤ 2 * (L + 1)` (constant cap on carries past the shorter term length).
   - Under eventual `9 ∣ a i`, `n9 r + ∑_{i < n} nineLoss (a i) (a (i+1)) ≤ (∑_{i ∈ Ico 1 n} n9 (a i)) + A * n + B`.
-/

namespace Sum301.NineDigitFlow
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ModObstructions Sum301.Transport
open Sum301.ZeroCarries Sum301.ExactFlow Sum301.StuckTransfer Sum301.Div7Collapse
open Sum301.Div9AndDualStuck Sum301.ZeroDigitBalance
open scoped Classical

/-! ### Part 1: Exact `9`-digit counting and base-10 addition balance -/

/-- Number of `9` digits in a digit list. -/
def n9List (l : List ℕ) : ℕ := (l.filter (fun d => decide (d = 9))).length

/-- Number of base-10 `9` digits of `z`. -/
def n9 (z : ℕ) : ℕ := n9List (D z)

private theorem n9List_append (l1 l2 : List ℕ) : n9List (l1 ++ l2) = n9List l1 + n9List l2 := by
  unfold n9List
  rw [List.filter_append, List.length_append]

private theorem n9List_reverse (l : List ℕ) : n9List l.reverse = n9List l := by
  unfold n9List
  rw [List.filter_reverse, List.length_reverse]

private theorem n9List_digitStr (g : ℕ → ℕ) (n : ℕ) :
    n9List (digitStr g n) = ∑ i ∈ Finset.range n, n9 (g i) := by
  induction n with
  | zero => simp [digitStr, n9List]
  | succ n ih =>
    have hstep : digitStr g (n + 1) = digitStr g n ++ D (g n) := by
      unfold digitStr D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep, n9List_append, ih, Finset.sum_range_succ, n9]

private theorem digit_eq_getD_digits_n9 (z k : ℕ) :
    digit z k = (Nat.digits 10 z).getD k 0 := by
  induction k generalizing z with
  | zero =>
    by_cases hz : z = 0
    · subst hz; simp [digit]
    · have hcons := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hz)
      rw [hcons]; simp [digit]
  | succ k ih =>
    by_cases hz : z = 0
    · subst hz; simp [digit]
    · have hcons := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hz)
      have hdig : digit z (k + 1) = digit (z / 10) k := by
        unfold digit; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hdig, ih (z / 10), hcons]; simp

private theorem n9List_eq_sum_getD (l : List ℕ) :
    n9List l = ∑ i ∈ Finset.range l.length, if l.getD i 0 = 9 then 1 else 0 := by
  induction l with
  | nil => simp [n9List]
  | cons d t ih =>
    unfold n9List at ih ⊢
    rw [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← ih]
    by_cases hd : d = 9
    · rw [if_pos (by simpa using hd), if_pos hd, List.length_cons]
    · rw [if_neg (by simpa using hd), if_neg hd]
      omega

/-- Exact column-sum formula for `n9 z`. -/
theorem n9_eq_sum_digit (z : ℕ) :
    n9 z = ∑ k ∈ Finset.range (D z).length, if digit z k = 9 then 1 else 0 := by
  have h1 : n9 z = n9List (Nat.digits 10 z) := by
    unfold n9 D; exact n9List_reverse _
  rw [h1, n9List_eq_sum_getD]
  have hlen : (Nat.digits 10 z).length = (D z).length := by simp [D]
  rw [hlen]
  apply Finset.sum_congr rfl
  intro k _
  rw [digit_eq_getD_digits_n9]

private theorem digit_eq_zero_of_len_le_n9 {z k : ℕ} (hk : (D z).length ≤ k) :
    digit z k = 0 := by
  have hdig : (Nat.digits 10 z).length ≤ k := by simpa [D] using hk
  have hlt : z < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp hdig
  unfold digit
  rw [Nat.div_eq_of_lt hlt]

private theorem len_le_len_add_left_n9 (x y : ℕ) : (D x).length ≤ (D (x + y)).length := by
  by_cases hx : x = 0
  · subst hx; simp [D]
  · have hlt : x + y < 10 ^ (D (x + y)).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
    have hle : x < 10 ^ (D (x + y)).length := lt_of_le_of_lt (Nat.le_add_right x y) hlt
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hle

private theorem n9_eq_sum_range_of_le {z M : ℕ} (hM : (D z).length ≤ M) :
    n9 z = ∑ k ∈ Finset.range M, if digit z k = 9 then 1 else 0 := by
  rw [n9_eq_sum_digit]
  have hsplit : Finset.range M = Finset.range (D z).length ∪ Finset.Ico (D z).length M := by
    ext k; simp; omega
  have hdisj : Disjoint (Finset.range (D z).length) (Finset.Ico (D z).length M) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ k ∈ Finset.Ico (D z).length M, (if digit z k = 9 then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h0 := digit_eq_zero_of_len_le_n9 (Finset.mem_Ico.mp hk).1
    simp [h0]
  omega

/-- Columns creating a `9` via no-carry overlap (`dx ≥ 1, dy ≥ 1, dx + dy + c_in = 9`). -/
def nineFromNoCarryOverlap (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if digit (x + y) k = 9 ∧ digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y (k + 1) = 0 then 1 else 0

/-- Columns creating a `9` via carry absorption (`8 + 0 + 1 = 9` or `0 + 8 + 1 = 9`). -/
def nineFromCarryAbsorb (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if digit (x + y) k = 9 ∧ carryAt x y k = 1 ∧ (digit x k = 0 ∨ digit y k = 0) ∧
      carryAt x y (k + 1) = 0 then 1 else 0

/-- Columnwise `9`-digit loss in `x + y`. -/
def nineLoss (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    ((if digit x k = 9 then 1 else 0) +
     (if digit y k = 9 then 1 else 0) +
     (if digit (x + y) k = 9 ∧ digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y (k + 1) = 0 then 1 else 0) +
     (if digit (x + y) k = 9 ∧ carryAt x y k = 1 ∧ (digit x k = 0 ∨ digit y k = 0) ∧
        carryAt x y (k + 1) = 0 then 1 else 0) -
     (if digit (x + y) k = 9 then 1 else 0))

/-- Columns where a carry ripples through a single `9` (`9 + 0 + 1 = 10` or `0 + 9 + 1 = 10`). -/
def nineCarryZero (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if ((digit x k = 9 ∧ digit y k = 0) ∨ (digit x k = 0 ∧ digit y k = 9)) ∧
      carryAt x y k = 1 then 1 else 0

/-- Columns with `9 + 9 + 0 = 18` (destroying two `9`s to start a carry). -/
def nineNineStart (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if digit x k = 9 ∧ digit y k = 9 ∧ carryAt x y k = 0 then 1 else 0

/-- Columns with `9 + 9 + 1 = 19` (merging two `9`s into one `9` while continuing a carry). -/
def nineNineCont (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    if digit x k = 9 ∧ digit y k = 9 ∧ carryAt x y k = 1 then 1 else 0

/-- Carries occurring at or above `min (D x).length (D y).length`. -/
def highCarries (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico (min (D x).length (D y).length) (D (x + y)).length, carryAt x y (k + 1)

private theorem n9_col_le (x y k : ℕ) :
    (if digit (x + y) k = 9 then 1 else 0) ≤
    (if digit x k = 9 then 1 else 0) +
    (if digit y k = 9 then 1 else 0) +
    (if digit (x + y) k = 9 ∧ digit x k ≠ 0 ∧ digit y k ≠ 0 ∧ carryAt x y (k + 1) = 0 then 1 else 0) +
    (if digit (x + y) k = 9 ∧ carryAt x y k = 1 ∧ (digit x k = 0 ∨ digit y k = 0) ∧
      carryAt x y (k + 1) = 0 then 1 else 0) := by
  have hstep := digit_add_carryAt x y k
  have hdx_lt : digit x k < 10 := Nat.mod_lt _ (by decide)
  have hdy_lt : digit y k < 10 := Nat.mod_lt _ (by decide)
  have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
  have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-- **Exact universal base-10 `9`-digit addition balance**:
`n9 (x + y) + nineLoss x y = n9 x + n9 y + nineFromNoCarryOverlap x y + nineFromCarryAbsorb x y`. -/
theorem n9_add_nineLoss_eq (x y : ℕ) :
    n9 (x + y) + nineLoss x y =
      n9 x + n9 y + nineFromNoCarryOverlap x y + nineFromCarryAbsorb x y := by
  have hxle : (D x).length ≤ (D (x + y)).length := len_le_len_add_left_n9 x y
  have hyle : (D y).length ≤ (D (x + y)).length := by
    rw [Nat.add_comm]; exact len_le_len_add_left_n9 y x
  rw [n9_eq_sum_digit (x + y), n9_eq_sum_range_of_le hxle, n9_eq_sum_range_of_le hyle]
  unfold nineLoss nineFromNoCarryOverlap nineFromCarryAbsorb
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hcol := n9_col_le x y k
  omega

/-- Every `nineFromNoCarryOverlap` is a `noCarryOverlap`, and every `nineFromCarryAbsorb` is
a `carryAbsorbs`. -/
theorem nineFrom_le_channels (x y : ℕ) :
    nineFromNoCarryOverlap x y ≤ noCarryOverlap x y ∧
    nineFromCarryAbsorb x y ≤ carryAbsorbs x y := by
  constructor
  · unfold nineFromNoCarryOverlap noCarryOverlap noCarryOverlapM
    apply Finset.sum_le_sum
    intro k _
    split_ifs <;> omega
  · unfold nineFromCarryAbsorb carryAbsorbs carryAbsorbM
    apply Finset.sum_le_sum
    intro k _
    have hstep := digit_add_carryAt x y k
    have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
    split_ifs <;> omega

/-- Universal `9`-digit creation bound:
`n9 (x + y) ≤ n9 x + n9 y + noCarryOverlap x y + carryAbsorbs x y`. -/
theorem n9_add_le (x y : ℕ) :
    n9 (x + y) ≤ n9 x + n9 y + noCarryOverlap x y + carryAbsorbs x y := by
  have heq := n9_add_nineLoss_eq x y
  have hch := nineFrom_le_channels x y
  omega

/-- Every `nineCarryZero` (`9 + 0 + 1 = 10` or `0 + 9 + 1 = 10`) is a `zeroCarry`. -/
theorem nineCarryZero_le_zeroCarries (x y : ℕ) :
    nineCarryZero x y ≤ zeroCarries x y := by
  unfold nineCarryZero zeroCarries zc
  apply Finset.sum_le_sum
  intro k _
  have hstep := digit_add_carryAt x y k
  have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-- Explicit three-channel lower bound on `nineLoss`:
`nineCarryZero x y + 2 * nineNineStart x y + nineNineCont x y ≤ nineLoss x y`. -/
theorem nineCarryZero_add_two_start_add_cont_le_nineLoss (x y : ℕ) :
    nineCarryZero x y + 2 * nineNineStart x y + nineNineCont x y ≤ nineLoss x y := by
  unfold nineCarryZero nineNineStart nineNineCont nineLoss
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hstep := digit_add_carryAt x y k
  have hdx_lt : digit x k < 10 := Nat.mod_lt _ (by decide)
  have hdy_lt : digit y k < 10 := Nat.mod_lt _ (by decide)
  have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
  have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-! ### Part 2: Exact high-column carry localization above `min (D x).length (D y).length` -/

/-- **High-column carries are exclusively `nineCarryZero` ripples**:
for ALL `x, y : ℕ`, `highCarries x y ≤ nineCarryZero x y`. -/
theorem highCarries_le_nineCarryZero (x y : ℕ) :
    highCarries x y ≤ nineCarryZero x y := by
  unfold highCarries nineCarryZero
  have hsub : Finset.Ico (min (D x).length (D y).length) (D (x + y)).length ⊆
      Finset.range (D (x + y)).length := fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  refine (Finset.sum_le_sum (fun k hk => ?_)).trans (Finset.sum_le_sum_of_subset hsub)
  have hk_ge : min (D x).length (D y).length ≤ k := (Finset.mem_Ico.mp hk).1
  have hor0 : digit x k = 0 ∨ digit y k = 0 := by
    rcases le_total (D x).length (D y).length with hle | hle
    · rw [min_eq_left hle] at hk_ge
      exact Or.inl (digit_eq_zero_of_len_le_n9 hk_ge)
    · rw [min_eq_right hle] at hk_ge
      exact Or.inr (digit_eq_zero_of_len_le_n9 hk_ge)
  have hstep := digit_add_carryAt x y k
  have hdx_lt : digit x k < 10 := Nat.mod_lt _ (by decide)
  have hdy_lt : digit y k < 10 := Nat.mod_lt _ (by decide)
  have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
  have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-- High-column carries are bounded by `zeroCarries`: `highCarries x y ≤ zeroCarries x y`. -/
theorem highCarries_le_zeroCarries (x y : ℕ) :
    highCarries x y ≤ zeroCarries x y :=
  (highCarries_le_nineCarryZero x y).trans (nineCarryZero_le_zeroCarries x y)

/-- High-column carries are bounded by total `9`-digits: `highCarries x y ≤ n9 x + n9 y`. -/
theorem highCarries_le_n9_add (x y : ℕ) :
    highCarries x y ≤ n9 x + n9 y := by
  have h1 := highCarries_le_nineCarryZero x y
  have h2 : nineCarryZero x y ≤ n9 x + n9 y := by
    have hxle : (D x).length ≤ (D (x + y)).length := len_le_len_add_left_n9 x y
    have hyle : (D y).length ≤ (D (x + y)).length := by
      rw [Nat.add_comm]; exact len_le_len_add_left_n9 y x
    rw [n9_eq_sum_range_of_le hxle, n9_eq_sum_range_of_le hyle]
    unfold nineCarryZero
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    split_ifs <;> omega
  exact h1.trans h2

/-- **Universal `min`-length + `nineCarryZero` carry bound**:
for ALL `x, y : ℕ`, `carries x y ≤ min (D x).length (D y).length + nineCarryZero x y`. -/
theorem carries_le_min_len_add_nineCarryZero (x y : ℕ) :
    carries x y ≤ min (D x).length (D y).length + nineCarryZero x y := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  rw [← sum_carryAt_eq_carries hxy_lt]
  have hmin_le : min (D x).length (D y).length ≤ M :=
    (min_le_left _ _).trans (len_le_len_add_left_n9 x y)
  have hsplit : Finset.range M =
      Finset.range (min (D x).length (D y).length) ∪
      Finset.Ico (min (D x).length (D y).length) M := by
    ext k; simp; omega
  have hdisj : Disjoint (Finset.range (min (D x).length (D y).length))
      (Finset.Ico (min (D x).length (D y).length) M) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : ∑ k ∈ Finset.range (min (D x).length (D y).length), carryAt x y (k + 1) ≤
      min (D x).length (D y).length := by
    calc
      ∑ k ∈ Finset.range (min (D x).length (D y).length), carryAt x y (k + 1)
          ≤ ∑ _k ∈ Finset.range (min (D x).length (D y).length), 1 :=
            Finset.sum_le_sum (fun k _ => carryAt_le_one x y (k + 1))
      _ = min (D x).length (D y).length := by simp
  have hhi : ∑ k ∈ Finset.Ico (min (D x).length (D y).length) M, carryAt x y (k + 1) ≤
      nineCarryZero x y := highCarries_le_nineCarryZero x y
  omega

/-- **Universal `min`-length + `zeroCarries` carry bound**:
for ALL `x, y : ℕ`, `carries x y ≤ min (D x).length (D y).length + zeroCarries x y`. -/
theorem carries_le_min_len_add_zeroCarries (x y : ℕ) :
    carries x y ≤ min (D x).length (D y).length + zeroCarries x y :=
  (carries_le_min_len_add_nineCarryZero x y).trans
    (Nat.add_le_add_left (nineCarryZero_le_zeroCarries x y) _)

/-! ### Part 3: Exact `9`-digit queue conservation and regime collapses on OEIS A301743 -/

/-- Exact `n9` queue conservation on OEIS A301743:
`n9 r + ∑ i ∈ Finset.range (n + 1), n9 (a i) = ∑ i ∈ Finset.range n, n9 (a i + a (i + 1))`. -/
theorem n9_queue_conservation {a : ℕ → ℕ} {n r : ℕ} (lag : Lag a (n + 1) r) :
    n9 r + ∑ i ∈ Finset.range (n + 1), n9 (a i) =
      ∑ i ∈ Finset.range n, n9 (a i + a (i + 1)) := by
  unfold Lag at lag
  have h1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [h1] at lag
  have hlen := congrArg n9List lag
  rw [n9List_append, n9List_digitStr, n9List_digitStr] at hlen
  change n9List (D r) + ∑ i ∈ Finset.range (n + 1), n9 (a i) = _
  unfold sums at hlen
  omega

private theorem sum_adj_eq_range_add_ico_n9 (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (f i + f (i + 1)) =
      (∑ i ∈ Finset.range (n + 1), f i) + ∑ i ∈ Finset.Ico 1 n, f i := by
  induction n, hn using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k + 1),
      Finset.sum_Ico_succ_top hk]
    ring

/-- **Exact unconditional `9`-digit queue balance law on OEIS A301743**:
`n9 r + ∑_{i < n} nineLoss (a i) (a (i+1)) = (∑_{i ∈ Ico 1 n} n9 (a i)) + ∑_{i < n} (nineFromNoCarryOverlap + nineFromCarryAbsorb)(a i, a (i+1))`. -/
theorem exact_n9_balance_law {a : ℕ → ℕ} {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    n9 r + ∑ i ∈ Finset.range n, nineLoss (a i) (a (i + 1)) =
      (∑ i ∈ Finset.Ico 1 n, n9 (a i)) +
        ∑ i ∈ Finset.range n,
          (nineFromNoCarryOverlap (a i) (a (i + 1)) + nineFromCarryAbsorb (a i) (a (i + 1))) := by
  have hcons := n9_queue_conservation lag
  have hsum : ∑ i ∈ Finset.range n, (n9 (a i + a (i + 1)) + nineLoss (a i) (a (i + 1))) =
      ∑ i ∈ Finset.range n,
        ((n9 (a i) + n9 (a (i + 1))) +
          (nineFromNoCarryOverlap (a i) (a (i + 1)) + nineFromCarryAbsorb (a i) (a (i + 1)))) :=
    Finset.sum_congr rfl (fun i _ => by
      have h := n9_add_nineLoss_eq (a i) (a (i + 1))
      omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hadj := sum_adj_eq_range_add_ico_n9 (fun i => n9 (a i)) (by omega : 1 ≤ n)
  omega

/-- **Unconditional cumulative carry + queue-`nz` ceiling from adjacent `min`-lengths**:
`nz r + ∑_{i < n} carries (a i) (a (i+1)) ≤ ∑_{i < n} min (D (a i)).length (D (a (i+1))).length + ∑_{i ∈ Ico 1 n} nz (a i)`. -/
theorem greedy_sum_carries_add_queue_nz_le_min_len_add_sum_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    nz r + ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤
      (∑ i ∈ Finset.range n, min (D (a i)).length (D (a (i + 1))).length) +
        ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
  have hcar : ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤
      (∑ i ∈ Finset.range n, min (D (a i)).length (D (a (i + 1))).length) +
        ∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => carries_le_min_len_add_zeroCarries (a i) (a (i + 1)))
  have hzc_le : ∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1)) ≤
      ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) :=
    Finset.sum_le_sum (fun i _ => zeroCarries_le_nzDeficit (a i) (a (i + 1)))
  have hcons := queue_nz_conservation ha hn lag
  omega

/-- **Constant high-carry cap under eventual `7 ∣ a i`**:
at most `2 * (L + 1)` carries can ever propagate above `min (D (a i)).length (D (a (i+1))).length`. -/
theorem div7_highCarries_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, highCarries (a i) (a (i + 1)) ≤ 2 * (L + 1) := by
  intro S L i hi
  exact (highCarries_le_zeroCarries (a i) (a (i + 1))).trans (div7_zeroCarries_le ha hdvd i hi)

/-- **Eventual `9 ∣ a i` `9`-digit balance ceiling**:
under eventual `9 ∣ a i`, `n9 r + ∑_{i < n} nineLoss (a i) (a (i+1)) ≤ (∑_{i ∈ Ico 1 n} n9 (a i)) + A * n + B`. -/
theorem div9_n9_balance_ceiling {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 9 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      n9 r + ∑ i ∈ Finset.range n, nineLoss (a i) (a (i + 1)) ≤
        (∑ i ∈ Finset.Ico 1 n, n9 (a i)) + A * n + B := by
  obtain ⟨A, B, hlin⟩ := div9_linear_noCarryOverlap_and_carryAbsorbs ha hdvd
  refine ⟨A, B, fun n hn r lag => ?_⟩
  have hbal := exact_n9_balance_law hn lag
  have hch : ∑ i ∈ Finset.range n,
      (nineFromNoCarryOverlap (a i) (a (i + 1)) + nineFromCarryAbsorb (a i) (a (i + 1))) ≤
      ∑ i ∈ Finset.range n,
        (noCarryOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) := by
    apply Finset.sum_le_sum
    intro i _
    have h := nineFrom_le_channels (a i) (a (i + 1))
    omega
  have hbd := hlin n
  omega

end Sum301.NineDigitFlow
