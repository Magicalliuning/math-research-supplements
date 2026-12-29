import Div9AndDualStuck

/-!
# Exact zero-digit conservation, universal decimal-length deficit decomposition,
and two-moment `FullGrowth` / word-recurrence laws on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Establishes three unifying conservation and growth pillars:

1. **Exact base-10 zero-digit and decimal-length deficit decomposition
   (`z0_add_nz_eq_len`, `z0_eq_sum_digit`, `z0_add_zeroLoss_eq`,
   `len_add_exact_deficit`, `min_v10_le_zeroLoss`,
   `sharedZeroNoCarry_add_two_freeDeaths_le_zeroLoss`)**:
   - Defining `z0 z := ((D z).filter (· == 0)).length`, every `z : ℕ` satisfies
     `z0 z + nz z = (D z).length`.
   - For ALL `x, y : ℕ` (including `0`), defining the nonnegative columnwise zero-digit
     loss `zeroLoss x y`:
     `z0 (x + y) + zeroLoss x y = z0 x + z0 y + zeroCarries x y`.
   - Adding `ExactFlow.nz_four_term_exact` cancels `zeroCarries x y` identically, yielding
     the **exact universal length-deficit decomposition of base-10 addition**:
     `(D (x + y)).length + zeroLoss x y + noCarryOverlap x y + carryContinueOverlap x y + carryAbsorbs x y = (D x).length + (D y).length`.
   - Moreover, `min (v10 x) (v10 y) ≤ zeroLoss x y` (for `x, y > 0`), and
     `sharedZeroNoCarry x y + 2 * sharedZeroFreeDeath x y ≤ zeroLoss x y`.

2. **Exact OEIS A301743 zero-digit and total-length queue conservation
   (`z0_queue_conservation`, `exact_z0_balance_law`, `exact_len_balance_law`,
   `queue_len_add_min_v10_le_sum_len`, `div7_z0_balance_ceiling`,
   `div9_len_balance_collapse`)**:
   - For every `n ≥ 11` with `Lag a (n + 1) r`:
     * `z0 r + ∑_{i < n} zeroLoss (a i) (a (i+1)) = (∑_{i ∈ Ico 1 n} z0 (a i)) + ∑_{i < n} zeroCarries (a i) (a (i+1))`
     * `(D r).length + ∑_{i < n} (zeroLoss + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1)) = ∑_{i ∈ Ico 1 n} (D (a i)).length`
     * `(D r).length + ∑_{i < n} min (v10 (a i)) (v10 (a (i+1))) ≤ ∑_{i ∈ Ico 1 n} (D (a i)).length`.
   - Under eventual `7 ∣ a i`, `z0 r + ∑_{i < n} zeroLoss ≤ ∑_{i ∈ Ico 1 n} z0 (a i) + A * n + B`.
   - Under eventual `9 ∣ a i`, `∑_{i ∈ Ico 1 n} (D (a i)).length ≤ (D r).length + ∑_{i < n} (zeroLoss + carryContinueOverlap) + A * n + B`.

3. **Two-moment `FullGrowth`, term-level word recurrence, and Chebyshev-Markov high-`v10` sparsity
   (`two_moment_implies_fullGrowth`, `two_moment_implies_term_infix_io`,
   `two_moment_implies_raw_disjunctive`, `v10_second_moment_implies_rare_high_v10`)**:
   - Any injective positive sequence `a` satisfying the two scale-free moment bounds
     `∑_{i < M} sigPart (a i) ≤ C1 * M^2` and `∑_{i < M} v10 (a i) ≤ C2 * M` satisfies
     `FullGrowth (Set.range a)`, and on OEIS A301743 immediately forces infinite term-level
     occurrence of every finite decimal word `w` and raw-stream disjunctivity.
   - A linear second moment `∑_{i < M} (v10 (a i))^2 ≤ C * M` (with ANY constant `C`)
     forces `(V.filter (fun x => 10^(Q/R) ∣ x)).card ≤ Q * R` for all sufficiently large `k`.
-/

namespace Sum301.ZeroDigitBalance
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ModObstructions Sum301.Transport
open Sum301.ZeroCarries Sum301.ExactFlow Sum301.StuckTransfer Sum301.Div7Collapse
open Sum301.Div9AndDualStuck Sum301.DigitSumSigBounds
open scoped Classical

/-! ### Part 1: Exact zero-digit count and universal length-deficit decomposition -/

/-- Number of `0` digits in a digit list. -/
def z0List (l : List ℕ) : ℕ := (l.filter (fun d => decide (d = 0))).length

/-- Number of base-10 `0` digits of `z`. -/
def z0 (z : ℕ) : ℕ := z0List (D z)

private theorem z0List_append (l1 l2 : List ℕ) : z0List (l1 ++ l2) = z0List l1 + z0List l2 := by
  unfold z0List
  rw [List.filter_append, List.length_append]

private theorem z0List_reverse (l : List ℕ) : z0List l.reverse = z0List l := by
  unfold z0List
  rw [List.filter_reverse, List.length_reverse]

private theorem z0List_digitStr (g : ℕ → ℕ) (n : ℕ) :
    z0List (digitStr g n) = ∑ i ∈ Finset.range n, z0 (g i) := by
  induction n with
  | zero => simp [digitStr, z0List]
  | succ n ih =>
    have hstep : digitStr g (n + 1) = digitStr g n ++ D (g n) := by
      unfold digitStr D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep, z0List_append, ih, Finset.sum_range_succ, z0]

private theorem z0List_add_nzList (l : List ℕ) :
    z0List l + (l.filter (· ≠ 0)).length = l.length := by
  induction l with
  | nil => simp [z0List]
  | cons d t ih =>
    unfold z0List at ih ⊢
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    by_cases hd : d = 0
    · rw [if_pos (by simpa using hd), if_neg (by simpa using hd), List.length_cons]
      omega
    · rw [if_neg (by simpa using hd), if_pos (by simpa using hd), List.length_cons]
      omega

/-- Exact decimal-length partition into zero digits and nonzero digits:
`z0 z + nz z = (D z).length`. -/
theorem z0_add_nz_eq_len (z : ℕ) : z0 z + nz z = (D z).length := by
  unfold z0
  rw [nz_eq_D]
  exact z0List_add_nzList (D z)

private theorem digit_eq_getD_digits_z0 (z k : ℕ) :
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

private theorem z0List_eq_sum_getD (l : List ℕ) :
    z0List l = ∑ i ∈ Finset.range l.length, if l.getD i 0 = 0 then 1 else 0 := by
  induction l with
  | nil => simp [z0List]
  | cons d t ih =>
    unfold z0List at ih ⊢
    rw [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← ih]
    by_cases hd : d = 0
    · rw [if_pos (by simpa using hd), if_pos hd, List.length_cons]
    · rw [if_neg (by simpa using hd), if_neg hd]
      omega

/-- Exact column-sum formula for `z0 z`. -/
theorem z0_eq_sum_digit (z : ℕ) :
    z0 z = ∑ k ∈ Finset.range (D z).length, if digit z k = 0 then 1 else 0 := by
  have h1 : z0 z = z0List (Nat.digits 10 z) := by
    unfold z0 D; exact z0List_reverse _
  rw [h1, z0List_eq_sum_getD]
  have hlen : (Nat.digits 10 z).length = (D z).length := by simp [D]
  rw [hlen]
  apply Finset.sum_congr rfl
  intro k _
  rw [digit_eq_getD_digits_z0]

private theorem len_le_len_add_left (x y : ℕ) : (D x).length ≤ (D (x + y)).length := by
  by_cases hx : x = 0
  · subst hx; simp [D]
  · have hlt : x + y < 10 ^ (D (x + y)).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
    have hle : x < 10 ^ (D (x + y)).length := lt_of_le_of_lt (Nat.le_add_right x y) hlt
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hle

private theorem z0_eq_sum_range_of_le {z M : ℕ} (hM : (D z).length ≤ M) :
    z0 z = ∑ k ∈ Finset.range M, if k < (D z).length ∧ digit z k = 0 then 1 else 0 := by
  rw [z0_eq_sum_digit]
  have hsplit : Finset.range M = Finset.range (D z).length ∪ Finset.Ico (D z).length M := by
    ext k; simp; omega
  have hdisj : Disjoint (Finset.range (D z).length) (Finset.Ico (D z).length M) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ k ∈ Finset.range (D z).length, (if k < (D z).length ∧ digit z k = 0 then 1 else 0) =
      ∑ k ∈ Finset.range (D z).length, if digit z k = 0 then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk_lt : k < (D z).length := Finset.mem_range.mp hk
    simp [hk_lt]
  have h2 : ∑ k ∈ Finset.Ico (D z).length M,
      (if k < (D z).length ∧ digit z k = 0 then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hge : (D z).length ≤ k := (Finset.mem_Ico.mp hk).1
    have hnot : ¬ (k < (D z).length ∧ digit z k = 0) := by omega
    rw [if_neg hnot]
  omega

/-- Columnwise zero-digit loss in base-10 addition `x + y`. -/
def zeroLoss (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D (x + y)).length,
    ((if k < (D x).length ∧ digit x k = 0 then 1 else 0) +
     (if k < (D y).length ∧ digit y k = 0 then 1 else 0) +
     (if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) -
     (if digit (x + y) k = 0 then 1 else 0))

/-- Positions `k < min (D x).length (D y).length` where both digits are `0` and no carry arrives. -/
def sharedZeroNoCarry (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min (D x).length (D y).length),
    if digit x k = 0 ∧ digit y k = 0 ∧ carryAt x y k = 0 then 1 else 0

/-- Positions `k < min (D x).length (D y).length` where both digits are `0` and an incoming carry dies. -/
def sharedZeroFreeDeath (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min (D x).length (D y).length),
    if digit x k = 0 ∧ digit y k = 0 ∧ carryAt x y k = 1 then 1 else 0

private theorem z0_col_le (x y k : ℕ) (hk : k < (D (x + y)).length) :
    (if digit (x + y) k = 0 then 1 else 0) ≤
    (if k < (D x).length ∧ digit x k = 0 then 1 else 0) +
    (if k < (D y).length ∧ digit y k = 0 then 1 else 0) +
    (if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) := by
  by_cases hdz : digit (x + y) k = 0
  · rw [if_pos hdz]
    by_cases hc1 : carryAt x y (k + 1) = 1
    · have h3 : (if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) = 1 :=
        if_pos ⟨hdz, hc1⟩
      omega
    · have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
      have hc1_0 : carryAt x y (k + 1) = 0 := by omega
      have hstep := digit_add_carryAt x y k
      have hdx0 : digit x k = 0 := by omega
      have hdy0 : digit y k = 0 := by omega
      have hc0 : carryAt x y k = 0 := by omega
      have hor : k < (D x).length ∨ k < (D y).length := by
        by_contra hboth
        push Not at hboth
        have hxlt : x < 10 ^ k :=
          (Nat.digits_length_le_iff (by decide : 1 < 10) x).mp (by simpa [D] using hboth.1)
        have hylt : y < 10 ^ k :=
          (Nat.digits_length_le_iff (by decide : 1 < 10) y).mp (by simpa [D] using hboth.2)
        have hc_eq : carryAt x y k = (x + y) / 10 ^ k := by
          unfold carryAt
          rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt]
        have hdiv0 : (x + y) / 10 ^ k = 0 := by omega
        have hxylt : x + y < 10 ^ k := by
          by_contra! hge
          have h1 : 1 ≤ (x + y) / 10 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          omega
        have hlen_le : (D (x + y)).length ≤ k := by
          simpa only [D, List.length_reverse] using
            (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mpr hxylt
        omega
      rcases hor with hx | hy
      · have h1 : (if k < (D x).length ∧ digit x k = 0 then 1 else 0) = 1 := if_pos ⟨hx, hdx0⟩
        omega
      · have h2 : (if k < (D y).length ∧ digit y k = 0 then 1 else 0) = 1 := if_pos ⟨hy, hdy0⟩
        omega
  · rw [if_neg hdz]; omega

/-- **Exact universal base-10 zero-digit addition balance**:
for ALL `x, y : ℕ`, `z0 (x + y) + zeroLoss x y = z0 x + z0 y + zeroCarries x y`. -/
theorem z0_add_zeroLoss_eq (x y : ℕ) :
    z0 (x + y) + zeroLoss x y = z0 x + z0 y + zeroCarries x y := by
  have hxle : (D x).length ≤ (D (x + y)).length := len_le_len_add_left x y
  have hyle : (D y).length ≤ (D (x + y)).length := by
    rw [Nat.add_comm]; exact len_le_len_add_left y x
  rw [z0_eq_sum_digit (x + y), z0_eq_sum_range_of_le hxle, z0_eq_sum_range_of_le hyle]
  unfold zeroLoss zeroCarries zc
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hcol := z0_col_le x y k (Finset.mem_range.mp hk)
  omega

/-- **Exact universal decimal-length deficit decomposition of base-10 addition**:
for ALL `x, y : ℕ`,
`(D (x + y)).length + zeroLoss x y + noCarryOverlap x y + carryContinueOverlap x y + carryAbsorbs x y = (D x).length + (D y).length`. -/
theorem len_add_exact_deficit (x y : ℕ) :
    (D (x + y)).length + zeroLoss x y + noCarryOverlap x y +
      carryContinueOverlap x y + carryAbsorbs x y = (D x).length + (D y).length := by
  have hz0 := z0_add_zeroLoss_eq x y
  have hnz := nz_four_term_exact x y
  have hlen_xy := z0_add_nz_eq_len (x + y)
  have hlen_x := z0_add_nz_eq_len x
  have hlen_y := z0_add_nz_eq_len y
  omega

/-- Shared zero columns (`sharedZeroNoCarry + 2 * sharedZeroFreeDeath`) lower-bound `zeroLoss`. -/
theorem sharedZeroNoCarry_add_two_freeDeaths_le_zeroLoss (x y : ℕ) :
    sharedZeroNoCarry x y + 2 * sharedZeroFreeDeath x y ≤ zeroLoss x y := by
  have hmin_le : min (D x).length (D y).length ≤ (D (x + y)).length :=
    (min_le_left _ _).trans (len_le_len_add_left x y)
  unfold sharedZeroNoCarry sharedZeroFreeDeath zeroLoss
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsub : Finset.range (min (D x).length (D y).length) ⊆ Finset.range (D (x + y)).length :=
    Finset.range_mono hmin_le
  refine (Finset.sum_le_sum (fun k hk => ?_)).trans (Finset.sum_le_sum_of_subset hsub)
  have hk_min : k < min (D x).length (D y).length := Finset.mem_range.mp hk
  have hkx : k < (D x).length := lt_of_lt_of_le hk_min (min_le_left _ _)
  have hky : k < (D y).length := lt_of_lt_of_le hk_min (min_le_right _ _)
  have hstep := digit_add_carryAt x y k
  have hdz_lt : digit (x + y) k < 10 := Nat.mod_lt _ (by decide)
  have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
  have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
  split_ifs <;> omega

/-- Trailing-zero overlap lower bound: for all `x, y > 0`, `min (v10 x) (v10 y) ≤ zeroLoss x y`. -/
theorem min_v10_le_zeroLoss {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    min (v10 x) (v10 y) ≤ zeroLoss x y := by
  have hvx_lt : v10 x < (D x).length := by
    have h1 := v10_add_nz_le_len hx
    have h2 : 1 ≤ nz x := by
      obtain ⟨d, u, hd, hne⟩ := starts hx
      rw [nz_eq_D, hd]
      simp [hne]
    omega
  have hvy_lt : v10 y < (D y).length := by
    have h1 := v10_add_nz_le_len hy
    have h2 : 1 ≤ nz y := by
      obtain ⟨d, u, hd, hne⟩ := starts hy
      rw [nz_eq_D, hd]
      simp [hne]
    omega
  have hm_le : min (v10 x) (v10 y) ≤ min (D x).length (D y).length :=
    le_min ((min_le_left _ _).trans hvx_lt.le) ((min_le_right _ _).trans hvy_lt.le)
  have hsub : Finset.range (min (v10 x) (v10 y)) ⊆ Finset.range (min (D x).length (D y).length) :=
    Finset.range_mono hm_le
  have hle_sh : min (v10 x) (v10 y) ≤ sharedZeroNoCarry x y := by
    unfold sharedZeroNoCarry
    calc
      min (v10 x) (v10 y) = ∑ _k ∈ Finset.range (min (v10 x) (v10 y)), 1 := by simp
      _ ≤ ∑ k ∈ Finset.range (min (v10 x) (v10 y)),
            if digit x k = 0 ∧ digit y k = 0 ∧ carryAt x y k = 0 then 1 else 0 := by
          apply Finset.sum_le_sum
          intro k hk
          have hk_m : k < min (v10 x) (v10 y) := Finset.mem_range.mp hk
          have hkx : 10 ^ (k + 1) ∣ x :=
            (Nat.pow_dvd_pow 10 (by have := min_le_left (v10 x) (v10 y); omega)).trans (v10_exact hx).1
          have hky : 10 ^ (k + 1) ∣ y :=
            (Nat.pow_dvd_pow 10 (by have := min_le_right (v10 x) (v10 y); omega)).trans (v10_exact hy).1
          have hdx0 : digit x k = 0 := by
            obtain ⟨q, hq⟩ := hkx
            unfold digit
            rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
            omega
          have hdy0 : digit y k = 0 := by
            obtain ⟨q, hq⟩ := hky
            unfold digit
            rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
            omega
          have hc0 : carryAt x y k = 0 := by
            have hxk : 10 ^ k ∣ x := (Nat.pow_dvd_pow 10 (Nat.le_succ k)).trans hkx
            have hyk : 10 ^ k ∣ y := (Nat.pow_dvd_pow 10 (Nat.le_succ k)).trans hky
            unfold carryAt
            rw [Nat.mod_eq_zero_of_dvd hxk, Nat.mod_eq_zero_of_dvd hyk]
            simp
          rw [if_pos ⟨hdx0, hdy0, hc0⟩]
      _ ≤ ∑ k ∈ Finset.range (min (D x).length (D y).length),
            if digit x k = 0 ∧ digit y k = 0 ∧ carryAt x y k = 0 then 1 else 0 :=
          Finset.sum_le_sum_of_subset hsub
  have h2 := sharedZeroNoCarry_add_two_freeDeaths_le_zeroLoss x y
  omega

/-! ### Part 2: Exact zero-digit and total-length queue conservation on OEIS A301743 -/

/-- Exact `z0` queue conservation on OEIS A301743:
`z0 r + ∑ i ∈ Finset.range (n + 1), z0 (a i) = ∑ i ∈ Finset.range n, z0 (a i + a (i + 1))`. -/
theorem z0_queue_conservation {a : ℕ → ℕ} {n r : ℕ} (lag : Lag a (n + 1) r) :
    z0 r + ∑ i ∈ Finset.range (n + 1), z0 (a i) =
      ∑ i ∈ Finset.range n, z0 (a i + a (i + 1)) := by
  unfold Lag at lag
  have h1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [h1] at lag
  have hlen := congrArg z0List lag
  rw [z0List_append, z0List_digitStr, z0List_digitStr] at hlen
  change z0List (D r) + ∑ i ∈ Finset.range (n + 1), z0 (a i) = _
  unfold sums at hlen
  omega

private theorem sum_adj_eq_range_add_ico (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (f i + f (i + 1)) =
      (∑ i ∈ Finset.range (n + 1), f i) + ∑ i ∈ Finset.Ico 1 n, f i := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k + 1),
      Finset.sum_Ico_succ_top hk]
    ring

/-- **Exact unconditional zero-digit queue balance law on OEIS A301743**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`z0 r + ∑_{i < n} zeroLoss (a i) (a (i + 1)) = (∑_{i ∈ Ico 1 n} z0 (a i)) + ∑_{i < n} zeroCarries (a i) (a (i + 1))`. -/
theorem exact_z0_balance_law {a : ℕ → ℕ} {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    z0 r + ∑ i ∈ Finset.range n, zeroLoss (a i) (a (i + 1)) =
      (∑ i ∈ Finset.Ico 1 n, z0 (a i)) +
        ∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1)) := by
  have hcons := z0_queue_conservation lag
  have hsum : ∑ i ∈ Finset.range n, (z0 (a i + a (i + 1)) + zeroLoss (a i) (a (i + 1))) =
      ∑ i ∈ Finset.range n, (z0 (a i) + z0 (a (i + 1)) + zeroCarries (a i) (a (i + 1))) :=
    Finset.sum_congr rfl (fun i _ => z0_add_zeroLoss_eq (a i) (a (i + 1)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hadj := sum_adj_eq_range_add_ico (fun i => z0 (a i)) (by omega : 1 ≤ n)
  omega

/-- **Exact unconditional four-channel decimal-length queue conservation on OEIS A301743**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`(D r).length + ∑_{i < n} (zeroLoss + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1)) = ∑_{i ∈ Ico 1 n} (D (a i)).length`. -/
theorem exact_len_balance_law {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D r).length + ∑ i ∈ Finset.range n,
      (zeroLoss (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
       carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) =
      ∑ i ∈ Finset.Ico 1 n, (D (a i)).length := by
  have hz0 := exact_z0_balance_law hn lag
  have hnz := exact_nz_conservation_law ha hn lag
  have hlen_r := z0_add_nz_eq_len r
  have hlen_ico : ∑ i ∈ Finset.Ico 1 n, (D (a i)).length =
      (∑ i ∈ Finset.Ico 1 n, z0 (a i)) + ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (z0_add_nz_eq_len (a i)).symm)
  have hcomb :
      (∑ i ∈ Finset.range n, zeroLoss (a i) (a (i + 1))) +
      (∑ i ∈ Finset.range n,
        (zeroCarries (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1)))) =
      (∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1))) +
      ∑ i ∈ Finset.range n,
        (zeroLoss (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  omega

/-- **Unconditional trailing-zero overlap ceiling from total decimal length**:
`(D r).length + ∑_{i < n} min (v10 (a i)) (v10 (a (i + 1))) ≤ ∑_{i ∈ Ico 1 n} (D (a i)).length`. -/
theorem queue_len_add_min_v10_le_sum_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D r).length + ∑ i ∈ Finset.range n, min (v10 (a i)) (v10 (a (i + 1))) ≤
      ∑ i ∈ Finset.Ico 1 n, (D (a i)).length := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hbal := exact_len_balance_law ha hn lag
  have hle : ∑ i ∈ Finset.range n, min (v10 (a i)) (v10 (a (i + 1))) ≤
      ∑ i ∈ Finset.range n,
        (zeroLoss (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := min_v10_le_zeroLoss (hv.1 i) (hv.1 (i + 1))
    omega
  omega

/-- **Eventual `7 ∣ a i` zero-digit balance collapse**:
under eventual `7 ∣ a i`, `z0 r + ∑_{i < n} zeroLoss (a i) (a (i + 1)) ≤ (∑_{i ∈ Ico 1 n} z0 (a i)) + A * n + B`. -/
theorem div7_z0_balance_ceiling {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      z0 r + ∑ i ∈ Finset.range n, zeroLoss (a i) (a (i + 1)) ≤
        (∑ i ∈ Finset.Ico 1 n, z0 (a i)) + A * n + B := by
  let S := max 12 N
  have hzc_raw := div7_zeroCarries_le ha hdvd
  obtain ⟨L, hzc⟩ : ∃ L, ∀ i ≥ S, zeroCarries (a i) (a (i + 1)) ≤ 2 * (L + 1) :=
    ⟨(Finset.range S).sup (fun t => (D (a t)).length), hzc_raw⟩
  let C_head := ∑ i ∈ Finset.range S, zeroCarries (a i) (a (i + 1))
  refine ⟨2 * (L + 1), C_head, fun n hn r lag => ?_⟩
  have hbal := exact_z0_balance_law hn lag
  have hsum_zc : ∑ i ∈ Finset.range n, zeroCarries (a i) (a (i + 1)) ≤ 2 * (L + 1) * n + C_head := by
    by_cases hnS : n ≤ S
    · have hsub : Finset.range n ⊆ Finset.range S := Finset.range_mono hnS
      exact (Finset.sum_le_sum_of_subset hsub).trans (Nat.le_add_left C_head _)
    · have hsplit : Finset.range n = Finset.range S ∪ Finset.Ico S n := by
        ext i; simp; omega
      have hdisj : Disjoint (Finset.range S) (Finset.Ico S n) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ i ∈ Finset.Ico S n, zeroCarries (a i) (a (i + 1)) ≤ 2 * (L + 1) * n := by
        calc
          ∑ i ∈ Finset.Ico S n, zeroCarries (a i) (a (i + 1))
              ≤ ∑ _i ∈ Finset.Ico S n, (2 * (L + 1)) :=
                Finset.sum_le_sum (fun i hi => hzc i (Finset.mem_Ico.mp hi).1)
          _ = (n - S) * (2 * (L + 1)) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          _ ≤ n * (2 * (L + 1)) := Nat.mul_le_mul_right _ (Nat.sub_le n S)
          _ = 2 * (L + 1) * n := Nat.mul_comm _ _
      change C_head + _ ≤ 2 * (L + 1) * n + C_head
      omega
  omega

/-- **Eventual `9 ∣ a i` decimal-length balance collapse**:
under eventual `9 ∣ a i`, almost all length deficit comes from `zeroLoss + carryContinueOverlap`:
`∑_{i ∈ Ico 1 n} (D (a i)).length ≤ (D r).length + ∑_{i < n} (zeroLoss + carryContinueOverlap)(a i, a (i+1)) + A * n + B`. -/
theorem div9_len_balance_collapse {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 9 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      ∑ i ∈ Finset.Ico 1 n, (D (a i)).length ≤
        (D r).length +
          ∑ i ∈ Finset.range n, (zeroLoss (a i) (a (i + 1)) + carryContinueOverlap (a i) (a (i + 1))) +
          A * n + B := by
  obtain ⟨A, B, hlin⟩ := div9_linear_noCarryOverlap_and_carryAbsorbs ha hdvd
  refine ⟨A, B, fun n hn r lag => ?_⟩
  have hbal := exact_len_balance_law ha hn lag
  have hnc := hlin n
  have hre : ∑ i ∈ Finset.range n,
        (zeroLoss (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) =
      (∑ i ∈ Finset.range n, (zeroLoss (a i) (a (i + 1)) + carryContinueOverlap (a i) (a (i + 1)))) +
      ∑ i ∈ Finset.range n, (noCarryOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  omega

/-! ### Part 3: Two-moment `FullGrowth`, word recurrence, and Chebyshev-Markov high-`v10` sparsity -/

private theorem double_step_z0 (u : ℕ) (hu : 0 < u) : 2 * u ^ u ≤ (u + 1) ^ u := by
  have aux (n : ℕ) : (u + n) * u ^ n ≤ u * (u + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (u + (n + 1)) * u ^ (n + 1) ≤ (u + 1) * ((u + n) * u ^ n) := by
        rw [pow_succ]; nlinarith [Nat.zero_le (n * u ^ n)]
      have h2 : (u + 1) * ((u + n) * u ^ n) ≤ (u + 1) * (u * (u + 1) ^ n) :=
        Nat.mul_le_mul_left _ ih
      have h3 : (u + 1) * (u * (u + 1) ^ n) = u * (u + 1) ^ (n + 1) := by
        rw [pow_succ]; ring
      exact h1.trans (h2.trans_eq h3)
  have h := aux u
  have h2u : (u + u) * u ^ u = u * (2 * u ^ u) := by ring
  rw [h2u] at h
  exact Nat.le_of_mul_le_mul_left h hu

/-- **Two-moment `FullGrowth` theorem**:
any injective positive sequence satisfying quadratic `∑ sigPart ≤ C1 * M^2` and
linear `∑ v10 ≤ C2 * M` satisfies `FullGrowth (Set.range a)` (no pointwise `v10` bound needed). -/
theorem two_moment_implies_fullGrowth {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hSig : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C * M ^ 2)
    (hV10 : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ≤ C * M) :
    Sum301.FullGrowth (Set.range a) := by
  intro b hb
  obtain ⟨C1raw, N1, hC1raw⟩ := hSig
  obtain ⟨C2raw, N2, hC2raw⟩ := hV10
  let C1 := C1raw + 1
  let C2 := C2raw + 1
  have hC1 : ∀ M ≥ N1, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C1 * M ^ 2 := fun M hM =>
    (hC1raw M hM).trans (Nat.mul_le_mul_right _ (Nat.le_succ C1raw))
  have hC2 : ∀ M ≥ N2, ∑ i ∈ Finset.range M, v10 (a i) ≤ C2 * M := fun M hM =>
    (hC2raw M hM).trans (Nat.mul_le_mul_right _ (Nat.le_succ C2raw))
  let T := 4 * C2
  let B := 4 * C1 * 10 ^ T
  have hB_pos : 0 < B := by dsimp only [B, C1]; positivity
  let u := b - 1
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hu1 : u + 1 = b := by dsimp only [u]; omega
  let m := 3 * B + B * max N1 N2 + 4
  let k := u * m
  have hstep : 2 * u ^ u ≤ b ^ u := by
    simpa [hu1] using double_step_z0 u hu_pos
  have hpow_m : 2 ^ m * u ^ k ≤ b ^ k := by
    have h1 := Nat.pow_le_pow_left hstep m
    rw [mul_pow, ← pow_mul u u m, ← pow_mul b u m] at h1
    exact h1
  have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < 2)
  have hu_pow_pos : 1 ≤ u ^ k := Nat.one_le_pow k u hu_pos
  have hbk_big : B * max N1 N2 ≤ b ^ k := by
    calc
      B * max N1 N2 ≤ m := by dsimp only [m]; omega
      _ ≤ 2 ^ m := hm_lt.le
      _ ≤ 2 ^ m * u ^ k := Nat.le_mul_of_pos_right _ hu_pow_pos
      _ ≤ b ^ k := hpow_m
  have hbk_dom : 2 * B * u ^ k + B < b ^ k := by
    have h1 : 3 * B + 1 ≤ 2 ^ m := (show 3 * B + 1 ≤ m by dsimp only [m]; omega).trans hm_lt.le
    have h2 : (3 * B + 1) * u ^ k ≤ 2 ^ m * u ^ k := Nat.mul_le_mul_right _ h1
    have h3 : 2 * B * u ^ k + B < (3 * B + 1) * u ^ k := by
      have : B ≤ B * u ^ k := Nat.le_mul_of_pos_right B hu_pow_pos
      nlinarith
    exact h3.trans_le (h2.trans hpow_m)
  refine ⟨k, fun S hS => ?_⟩
  let M := b ^ k / B
  have hM_ge : max N1 N2 ≤ M :=
    (Nat.le_div_iff_mul_le hB_pos).mpr (by rw [Nat.mul_comm]; exact hbk_big)
  have hBM_le : B * M ≤ b ^ k := Nat.mul_div_le (b ^ k) B
  have hM_low : 2 * u ^ k < M := by
    have hgt : b ^ k < B * (M + 1) := by
      have hdm : B * M + b ^ k % B = b ^ k := Nat.div_add_mod (b ^ k) B
      have hmod := Nat.mod_lt (b ^ k) hB_pos
      nlinarith
    nlinarith
  let U := Finset.range M
  let BadV := U.filter (fun i => T ≤ v10 (a i))
  let BadS := U.filter (fun i => b ^ k ≤ sigPart (a i) * 10 ^ T)
  let Good := U.filter (fun i => v10 (a i) < T ∧ sigPart (a i) * 10 ^ T < b ^ k)
  have hBadV : 4 * BadV.card ≤ M := by
    have hsum : T * BadV.card ≤ C2 * M := by
      calc
        T * BadV.card = ∑ _i ∈ BadV, T := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BadV, v10 (a i) :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U, v10 (a i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ C2 * M := hC2 M ((le_max_right N1 N2).trans hM_ge)
    have hmul : C2 * (4 * BadV.card) ≤ C2 * M := by dsimp only [T] at hsum; linarith
    exact Nat.le_of_mul_le_mul_left hmul (by dsimp only [C2]; positivity)
  have hBadS : 4 * BadS.card ≤ M := by
    have hsum : b ^ k * BadS.card ≤ (C1 * 10 ^ T * M) * M := by
      calc
        b ^ k * BadS.card = ∑ _i ∈ BadS, b ^ k := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BadS, sigPart (a i) * 10 ^ T :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U, sigPart (a i) * 10 ^ T :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ i ∈ U, sigPart (a i)) * 10 ^ T := (Finset.sum_mul U _ (10 ^ T)).symm
        _ ≤ (C1 * M ^ 2) * 10 ^ T :=
          Nat.mul_le_mul_right _ (hC1 M ((le_max_left N1 N2).trans hM_ge))
        _ = (C1 * 10 ^ T * M) * M := by ring
    have h4sum := Nat.mul_le_mul_left 4 hsum
    have h4rhs : 4 * ((C1 * 10 ^ T * M) * M) = (B * M) * M := by dsimp only [B]; ring
    rw [h4rhs] at h4sum
    have hle : b ^ k * (4 * BadS.card) ≤ b ^ k * M := by
      calc
        b ^ k * (4 * BadS.card) = 4 * (b ^ k * BadS.card) := by ring
        _ ≤ (B * M) * M := h4sum
        _ ≤ b ^ k * M := Nat.mul_le_mul_right M hBM_le
    exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by omega : 0 < b))
  have hcover : U ⊆ Good ∪ (BadV ∪ BadS) := by
    intro i hi
    by_cases hv1 : T ≤ v10 (a i)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hv1⟩))
    · by_cases hs1 : b ^ k ≤ sigPart (a i) * 10 ^ T
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hs1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, by omega, by omega⟩)
  have hGood_card : M ≤ 2 * Good.card := by
    have hU : M = U.card := (Finset.card_range M).symm
    have hle := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  have himg_sub : Good.image a ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hv_lt, hs_lt⟩ := Finset.mem_filter.mp hi
    have hai_lt : a i < b ^ k := by
      have hpow : 10 ^ v10 (a i) ≤ 10 ^ T := Nat.pow_le_pow_right (by decide) hv_lt.le
      calc
        a i = 10 ^ v10 (a i) * sigPart (a i) := (sigPart_mul_pow (hpos i)).symm
        _ ≤ 10 ^ T * sigPart (a i) := Nat.mul_le_mul_right _ hpow
        _ = sigPart (a i) * 10 ^ T := Nat.mul_comm _ _
        _ < b ^ k := hs_lt
    exact hS (a i) hai_lt ⟨i, rfl⟩
  have hGood_le_S : Good.card ≤ S.card := by
    have hinj' : (Good.image a).card = Good.card := Finset.card_image_of_injective Good hinj
    rw [← hinj']
    exact Finset.card_le_card himg_sub
  change u ^ k < S.card
  omega

/-- **Two-moment infinite term-level word recurrence on OEIS A301743**:
quadratic `∑ sigPart` + linear `∑ v10` force EVERY finite decimal word `w` to occur inside
`D (a i)` for infinitely many indices `i`. -/
theorem two_moment_implies_term_infix_io {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hSig : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C * M ^ 2)
    (hV10 : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ≤ C * M)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 10) (N : ℕ) :
    ∃ i ≥ N, w <:+: D (a i) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hfg := two_moment_implies_fullGrowth hv.1 hv.2.1 hSig hV10
  exact fullGrowth_implies_term_infix_io ha hfg w hw N

/-- **Two-moment raw-stream disjunctivity on OEIS A301743**. -/
theorem two_moment_implies_raw_disjunctive {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hSig : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C * M ^ 2)
    (hV10 : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ≤ C * M)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 10) :
    ∃ N : ℕ, w <:+: digitStr a N := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hfg := two_moment_implies_fullGrowth hv.1 hv.2.1 hSig hV10
  exact fullGrowth_implies_raw_disjunctive ha hfg w hw

/-- **Chebyshev-Markov high-`v10` sparsity from a linear second moment of `v10`**:
if `∑_{i < M} (v10 (a i)) ^ 2 ≤ C * M` for ANY constant `C`, then for every base `b > 1`
and all sufficiently large `k`, at most `Q * R` post-seed values in `a [12, Q²)` are
divisible by `10 ^ (Q / R)`. -/
theorem v10_second_moment_implies_rare_high_v10 {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i)
    (hV2 : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ^ 2 ≤ C * M) :
    ∀ b : ℕ, 1 < b → ∃ K, ∀ k ≥ K,
      let Q := b ^ k
      let R := (b - 1) ^ k
      let V := (Finset.Ico 12 (Q * Q)).image a
      (V.filter fun x => 10 ^ (Q / R) ∣ x).card ≤ Q * R := by
  intro b hb
  obtain ⟨Craw, N0, hCraw⟩ := hV2
  let C := Craw + 1
  have hC : ∀ M ≥ N0, ∑ i ∈ Finset.range M, v10 (a i) ^ 2 ≤ C * M := fun M hM =>
    (hCraw M hM).trans (Nat.mul_le_mul_right M (Nat.le_succ Craw))
  let u := b - 1
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hu1 : u + 1 = b := by dsimp only [u]; omega
  let m := 4 * C + N0 + 4
  let K := u * m
  have hstep : 2 * u ^ u ≤ b ^ u := by simpa [hu1] using double_step_z0 u hu_pos
  have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < 2)
  refine ⟨K, fun k hk => ?_⟩
  let Q := b ^ k
  let R := (b - 1) ^ k
  let V := (Finset.Ico 12 (Q * Q)).image a
  let Z := V.filter (fun x => 10 ^ (Q / R) ∣ x)
  change Z.card ≤ Q * R
  have hratio : 2 ^ m * R ≤ Q := by
    have h1 := Nat.pow_le_pow_left hstep m
    rw [mul_pow, ← pow_mul u u m, ← pow_mul b u m] at h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hu_le_b : u ^ d ≤ b ^ d := Nat.pow_le_pow_left (by omega) d
    calc
      2 ^ m * u ^ (K + d) = (2 ^ m * u ^ (u * m)) * u ^ d := by rw [pow_add]; ring
      _ ≤ b ^ (u * m) * b ^ d := Nat.mul_le_mul h1 hu_le_b
      _ = b ^ (K + d) := (pow_add b K d).symm
  have hR_pos : 0 < R := Nat.pow_pos hu_pos
  have h4CR : 4 * C * R ≤ Q :=
    (Nat.mul_le_mul_right R ((show 4 * C ≤ m by dsimp only [m]; omega).trans hm_lt.le)).trans hratio
  have h2R : 2 * R ≤ Q := by have : 2 ≤ 4 * C := by dsimp only [C]; omega
                             exact (Nat.mul_le_mul_right R this).trans h4CR
  have hQR_ge2 : 2 ≤ Q / R := (Nat.le_div_iff_mul_le hR_pos).mpr h2R
  have hQ_le_2R : Q ≤ 2 * R * (Q / R) := by
    have hdm : R * (Q / R) + Q % R = Q := Nat.div_add_mod Q R
    have hmod : Q % R < R := Nat.mod_lt Q hR_pos
    nlinarith
  have hQQ_ge_N0 : N0 ≤ Q * Q := by
    have hQ_ge_m : m ≤ Q := hm_lt.le.trans ((Nat.le_mul_of_pos_right _ hR_pos).trans hratio)
    exact (by dsimp only [m]; omega : N0 ≤ m).trans (hQ_ge_m.trans (Nat.le_mul_self Q))
  let Idx := (Finset.Ico 12 (Q * Q)).filter (fun i => Q / R ≤ v10 (a i))
  have hZ_sub : Z ⊆ Idx.image a := by
    intro x hx
    obtain ⟨hxV, hdvd⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxV
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
    by_contra! hlt
    have h1 : 10 ^ (v10 (a i) + 1) ∣ a i :=
      (Nat.pow_dvd_pow 10 (by omega : v10 (a i) + 1 ≤ Q / R)).trans hdvd
    exact (v10_exact (hpos i)).2 h1
  have hZ_le_Idx : Z.card ≤ Idx.card := (Finset.card_le_card hZ_sub).trans Finset.card_image_le
  have hmarkov : (Q / R) ^ 2 * Idx.card ≤ C * (Q * Q) := by
    calc
      (Q / R) ^ 2 * Idx.card = ∑ _i ∈ Idx, (Q / R) ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ Idx, v10 (a i) ^ 2 :=
        Finset.sum_le_sum (fun i hi => Nat.pow_le_pow_left (Finset.mem_filter.mp hi).2 2)
      _ ≤ ∑ i ∈ Finset.range (Q * Q), v10 (a i) ^ 2 :=
        Finset.sum_le_sum_of_subset (fun i hi =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2)
      _ ≤ C * (Q * Q) := hC (Q * Q) hQQ_ge_N0
  have hQQ_le : C * (Q * Q) ≤ (Q / R) ^ 2 * (Q * R) := by
    have hsq : Q * Q ≤ (2 * R * (Q / R)) * (2 * R * (Q / R)) :=
      Nat.mul_le_mul hQ_le_2R hQ_le_2R
    have h1 : C * (Q * Q) ≤ (4 * C * R) * (R * (Q / R) ^ 2) := by
      have heq : C * ((2 * R * (Q / R)) * (2 * R * (Q / R))) = (4 * C * R) * (R * (Q / R) ^ 2) := by
        ring
      exact (Nat.mul_le_mul_left C hsq).trans_eq heq
    have h2 : (4 * C * R) * (R * (Q / R) ^ 2) ≤ Q * (R * (Q / R) ^ 2) :=
      Nat.mul_le_mul_right _ h4CR
    have h3 : Q * (R * (Q / R) ^ 2) = (Q / R) ^ 2 * (Q * R) := by ring
    exact h1.trans (h2.trans_eq h3)
  have hIdx_le : Idx.card ≤ Q * R :=
    Nat.le_of_mul_le_mul_left (hmarkov.trans hQQ_le) (by positivity)
  exact hZ_le_Idx.trans hIdx_le

end Sum301.ZeroDigitBalance
