import NonzeroFlow

/-!
# Unconditional Fibonacci length ceilings, quadratic carry bounds, zero-carry
  descent dichotomy, and the exact prefix-loss complement bound for A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Establishes four unconditional theorem families for OEIS A301743:
1. **Exact Fibonacci length ceiling (`queue_len_step_le_prev_add`, `queue_len_le_fib`,
   `term_len_le_fib`, `term_lt_pow_fib`)**: for every `n ≥ 12`, the pending queue
   remainder length satisfies `|D r_{n+1}| ≤ |D r_n| + |D r_{n-1}|`, yielding
   `|D r_n| ≤ 6 * Nat.fib (n - 10)` and `a n < 10 ^ (6 * Nat.fib (n + 1))`.
2. **Exact quadratic ceilings (`greedy_nz_le_index_all`,
   `queue_nz_plus_deficit_le_quad`, `queue_nz_le_quad`, `queue_deficit_le_quad`,
   `queue_digitSum_plus_carries_le_quad`, `queue_carries_le_quad`)**: combining
   `ZeroSparse.nz_le_index` with `NonzeroFlow` gives `2 * nz r ≤ (n - 1) * (n + 2)`
   and `2 * ∑ i < n, carries (a i) (a (i + 1)) ≤ (n - 1) * (n + 2)` for all `n ≥ 11`.
3. **Zero-carry overflow law and carry/linear-descent dichotomy
   (`carries_pos_of_len_gt_max`, `len_add_eq_max_of_carries_zero`,
   `no_late_carries_linear_descents`, `greedy_infinitely_many_carries_or_linear_descents`)**:
   either A301743 has infinitely many base-10 carries, or cumulative digit-length
   descents grow linearly (`≥ (n - C) / 9`).
4. **Exact prefix-loss complement bound (`loss_add_prefixes_le_pow`,
   `loss_add_prefixes_lt_pow`, `density_one_implies_window_h2`)**: for every
   right-truncation-closed predicate `P`, failed one-digit left shifts satisfy
   `(B n).card + (A n).card ≤ 10^n` (strict when `(A n).card < 10^n`), so
   asymptotic prefix density `1` directly implies `Window.H2`.
-/

namespace Sum301.QueueBounds
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow
open scoped Classical

private def seedVal (i : ℕ) : ℕ :=
  [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0

theorem len_add_le_max_succ (x y : ℕ) :
    (D (x + y)).length ≤ max (D x).length (D y).length + 1 := by
  let m := max (D x).length (D y).length
  have hx : x < 10 ^ m := by
    have h1 : x < 10 ^ (D x).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) x).mp le_rfl
    exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_left _ _))
  have hy : y < 10 ^ m := by
    have h1 : y < 10 ^ (D y).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) y).mp le_rfl
    exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_right _ _))
  have hsum : x + y < 10 ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hlen : (Nat.digits 10 (x + y)).length ≤ m + 1 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mpr hsum
  change (Nat.digits 10 (x + y)).reverse.length ≤ m + 1
  simpa only [List.length_reverse] using hlen

theorem lag_unique {a : ℕ → ℕ} {n r1 r2 : ℕ}
    (h1 : Lag a n r1) (h2 : Lag a n r2) : r1 = r2 := by
  have heq : D r1 = D r2 := List.append_cancel_left (h1.symm.trans h2)
  have hv := congrArg V heq
  simpa only [eval_digits] using hv

theorem term_len_le_lag {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D (a (n + 1))).length ≤ (D r).length := by
  obtain ⟨r', hlag', _, ⟨_, _, u, hu, _⟩, _⟩ := (actual_queue ha).1.2 n hn
  have hr : r' = r := lag_unique (show Lag a (n + 1) r' from hlag') lag
  rw [hr] at hu
  have hlen := congrArg List.length hu
  rw [List.length_append] at hlen
  change (D r).length = (D (a (n + 1))).length + u.length at hlen
  omega

theorem queue_len_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r1 r2 : ℕ}
    (hn : 11 ≤ n) (lag1 : Lag a (n + 1) r1) (lag2 : Lag a (n + 2) r2) :
    (D r2).length = (D r1).length +
      ((D (a n + a (n + 1))).length - (D (a (n + 1))).length) := by
  have h1 := queue_length_telescoping ha hn lag1
  have h2 := queue_length_telescoping ha (by omega : 11 ≤ n + 1) lag2
  rw [Finset.sum_range_succ] at h2
  omega

/-- Exact Fibonacci step inequality for the queue remainder length on A301743:
`|D r_{n+1}| ≤ |D r_n| + |D r_{n-1}|` for every `n ≥ 12`. -/
theorem queue_len_step_le_prev_add {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r0 r1 r2 : ℕ}
    (hn : 12 ≤ n) (lag0 : Lag a n r0) (lag1 : Lag a (n + 1) r1) (lag2 : Lag a (n + 2) r2) :
    (D r2).length ≤ (D r1).length + (D r0).length := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hstep := queue_len_step ha (by omega : 11 ≤ n) lag1 lag2
  have hadd := len_add_le_max_succ (a n) (a (n + 1))
  have hprev : (D (a n)).length ≤ (D r0).length := by
    have h0 := term_len_le_lag ha (n := n - 1) (by omega)
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using lag0)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h0
  have hd_pos : 1 ≤ (D (a (n + 1))).length := by
    obtain ⟨d, u, hd, _⟩ := starts (hv.1 (n + 1))
    rw [hd, List.length_cons]
    omega
  have hr0_pos : 1 ≤ (D r0).length := by
    have hdn : 1 ≤ (D (a n)).length := by
      obtain ⟨d, u, hd, _⟩ := starts (hv.1 n)
      rw [hd, List.length_cons]
      omega
    omega
  omega

theorem queue_len_at_11 {a : ℕ → ℕ} (ha : IsLexEarliest a) {r : ℕ}
    (lag : Lag a 12 r) : (D r).length = 4 := by
  have hseed := (actual_queue ha).1.1
  have htel := queue_length_telescoping ha le_rfl lag
  have hsum : ∑ i ∈ Finset.range 11, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) =
      ∑ i ∈ Finset.range 11,
        ((D (seedVal i + seedVal (i + 1))).length - (D (seedVal (i + 1))).length) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi11 : i < 11 := Finset.mem_range.mp hi
    rw [hseed i (by omega), hseed (i + 1) (by omega)]
    rfl
  rw [hsum] at htel
  have hval : ∑ i ∈ Finset.range 11,
      ((D (seedVal i + seedVal (i + 1))).length - (D (seedVal (i + 1))).length) = 5 := by
    decide
  omega

/-- Unconditional Fibonacci upper bound on the pending queue remainder length:
for every `n ≥ 11` with `Lag a (n + 1) r`, `(D r).length ≤ 6 * Nat.fib (n - 10)`. -/
theorem queue_len_le_fib {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D r).length ≤ 6 * Nat.fib (n - 10) := by
  have aux : ∀ k : ℕ, ∀ r, Lag a (12 + k) r → (D r).length ≤ 6 * Nat.fib (k + 1) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
      intro r hlag
      have h4 := queue_len_at_11 ha (by simpa using hlag)
      have hf : Nat.fib (0 + 1) = 1 := by decide
      omega
    | one =>
      intro r2 hlag2
      obtain ⟨r1, hlag1, _, _⟩ := lag_large ha (n := 12) (by omega)
      have h4 := queue_len_at_11 ha hlag1
      have hstep := queue_len_step ha (n := 11) le_rfl hlag1 (by simpa using hlag2)
      have ha11 : a 11 = 63 := (actual_queue ha).1.1 11 le_rfl
      have hD11 : (D (a 11)).length = 2 := by rw [ha11]; decide
      have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
      have hd12 : 1 ≤ (D (a 12)).length := by
        obtain ⟨d, u, hd, _⟩ := starts (hv.1 12)
        rw [hd, List.length_cons]
        omega
      have hadd := len_add_le_max_succ (a 11) (a 12)
      have hf : Nat.fib (1 + 1) = 1 := by decide
      change (D r2).length = (D r1).length + ((D (a 11 + a 12)).length - (D (a 12)).length) at hstep
      omega
    | more k ih0 ih1 =>
      intro r2 hlag2
      obtain ⟨r0, hlag0, _, _⟩ := lag_large ha (n := 12 + k) (by omega)
      obtain ⟨r1, hlag1, _, _⟩ := lag_large ha (n := 13 + k) (by omega)
      have hle0 := ih0 r0 hlag0
      have hle1 := ih1 r1 (by simpa [show 12 + (k + 1) = 13 + k by omega] using hlag1)
      have hstep := queue_len_step_le_prev_add ha (n := 12 + k) (by omega) hlag0
        (by simpa [show 12 + k + 1 = 13 + k by omega] using hlag1)
        (by simpa [show 12 + k + 2 = 12 + (k + 2) by omega] using hlag2)
      have hfib : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
      have hfib1 : Nat.fib (k + 1 + 1) = Nat.fib (k + 2) := rfl
      rw [hfib1] at hle1
      rw [hfib, Nat.mul_add]
      omega
  have hk := aux (n - 11) r (by simpa [show 12 + (n - 11) = n + 1 by omega] using lag)
  simpa [show n - 11 + 1 = n - 10 by omega] using hk

/-- Unconditional Fibonacci upper bound on the decimal length of every A301743 term. -/
theorem term_len_le_fib {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    (D (a n)).length ≤ 6 * Nat.fib (n + 1) := by
  by_cases hn : n ≤ 11
  · have hseed := (actual_queue ha).1.1 n hn
    have hlen3 : (D (a n)).length ≤ 3 := by
      rw [hseed]
      interval_cases n <;> decide
    have hfib_pos : 1 ≤ Nat.fib (n + 1) := by
      have hm : Nat.fib 1 ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega)
      simpa using hm
    omega
  · obtain ⟨r, hlag, _, _⟩ := lag_large ha (n := n) (by omega)
    have hle1 : (D (a n)).length ≤ (D r).length := by
      have h := term_len_le_lag ha (n := n - 1) (by omega)
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hlag)
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h
    have hle2 := queue_len_le_fib ha (n := n - 1) (by omega)
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hlag)
    have hmono : Nat.fib (n - 1 - 10) ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega)
    omega

/-- Explicit doubly-exponential upper bound on every term of A301743. -/
theorem term_lt_pow_fib {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    a n < 10 ^ (6 * Nat.fib (n + 1)) := by
  have h1 : a n < 10 ^ (D (a n)).length := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (a n)).mp le_rfl
  exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (term_len_le_fib ha n))

/-! ### Quadratic ceilings on nonzero digits, digit sums, deficits, and carries -/

/-- Every term `a j` of A301743 (including the 12-term seed) has at most `j + 1`
nonzero decimal digits. -/
theorem greedy_nz_le_index_all {a : ℕ → ℕ} (ha : IsLexEarliest a) (j : ℕ) :
    nz (a j) ≤ j + 1 := by
  by_cases hj : j < 12
  · have hseed := (actual_queue ha).1.1 j (by omega)
    rw [hseed]
    interval_cases j <;> decide
  · have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    rw [nz_eq_D]
    exact nz_le_index (Inventory.guards ha hv) (by omega) (hv.1 j)

private theorem two_mul_sum_Ico_succ (n : ℕ) (hn : 1 ≤ n) :
    2 * ∑ i ∈ Finset.Ico 1 n, (i + 1) = (n - 1) * (n + 2) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k), Nat.mul_add, ih (by omega)]
      have : (k - 1) * (k + 2) + 2 * (k + 1) = k * (k + 3) := by
        cases k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      simpa [Nat.add_sub_cancel] using this

/-- Unconditional quadratic ceiling on queue nonzero digits plus cumulative
nonzero-digit deficits: `2 * (nz r + ∑ i < n, nzDeficit (a i) (a (i + 1))) ≤ (n - 1) * (n + 2)`. -/
theorem queue_nz_plus_deficit_le_quad {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    2 * (nz r + ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1))) ≤
      (n - 1) * (n + 2) := by
  rw [queue_nz_conservation ha hn lag, ← two_mul_sum_Ico_succ n (by omega)]
  exact Nat.mul_le_mul_left 2
    (Finset.sum_le_sum (fun i _ => greedy_nz_le_index_all ha i))

theorem queue_nz_le_quad {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    2 * nz r ≤ (n - 1) * (n + 2) := by
  have h := queue_nz_plus_deficit_le_quad ha hn lag
  omega

theorem queue_deficit_le_quad {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    2 * ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) ≤ (n - 1) * (n + 2) := by
  obtain ⟨r, lag, _, _⟩ := lag_large ha (n := n + 1) (by omega)
  have h := queue_nz_plus_deficit_le_quad ha hn lag
  omega

private theorem digitSum_le_nine_mul_nz (x : ℕ) : digitSum x ≤ 9 * nz x := by
  have haux : ∀ l : List ℕ, (∀ d ∈ l, d ≤ 9) → l.sum ≤ 9 * (l.filter (· ≠ 0)).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons d t ih =>
      have hd : d ≤ 9 := hl d (List.mem_cons_self ..)
      have ht := ih (fun c hc => hl c (List.mem_cons_of_mem d hc))
      by_cases h0 : d = 0
      · subst h0
        simp only [List.sum_cons, Nat.zero_add, List.filter_cons, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ht
      · rw [List.filter_cons, if_pos (decide_eq_true h0)]
        simp only [List.sum_cons, List.length_cons]
        omega
  unfold digitSum nz
  exact haux (Nat.digits 10 x) (fun d hd => by
    have := Nat.digits_lt_base (by decide : 1 < 10) hd; omega)

/-- Unconditional quadratic ceiling on queue digit sum plus cumulative Kummer carries:
`2 * (digitSum r + 9 * ∑ i < n, carries (a i) (a (i + 1))) ≤ 9 * (n - 1) * (n + 2)`. -/
theorem queue_digitSum_plus_carries_le_quad {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    2 * (digitSum r + 9 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1))) ≤
      9 * ((n - 1) * (n + 2)) := by
  rw [queue_digitSum_conservation ha hn lag, ← two_mul_sum_Ico_succ n (by omega)]
  have hsum : ∑ i ∈ Finset.Ico 1 n, digitSum (a i) ≤
      9 * ∑ i ∈ Finset.Ico 1 n, (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact (digitSum_le_nine_mul_nz (a i)).trans
      (Nat.mul_le_mul_left 9 (greedy_nz_le_index_all ha i))
  calc
    2 * ∑ i ∈ Finset.Ico 1 n, digitSum (a i)
        ≤ 2 * (9 * ∑ i ∈ Finset.Ico 1 n, (i + 1)) := Nat.mul_le_mul_left 2 hsum
    _ = 9 * (2 * ∑ i ∈ Finset.Ico 1 n, (i + 1)) := by ring

/-- Unconditional quadratic ceiling on cumulative base-10 carries in the first
`n` adjacent sums of A301743. -/
theorem queue_carries_le_quad {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    2 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤ (n - 1) * (n + 2) := by
  obtain ⟨r, lag, _, _⟩ := lag_large ha (n := n + 1) (by omega)
  have h := queue_digitSum_plus_carries_le_quad ha hn lag
  omega

/-! ### Zero-carry overflow law and carry/linear-descent dichotomy -/

private theorem digitSum_add_lt_of_overflow (m : ℕ) :
    ∀ x y : ℕ, x < 10 ^ m → y < 10 ^ m → 10 ^ m ≤ x + y →
      digitSum (x + y) < digitSum x + digitSum y := by
  induction m with
  | zero =>
    intro x y hx hy hge
    simp at hx hy hge
    omega
  | succ m ih =>
    intro x y hx hy hge
    by_cases hunit : 10 ≤ x % 10 + y % 10
    · have hc : 1 ≤ carries x y := carries_pos_of_unit_carry (v := 0) (by simp) (by simp) hunit
      have hk := kummer_carries x y
      omega
    · have hq : (x + y) / 10 = x / 10 + y / 10 := by omega
      have hr : (x + y) % 10 = x % 10 + y % 10 := by omega
      have hxm : x / 10 < 10 ^ m := by rw [pow_succ] at hx; omega
      have hym : y / 10 < 10 ^ m := by rw [pow_succ] at hy; omega
      have hgm : 10 ^ m ≤ x / 10 + y / 10 := by rw [pow_succ] at hge; omega
      have hlt := ih (x / 10) (y / 10) hxm hym hgm
      rw [digitSum_div_add_mod (x + y), digitSum_div_add_mod x, digitSum_div_add_mod y, hq, hr]
      omega

/-- Any decimal length overflow `max |D x| |D y| < |D (x + y)|` forces at least
one base-10 carry (`1 ≤ carries x y`). -/
theorem carries_pos_of_len_gt_max {x y : ℕ}
    (hov : max (D x).length (D y).length < (D (x + y)).length) :
    1 ≤ carries x y := by
  let m := max (D x).length (D y).length
  have hx : x < 10 ^ m := by
    have h1 : x < 10 ^ (D x).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) x).mp le_rfl
    exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_left _ _))
  have hy : y < 10 ^ m := by
    have h1 : y < 10 ^ (D y).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) y).mp le_rfl
    exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_right _ _))
  have hge : 10 ^ m ≤ x + y := by
    have h1 : m < (Nat.digits 10 (x + y)).length := by
      have hm : m < (D (x + y)).length := hov
      simpa only [D, List.length_reverse] using hm
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) (x + y)).mp h1
  have hlt := digitSum_add_lt_of_overflow m x y hx hy hge
  have hk := kummer_carries x y
  omega

/-- Zero base-10 carries imply exact no-overflow length: `|D (x + y)| = max |D x| |D y|`. -/
theorem len_add_eq_max_of_carries_zero {x y : ℕ} (hc : carries x y = 0) :
    (D (x + y)).length = max (D x).length (D y).length := by
  have hle : (D (x + y)).length ≤ max (D x).length (D y).length := by
    by_contra! hgt
    have hpos := carries_pos_of_len_gt_max hgt
    omega
  have hge1 : (D x).length ≤ (D (x + y)).length := len_mono (Nat.le_add_right x y)
  have hge2 : (D y).length ≤ (D (x + y)).length := len_mono (Nat.le_add_left y x)
  omega

/-- If A301743 had no carries past index `N`, then cumulative digit-length descents
would have to grow at least linearly with slope `1 / 9`. -/
theorem no_late_carries_linear_descents {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N rN : ℕ} (hN : 11 ≤ N) (lagN : Lag a (N + 1) rN)
    (hzero : ∀ i ≥ N, carries (a i) (a (i + 1)) = 0) :
    ∀ n ≥ N,
      n - 1 ≤ 9 * ((D rN).length +
        ∑ i ∈ Finset.Ico N n, ((D (a i)).length - (D (a (i + 1))).length)) +
        9 * ∑ i ∈ Finset.range N, carries (a i) (a (i + 1)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  intro n hn
  obtain ⟨rn, lagn, _, _⟩ := lag_large ha (n := n + 1) (by omega)
  have hcons := queue_digitSum_conservation ha (by omega : 11 ≤ n) lagn
  have hsum_ge : n - 1 ≤ ∑ i ∈ Finset.Ico 1 n, digitSum (a i) := by
    calc
      n - 1 = (Finset.Ico 1 n).card := by simp
      _ = ∑ _i ∈ Finset.Ico 1 n, 1 := by simp
      _ ≤ ∑ i ∈ Finset.Ico 1 n, digitSum (a i) :=
        Finset.sum_le_sum (fun i _ => digitSum_pos (hv.1 i))
  have hcarries : ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) =
      ∑ i ∈ Finset.range N, carries (a i) (a (i + 1)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hn]
    have hz : ∑ i ∈ Finset.Ico N n, carries (a i) (a (i + 1)) = 0 :=
      Finset.sum_eq_zero (fun i hi => hzero i (Finset.mem_Ico.mp hi).1)
    omega
  have hds_le : digitSum rn ≤ 9 * (D rn).length := digitSum_le_nine_mul_len rn
  have htelN := queue_length_telescoping ha hN lagN
  have hteln := queue_length_telescoping ha (by omega : 11 ≤ n) lagn
  rw [← Finset.sum_range_add_sum_Ico _ hn] at hteln
  have hdesc : ∑ i ∈ Finset.Ico N n,
      ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) =
      ∑ i ∈ Finset.Ico N n, ((D (a i)).length - (D (a (i + 1))).length) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hmax := len_add_eq_max_of_carries_zero (hzero i (Finset.mem_Ico.mp hi).1)
    rw [hmax]
    omega
  rw [hdesc] at hteln
  have hlen_rn : (D rn).length = (D rN).length +
      ∑ i ∈ Finset.Ico N n, ((D (a i)).length - (D (a (i + 1))).length) := by omega
  omega

/-- Unconditional carry / linear-descent dichotomy for A301743: either base-10
carries occur infinitely often, or cumulative digit-length descents grow linearly. -/
theorem greedy_infinitely_many_carries_or_linear_descents {a : ℕ → ℕ}
    (ha : IsLexEarliest a) :
    (∀ N, ∃ i ≥ N, 1 ≤ carries (a i) (a (i + 1))) ∨
    (∃ C, ∀ n, n ≤ 9 * (∑ i ∈ Finset.range n,
      ((D (a i)).length - (D (a (i + 1))).length)) + C) := by
  by_cases h : ∀ N, ∃ i ≥ N, 1 ≤ carries (a i) (a (i + 1))
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨N0, hN0⟩ := h
    let N := max 11 N0
    have hzero : ∀ i ≥ N, carries (a i) (a (i + 1)) = 0 := by
      intro i hi
      have hlt := hN0 i ((le_max_right 11 N0).trans hi)
      omega
    obtain ⟨rN, lagN, _, _⟩ := lag_large ha (n := N + 1) (by omega)
    refine ⟨N + 1 + 9 * (D rN).length +
      9 * ∑ i ∈ Finset.range N, carries (a i) (a (i + 1)), ?_⟩
    intro n
    by_cases hn : n < N
    · omega
    · have hlin := no_late_carries_linear_descents ha (le_max_left 11 N0) lagN hzero n (by omega)
      have hsub : ∑ i ∈ Finset.Ico N n, ((D (a i)).length - (D (a (i + 1))).length) ≤
          ∑ i ∈ Finset.range n, ((D (a i)).length - (D (a (i + 1))).length) := by
        rw [← Finset.sum_range_add_sum_Ico _ (show N ≤ n by omega)]
        omega
      dsimp only [N] at hsub ⊢
      omega

/-! ### Exact prefix-loss complement bound (`|B n| + |A n| ≤ 10^n`) -/

private theorem strip_pow10 {P : ℕ → Prop} (closed : ∀ x, P x → P (x / 10))
    {x : ℕ} (hx : P x) (t : ℕ) : P (x / 10 ^ t) := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact closed _ ih

private theorem nine_mul_sum_pow10 (n : ℕ) :
    9 * ∑ d ∈ Finset.range n, 10 ^ d = 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ]
    have hpos : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    omega

private theorem card_filter_add_neg (s : Finset ℕ) (P : ℕ → Prop) :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  have hdisj : Disjoint (s.filter P) (s.filter (fun x => ¬ P x)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hunion : s.filter P ∪ s.filter (fun x => ¬ P x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hp : P x <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Exact complement inequality for failed one-digit left shifts in any
right-truncation-closed predicate `P`: `(B n).card + (A n).card ≤ 10^n`. -/
theorem loss_add_prefixes_le_pow (P : ℕ → Prop)
    (closed : ∀ x, P x → P (x / 10)) (n : ℕ) :
    let A := fun t => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (B n).card + (A n).card ≤ 10 ^ n := by
  intro A B
  let M := fun t => (Finset.range (10 ^ t)).filter (fun x => ¬ P x)
  have hAM : ∀ t, (A t).card + (M t).card = 10 ^ t := by
    intro t
    simpa [A, M] using card_filter_add_neg (Finset.range (10 ^ t)) P
  have hM_scale : ∀ d ≤ n, 10 ^ (n - d) * (M d).card ≤ (M n).card := by
    intro d hd
    let S := (M d) ×ˢ Finset.range (10 ^ (n - d))
    let f : ℕ × ℕ → ℕ := fun p => 10 ^ (n - d) * p.1 + p.2
    have hsub : S.image f ⊆ M n := by
      intro x hx
      obtain ⟨⟨r, z⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hr, hz⟩ := Finset.mem_product.mp hmem
      obtain ⟨hr_lt, hr_nP⟩ := Finset.mem_filter.mp hr
      have hr_lt' : r < 10 ^ d := Finset.mem_range.mp hr_lt
      have hz_lt : z < 10 ^ (n - d) := Finset.mem_range.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have h1 : 10 ^ (n - d) * (r + 1) ≤ 10 ^ (n - d) * 10 ^ d :=
          Nat.mul_le_mul_left _ hr_lt'
        rw [← pow_add, Nat.sub_add_cancel hd] at h1
        rw [Nat.mul_succ] at h1
        change 10 ^ (n - d) * r + z < 10 ^ n
        omega
      · intro hP
        have hdiv : (10 ^ (n - d) * r + z) / 10 ^ (n - d) = r := by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity),
            Nat.div_eq_of_lt hz_lt, Nat.zero_add]
        have hPr := strip_pow10 closed hP (n - d)
        rw [hdiv] at hPr
        exact hr_nP hPr
    have hinj : Set.InjOn f ↑S := by
      intro ⟨r1, z1⟩ h1 ⟨r2, z2⟩ h2 heq
      have hz1 : z1 < 10 ^ (n - d) := Finset.mem_range.mp (Finset.mem_product.mp h1).2
      have hz2 : z2 < 10 ^ (n - d) := Finset.mem_range.mp (Finset.mem_product.mp h2).2
      have hpow : 0 < 10 ^ (n - d) := by positivity
      have hq1 : f (r1, z1) / 10 ^ (n - d) = r1 := by
        dsimp [f]; rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hz1, Nat.zero_add]
      have hq2 : f (r2, z2) / 10 ^ (n - d) = r2 := by
        dsimp [f]; rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hz2, Nat.zero_add]
      have hr : r1 = r2 := by rw [← hq1, heq, hq2]
      have hz : z1 = z2 := by
        dsimp [f] at heq
        rw [hr] at heq
        omega
      exact Prod.ext hr hz
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hcard
    simpa [S, Finset.card_product, Finset.card_range, Nat.mul_comm] using hcard
  have hB_le : (B n).card ≤ 9 * ∑ d ∈ Finset.range n, (M d).card := by
    let F := (Finset.range n).biUnion (fun d =>
      (Finset.Ico 1 10 ×ˢ M d).image (fun p => p.1 * 10 ^ d + p.2))
    have hsub : B n ⊆ F := by
      intro y hy
      obtain ⟨hyA, d, hd_hi, hnotP⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy_lt, hyP⟩ := Finset.mem_filter.mp hyA
      have hy_lt' : y < 10 ^ n := Finset.mem_range.mp hy_lt
      have hd_lo : 10 ^ d ≤ y := by
        by_contra! hlt
        rw [Nat.mod_eq_of_lt hlt] at hnotP
        exact hnotP hyP
      have hd_lt_n : d < n := by
        by_contra! hge
        have := (Nat.pow_le_pow_right (by decide : 0 < 10) hge).trans hd_lo
        omega
      refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd_lt_n, ?_⟩
      have hc1 : 1 ≤ y / 10 ^ d :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd_lo)
      have hc10 : y / 10 ^ d < 10 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ'] at hd_hi; exact hd_hi)
      refine Finset.mem_image.mpr ⟨(y / 10 ^ d, y % 10 ^ d),
        Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hc10⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y (by positivity)), hnotP⟩⟩, ?_⟩
      have := Nat.div_add_mod y (10 ^ d)
      rw [Nat.mul_comm] at this
      exact this
    calc
      (B n).card ≤ F.card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.range n,
          ((Finset.Ico 1 10 ×ˢ M d).image (fun p => p.1 * 10 ^ d + p.2)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.range n, 9 * (M d).card := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        exact Finset.card_image_le.trans (by rw [Finset.card_product, Nat.card_Ico])
      _ = 9 * ∑ d ∈ Finset.range n, (M d).card := (Finset.mul_sum ..).symm
  have hmul : 10 ^ n * (B n).card ≤ (10 ^ n - 1) * (M n).card := by
    calc
      10 ^ n * (B n).card
          ≤ 10 ^ n * (9 * ∑ d ∈ Finset.range n, (M d).card) := Nat.mul_le_mul_left _ hB_le
      _ = 9 * ∑ d ∈ Finset.range n, 10 ^ n * (M d).card := by
        rw [Nat.mul_left_comm, Finset.mul_sum]
      _ ≤ 9 * ∑ d ∈ Finset.range n, 10 ^ d * (M n).card := by
        refine Nat.mul_le_mul_left 9 (Finset.sum_le_sum (fun d hd => ?_))
        have hdn : d ≤ n := (Finset.mem_range.mp hd).le
        calc
          10 ^ n * (M d).card = 10 ^ d * (10 ^ (n - d) * (M d).card) := by
            rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hdn]
          _ ≤ 10 ^ d * (M n).card := Nat.mul_le_mul_left _ (hM_scale d hdn)
      _ = (9 * ∑ d ∈ Finset.range n, 10 ^ d) * (M n).card := by
        rw [← Finset.sum_mul, Nat.mul_assoc]
      _ = (10 ^ n - 1) * (M n).card := by rw [nine_mul_sum_pow10]
  have hle_M : (B n).card ≤ (M n).card := by
    have hpow : 0 < 10 ^ n := by positivity
    have h1 : 10 ^ n * (B n).card ≤ 10 ^ n * (M n).card :=
      hmul.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact Nat.le_of_mul_le_mul_left h1 hpow
  have := hAM n
  omega

/-- Strict complement inequality: whenever at least one `n`-digit value is missing
from `P`, `(B n).card + (A n).card < 10^n`. -/
theorem loss_add_prefixes_lt_pow (P : ℕ → Prop)
    (closed : ∀ x, P x → P (x / 10)) (n : ℕ)
    (hmiss : ((Finset.range (10 ^ n)).filter P).card < 10 ^ n) :
    let A := fun t => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (B n).card + (A n).card < 10 ^ n := by
  intro A B
  let M := fun t => (Finset.range (10 ^ t)).filter (fun x => ¬ P x)
  have hAM : ∀ t, (A t).card + (M t).card = 10 ^ t := by
    intro t
    simpa [A, M] using card_filter_add_neg (Finset.range (10 ^ t)) P
  have hMpos : 0 < (M n).card := by
    have h := hAM n
    change (A n).card < 10 ^ n at hmiss
    omega
  have hM_scale : ∀ d ≤ n, 10 ^ (n - d) * (M d).card ≤ (M n).card := by
    intro d hd
    let S := (M d) ×ˢ Finset.range (10 ^ (n - d))
    let f : ℕ × ℕ → ℕ := fun p => 10 ^ (n - d) * p.1 + p.2
    have hsub : S.image f ⊆ M n := by
      intro x hx
      obtain ⟨⟨r, z⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hr, hz⟩ := Finset.mem_product.mp hmem
      obtain ⟨hr_lt, hr_nP⟩ := Finset.mem_filter.mp hr
      have hr_lt' : r < 10 ^ d := Finset.mem_range.mp hr_lt
      have hz_lt : z < 10 ^ (n - d) := Finset.mem_range.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have h1 : 10 ^ (n - d) * (r + 1) ≤ 10 ^ (n - d) * 10 ^ d :=
          Nat.mul_le_mul_left _ hr_lt'
        rw [← pow_add, Nat.sub_add_cancel hd, Nat.mul_succ] at h1
        change 10 ^ (n - d) * r + z < 10 ^ n
        omega
      · intro hP
        have hdiv : (10 ^ (n - d) * r + z) / 10 ^ (n - d) = r := by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity),
            Nat.div_eq_of_lt hz_lt, Nat.zero_add]
        have hPr := strip_pow10 closed hP (n - d)
        rw [hdiv] at hPr
        exact hr_nP hPr
    have hinj : Set.InjOn f ↑S := by
      intro ⟨r1, z1⟩ h1 ⟨r2, z2⟩ h2 heq
      have hz1 : z1 < 10 ^ (n - d) := Finset.mem_range.mp (Finset.mem_product.mp h1).2
      have hz2 : z2 < 10 ^ (n - d) := Finset.mem_range.mp (Finset.mem_product.mp h2).2
      have hpow : 0 < 10 ^ (n - d) := by positivity
      have hq1 : f (r1, z1) / 10 ^ (n - d) = r1 := by
        dsimp [f]; rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hz1, Nat.zero_add]
      have hq2 : f (r2, z2) / 10 ^ (n - d) = r2 := by
        dsimp [f]; rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hz2, Nat.zero_add]
      have hr : r1 = r2 := by rw [← hq1, heq, hq2]
      have hz : z1 = z2 := by dsimp [f] at heq; rw [hr] at heq; omega
      exact Prod.ext hr hz
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hcard
    simpa [S, Finset.card_product, Finset.card_range, Nat.mul_comm] using hcard
  have hB_le : (B n).card ≤ 9 * ∑ d ∈ Finset.range n, (M d).card := by
    let F := (Finset.range n).biUnion (fun d =>
      (Finset.Ico 1 10 ×ˢ M d).image (fun p => p.1 * 10 ^ d + p.2))
    have hsub : B n ⊆ F := by
      intro y hy
      obtain ⟨hyA, d, hd_hi, hnotP⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy_lt, hyP⟩ := Finset.mem_filter.mp hyA
      have hy_lt' : y < 10 ^ n := Finset.mem_range.mp hy_lt
      have hd_lo : 10 ^ d ≤ y := by
        by_contra! hlt
        rw [Nat.mod_eq_of_lt hlt] at hnotP
        exact hnotP hyP
      have hd_lt_n : d < n := by
        by_contra! hge
        have := (Nat.pow_le_pow_right (by decide : 0 < 10) hge).trans hd_lo
        omega
      refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd_lt_n, ?_⟩
      have hc1 : 1 ≤ y / 10 ^ d :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd_lo)
      have hc10 : y / 10 ^ d < 10 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ'] at hd_hi; exact hd_hi)
      refine Finset.mem_image.mpr ⟨(y / 10 ^ d, y % 10 ^ d),
        Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hc10⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y (by positivity)), hnotP⟩⟩, ?_⟩
      have := Nat.div_add_mod y (10 ^ d)
      rw [Nat.mul_comm] at this
      exact this
    calc
      (B n).card ≤ F.card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.range n,
          ((Finset.Ico 1 10 ×ˢ M d).image (fun p => p.1 * 10 ^ d + p.2)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.range n, 9 * (M d).card := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        exact Finset.card_image_le.trans (by rw [Finset.card_product, Nat.card_Ico])
      _ = 9 * ∑ d ∈ Finset.range n, (M d).card := (Finset.mul_sum ..).symm
  have hmul : 10 ^ n * (B n).card ≤ (10 ^ n - 1) * (M n).card := by
    calc
      10 ^ n * (B n).card
          ≤ 10 ^ n * (9 * ∑ d ∈ Finset.range n, (M d).card) := Nat.mul_le_mul_left _ hB_le
      _ = 9 * ∑ d ∈ Finset.range n, 10 ^ n * (M d).card := by
        rw [Nat.mul_left_comm, Finset.mul_sum]
      _ ≤ 9 * ∑ d ∈ Finset.range n, 10 ^ d * (M n).card := by
        refine Nat.mul_le_mul_left 9 (Finset.sum_le_sum (fun d hd => ?_))
        have hdn : d ≤ n := (Finset.mem_range.mp hd).le
        calc
          10 ^ n * (M d).card = 10 ^ d * (10 ^ (n - d) * (M d).card) := by
            rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hdn]
          _ ≤ 10 ^ d * (M n).card := Nat.mul_le_mul_left _ (hM_scale d hdn)
      _ = (9 * ∑ d ∈ Finset.range n, 10 ^ d) * (M n).card := by
        rw [← Finset.sum_mul, Nat.mul_assoc]
      _ = (10 ^ n - 1) * (M n).card := by rw [nine_mul_sum_pow10]
  have hlt_M : (B n).card < (M n).card := by
    have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    have hstrict : (10 ^ n - 1) * (M n).card < 10 ^ n * (M n).card :=
      Nat.mul_lt_mul_of_pos_right (by omega) hMpos
    exact Nat.lt_of_mul_lt_mul_left (hmul.trans_lt hstrict)
  have := hAM n
  omega

/-- Direct bridge to `Window.H2`: asymptotic decimal density `1` of post-seed
prefixes immediately implies `OMA.R_oeis_a301743_R1_H2_R1_H2_R1.H2`. -/
theorem density_one_implies_window_h2
    (hdens : ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
      let P := fun x : ℕ => ∃ i ≥ 12, D x <+: D (a i)
      let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
      ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (10 ^ n - (A n).card) ≤ (A n).card) :
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.H2 := by
  intro a ha hv P A B L
  have hclosed : ∀ x, P x → P (x / 10) := by
    intro x ⟨i, hi, hpre⟩
    refine ⟨i, hi, ?_⟩
    by_cases hq : x / 10 = 0
    · simp [hq]
    · have hx : x = x % 10 + 10 * (x / 10) := (Nat.mod_add_div x 10).symm
      have hd := Nat.digits_add 10 (by decide) (x % 10) (x / 10)
        (Nat.mod_lt x (by decide)) (Or.inr hq)
      rw [← hx] at hd
      have hsub : (Nat.digits 10 (x / 10)).reverse <+: (Nat.digits 10 x).reverse := by
        rw [hd, List.reverse_cons]
        exact List.prefix_append _ _
      exact hsub.trans hpre
  obtain ⟨N, hN⟩ := hdens a ha hv L
  refine ⟨N, ?_⟩
  intro n hn
  have hcomp : (B n).card + (A n).card ≤ 10 ^ n := loss_add_prefixes_le_pow P hclosed n
  have hle : (B n).card ≤ 10 ^ n - (A n).card := by omega
  exact (Nat.mul_le_mul_left L hle).trans (hN n hn)

end Sum301.QueueBounds
