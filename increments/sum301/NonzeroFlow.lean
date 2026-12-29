import QueueCarry

/-!
# Nonzero-digit conservation, Kummer carry balance, and mod-9 queue invariant
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Proves two exact unconditional conservation laws for the A301743 greedy queue
remainder `r` at every index `n ≥ 11`:
1. `nz r + ∑ i < n, nzDeficit (a i) (a (i + 1)) = ∑ i ∈ Ico 1 n, nz (a i)`,
   where `nzDeficit x y = nz x + nz y - nz (x + y) ≥ 0` is the exact nonzero-digit
   collision deficit (positive on every same-valuation non-overflowing pair and
   on every 9-carry or double-nonzero carry step).
2. `digitSum r + 9 * ∑ i < n, carries (a i) (a (i + 1)) = ∑ i ∈ Ico 1 n, digitSum (a i)`,
   together with the exact mod-9 queue invariant `r % 9 = (∑ i ∈ Ico 1 n, a i) % 9`.
-/

namespace Sum301.NonzeroFlow
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead Sum301.QueueCarry
open scoped Classical

/-- Number of nonzero base-10 digits of `x`. -/
def nz (x : ℕ) : ℕ := ((Nat.digits 10 x).filter (· ≠ 0)).length

/-- Sum of base-10 digits of `x`. -/
def digitSum (x : ℕ) : ℕ := (Nat.digits 10 x).sum

/-- Nonzero-digit collision deficit `nz x + nz y - nz (x + y)`. -/
def nzDeficit (x y : ℕ) : ℕ := nz x + nz y - nz (x + y)

/-- Total base-10 carries in the addition `x + y` (Kummer's formula). -/
def carries (x y : ℕ) : ℕ := (digitSum x + digitSum y - digitSum (x + y)) / 9

theorem nz_eq_D (x : ℕ) : nz x = ((D x).filter (· ≠ 0)).length := by
  unfold nz D
  rw [List.filter_reverse, List.length_reverse]

theorem digitSum_eq_D (x : ℕ) : digitSum x = (D x).sum := by
  unfold digitSum D
  rw [List.sum_reverse]

theorem nz_zero : nz 0 = 0 := by simp [nz]

theorem digitSum_zero : digitSum 0 = 0 := by simp [digitSum]

theorem nz_pos {x : ℕ} (hx : 0 < x) : 0 < nz x := by
  rw [nz_eq_D]
  obtain ⟨d, t, hd, hne⟩ := starts hx
  rw [hd, List.filter_cons]
  simp [hne]

theorem nz_le_digitSum (x : ℕ) : nz x ≤ digitSum x := by
  have haux : ∀ l : List ℕ, (l.filter (· ≠ 0)).length ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons d t ih =>
      by_cases hd : d = 0
      · subst hd; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.sum_cons, Nat.zero_add]; exact ih
      · rw [List.filter_cons, if_pos (decide_eq_true hd)]
        simp only [List.length_cons, List.sum_cons]
        omega
  exact haux (Nat.digits 10 x)

theorem digitSum_pos {x : ℕ} (hx : 0 < x) : 0 < digitSum x :=
  lt_of_lt_of_le (nz_pos hx) (nz_le_digitSum x)

theorem digitSum_le_nine_mul_len (x : ℕ) : digitSum x ≤ 9 * (D x).length := by
  rw [digitSum_eq_D]
  have hlt : ∀ d ∈ D x, d ≤ 9 := by
    intro d hd
    have h10 : d < 10 := Nat.digits_lt_base (by decide : 1 < 10)
      (by simpa [D] using hd : d ∈ Nat.digits 10 x)
    omega
  have haux : ∀ l : List ℕ, (∀ d ∈ l, d ≤ 9) → l.sum ≤ 9 * l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons d t ih =>
      simp only [List.sum_cons, List.length_cons]
      have hd : d ≤ 9 := hl d (List.mem_cons_self ..)
      have ht : t.sum ≤ 9 * t.length := ih (fun a ha => hl a (List.mem_cons_of_mem d ha))
      omega
  exact haux (D x) hlt

theorem nz_div_add_mod (x : ℕ) :
    nz x = nz (x / 10) + if x % 10 = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst hx; simp [nz]
  · rw [nz, Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx), List.filter_cons]
    by_cases hm : x % 10 = 0
    · simp [hm, nz]
    · simp [hm, nz, Nat.add_comm]

theorem digitSum_div_add_mod (x : ℕ) :
    digitSum x = digitSum (x / 10) + x % 10 := by
  by_cases hx : x = 0
  · subst hx; simp [digitSum]
  · rw [digitSum, Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx), List.sum_cons]
    simp [digitSum, Nat.add_comm]

theorem nz_mul_ten (x : ℕ) : nz (10 * x) = nz x := by
  rw [nz_div_add_mod]
  have hdiv : 10 * x / 10 = x := Nat.mul_div_cancel_left x (by decide : 0 < 10)
  have hmod : 10 * x % 10 = 0 := Nat.mul_mod_right 10 x
  simp [hdiv, hmod]

theorem nz_mul_pow_ten (x t : ℕ) : nz (10^t * x) = nz x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, nz_mul_ten, ih]

theorem digitSum_mul_ten (x : ℕ) : digitSum (10 * x) = digitSum x := by
  rw [digitSum_div_add_mod]
  have hdiv : 10 * x / 10 = x := Nat.mul_div_cancel_left x (by decide : 0 < 10)
  have hmod : 10 * x % 10 = 0 := Nat.mul_mod_right 10 x
  simp [hdiv, hmod]

theorem digitSum_mul_pow_ten (x t : ℕ) : digitSum (10^t * x) = digitSum x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, digitSum_mul_ten, ih]

theorem digitSum_mod_nine (x : ℕ) : digitSum x % 9 = x % 9 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst hx; simp [digitSum]
    · rw [digitSum_div_add_mod]
      have hlt : x / 10 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)
      have hih := ih (x / 10) hlt
      omega

/-- Carry-weighted base-10 nonzero-digit subadditivity: for all `x, y` and `c ≤ 1`,
`nz (x + y + c) ≤ nz x + nz y + c`. -/
theorem nz_add_carry_le (x y c : ℕ) (hc : c ≤ 1) :
    nz (x + y + c) ≤ nz x + nz y + c := by
  generalize hn : x + y = n
  induction n using Nat.strong_induction_on generalizing x y c with
  | h n ih =>
    rw [← hn]
    by_cases hxy : x + y = 0
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx hy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> decide
    · have hdiv_lt : x / 10 + y / 10 < n := by omega
      let s := x % 10 + y % 10 + c
      let c' := s / 10
      have hc' : c' ≤ 1 := by dsimp [c', s]; omega
      have hq : (x + y + c) / 10 = x / 10 + y / 10 + c' := by dsimp [c', s]; omega
      have hr : (x + y + c) % 10 = s % 10 := by dsimp [s]; omega
      have hih := ih (x / 10 + y / 10) hdiv_lt (x / 10) (y / 10) c' hc' rfl
      rw [nz_div_add_mod (x + y + c), nz_div_add_mod x, nz_div_add_mod y, hq, hr]
      dsimp only [c', s] at hih ⊢
      split_ifs <;> omega

theorem nz_add_le (x y : ℕ) : nz (x + y) ≤ nz x + nz y := by
  simpa using nz_add_carry_le x y 0 (by decide)

theorem nz_add_eq (x y : ℕ) : nz (x + y) + nzDeficit x y = nz x + nz y :=
  Nat.add_sub_of_le (nz_add_le x y)

theorem nzDeficit_mul_pow_ten (x y t : ℕ) :
    nzDeficit (10^t * x) (10^t * y) = nzDeficit x y := by
  unfold nzDeficit
  rw [← Nat.mul_add, nz_mul_pow_ten, nz_mul_pow_ten, nz_mul_pow_ten]

/-- Any two summands sharing the same trailing-zero valuation `v` whose last
nonzero digits satisfy `d1 + d2 ≤ 10` incur a nonzero-digit deficit `≥ 1`. -/
theorem nzDeficit_of_same_val_no_overflow {x y v b1 b2 : ℕ}
    (hx : x = 10^v * b1) (hy : y = 10^v * b2)
    (h1 : b1 % 10 ≠ 0) (h2 : b2 % 10 ≠ 0)
    (hle : b1 % 10 + b2 % 10 ≤ 10) :
    1 ≤ nzDeficit x y := by
  rw [hx, hy, nzDeficit_mul_pow_ten]
  unfold nzDeficit
  have hle_nz := nz_add_le b1 b2
  rw [nz_div_add_mod b1, nz_div_add_mod b2, nz_div_add_mod (b1 + b2)]
  simp only [h1, h2, ↓reduceIte]
  rcases hle.lt_or_eq with hlt | heq
  · have hq : (b1 + b2) / 10 = b1 / 10 + b2 / 10 := by omega
    have hr : (b1 + b2) % 10 ≠ 0 := by omega
    rw [hq]; simp only [hr, ↓reduceIte]
    have hsub := nz_add_le (b1 / 10) (b2 / 10)
    omega
  · have hq : (b1 + b2) / 10 = b1 / 10 + b2 / 10 + 1 := by omega
    have hr : (b1 + b2) % 10 = 0 := by omega
    rw [hq]; simp only [hr, ↓reduceIte]
    have hsub := nz_add_carry_le (b1 / 10) (b2 / 10) 1 le_rfl
    omega

/-- Even when `b1 % 10 + b2 % 10 ≥ 10`, if the next higher digit place either
has both digits nonzero or has a `9` (propagating the carry), `nzDeficit ≥ 1`. -/
theorem nzDeficit_pos_of_carry_overlap {x y v b1 b2 : ℕ}
    (hx : x = 10^v * b1) (hy : y = 10^v * b2)
    (h1 : b1 % 10 ≠ 0) (h2 : b2 % 10 ≠ 0)
    (hcarry : 10 ≤ b1 % 10 + b2 % 10)
    (hnext : (b1 / 10) % 10 = 9 ∨ (b2 / 10) % 10 = 9 ∨
      ((b1 / 10) % 10 ≠ 0 ∧ (b2 / 10) % 10 ≠ 0)) :
    1 ≤ nzDeficit x y := by
  rw [hx, hy, nzDeficit_mul_pow_ten]
  unfold nzDeficit
  have hle_nz := nz_add_le b1 b2
  have hq : (b1 + b2) / 10 = b1 / 10 + b2 / 10 + 1 := by omega
  have hnext_le : nz (b1 / 10 + b2 / 10 + 1) ≤ nz (b1 / 10) + nz (b2 / 10) := by
    let q1 := b1 / 10
    let q2 := b2 / 10
    change nz (q1 + q2 + 1) ≤ nz q1 + nz q2
    have hq' : (q1 + q2 + 1) / 10 = q1 / 10 + q2 / 10 + (q1 % 10 + q2 % 10 + 1) / 10 := by omega
    have hr' : (q1 + q2 + 1) % 10 = (q1 % 10 + q2 % 10 + 1) % 10 := by omega
    have hc' : (q1 % 10 + q2 % 10 + 1) / 10 ≤ 1 := by omega
    have hsub := nz_add_carry_le (q1 / 10) (q2 / 10) ((q1 % 10 + q2 % 10 + 1) / 10) hc'
    rw [nz_div_add_mod (q1 + q2 + 1), nz_div_add_mod q1, nz_div_add_mod q2, hq', hr']
    change q1 % 10 = 9 ∨ q2 % 10 = 9 ∨ (q1 % 10 ≠ 0 ∧ q2 % 10 ≠ 0) at hnext
    rcases hnext with h9 | h9 | ⟨hn1, hn2⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
  rw [nz_div_add_mod b1, nz_div_add_mod b2, nz_div_add_mod (b1 + b2), hq]
  simp only [h1, h2, ↓reduceIte]
  split_ifs <;> omega

/-- Carry-weighted digit-sum subadditivity: `digitSum (x + y + c) ≤ digitSum x + digitSum y + c`. -/
theorem digitSum_add_carry_le (x y c : ℕ) (hc : c ≤ 1) :
    digitSum (x + y + c) ≤ digitSum x + digitSum y + c := by
  generalize hn : x + y = n
  induction n using Nat.strong_induction_on generalizing x y c with
  | h n ih =>
    rw [← hn]
    by_cases hxy : x + y = 0
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx hy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> decide
    · have hdiv_lt : x / 10 + y / 10 < n := by omega
      let s := x % 10 + y % 10 + c
      let c' := s / 10
      have hc' : c' ≤ 1 := by dsimp [c', s]; omega
      have hq : (x + y + c) / 10 = x / 10 + y / 10 + c' := by dsimp [c', s]; omega
      have hr : (x + y + c) % 10 = s % 10 := by dsimp [s]; omega
      have hih := ih (x / 10 + y / 10) hdiv_lt (x / 10) (y / 10) c' hc' rfl
      rw [digitSum_div_add_mod (x + y + c), digitSum_div_add_mod x, digitSum_div_add_mod y, hq, hr]
      dsimp only [c', s] at hih ⊢
      omega

theorem digitSum_add_le (x y : ℕ) : digitSum (x + y) ≤ digitSum x + digitSum y := by
  simpa using digitSum_add_carry_le x y 0 (by decide)

theorem nine_dvd_digitSum_deficit (x y : ℕ) :
    9 ∣ (digitSum x + digitSum y - digitSum (x + y)) := by
  have hle := digitSum_add_le x y
  have h1 := digitSum_mod_nine x
  have h2 := digitSum_mod_nine y
  have h3 := digitSum_mod_nine (x + y)
  omega

/-- Kummer's base-10 carry identity: `digitSum (x + y) + 9 * carries x y = digitSum x + digitSum y`. -/
theorem kummer_carries (x y : ℕ) :
    digitSum (x + y) + 9 * carries x y = digitSum x + digitSum y := by
  unfold carries
  rw [Nat.mul_div_cancel' (nine_dvd_digitSum_deficit x y),
    Nat.add_sub_of_le (digitSum_add_le x y)]

/-- A carry at the units place (after stripping any common power of 10) guarantees `1 ≤ carries x y`. -/
theorem carries_pos_of_unit_carry {x y v b1 b2 : ℕ}
    (hx : x = 10^v * b1) (hy : y = 10^v * b2)
    (hcarry : 10 ≤ b1 % 10 + b2 % 10) :
    1 ≤ carries x y := by
  have hk := kummer_carries x y
  have hmul : digitSum (x + y) = digitSum (b1 + b2) := by
    rw [hx, hy, ← Nat.mul_add, digitSum_mul_pow_ten]
  have hmx : digitSum x = digitSum b1 := by rw [hx, digitSum_mul_pow_ten]
  have hmy : digitSum y = digitSum b2 := by rw [hy, digitSum_mul_pow_ten]
  rw [hmul, hmx, hmy] at hk
  rw [digitSum_div_add_mod (b1 + b2), digitSum_div_add_mod b1, digitSum_div_add_mod b2] at hk
  have hq : (b1 + b2) / 10 = b1 / 10 + b2 / 10 + 1 := by omega
  have hr : (b1 + b2) % 10 = b1 % 10 + b2 % 10 - 10 := by omega
  rw [hq, hr] at hk
  have hsub := digitSum_add_carry_le (b1 / 10) (b2 / 10) 1 le_rfl
  omega

theorem digitStr_nz_eq_sum (g : ℕ → ℕ) (n : ℕ) :
    ((digitStr g n).filter (· ≠ 0)).length = ∑ i ∈ Finset.range n, nz (g i) := by
  induction n with
  | zero => simp [digitStr]
  | succ k ih =>
    rw [step g k, nz_append, ih, Finset.sum_range_succ, nz_eq_D]

theorem digitStr_sum_eq_sum (g : ℕ → ℕ) (n : ℕ) :
    (digitStr g n).sum = ∑ i ∈ Finset.range n, digitSum (g i) := by
  induction n with
  | zero => simp [digitStr]
  | succ k ih =>
    rw [step g k, List.sum_append, ih, Finset.sum_range_succ, digitSum_eq_D]

private theorem sum_adj_split (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (f i + f (i + 1)) =
      (∑ i ∈ Finset.range (n + 1), f i) + ∑ i ∈ Finset.Ico 1 n, f i := by
  rw [Finset.sum_add_distrib]
  have hleft : ∑ i ∈ Finset.range n, f i = f 0 + ∑ i ∈ Finset.Ico 1 n, f i := by
    have hsplit := (Finset.sum_range_add_sum_Ico f hn).symm
    simpa [Finset.sum_range_one] using hsplit
  have hright : ∑ i ∈ Finset.range n, f (i + 1) = (∑ i ∈ Finset.Ico 1 n, f i) + f n := by
    have h1 : ∑ i ∈ Finset.range n, f (i + 1) = ∑ j ∈ Finset.Ico 1 (n + 1), f j := by
      simpa [Nat.add_comm] using (Finset.sum_Ico_add' f 0 n 1)
    rw [h1, Finset.sum_Ico_succ_top hn]
  have hfull : ∑ i ∈ Finset.range (n + 1), f i =
      f 0 + (∑ i ∈ Finset.Ico 1 n, f i) + f n := by
    rw [Finset.sum_range_succ, hleft]
  omega

/-- Exact unconditional nonzero-digit conservation law for A301743:
for every `n ≥ 11` and queue remainder `r` (`Lag a (n + 1) r`),
`nz r + ∑ i < n, nzDeficit (a i) (a (i + 1)) = ∑ i ∈ Ico 1 n, nz (a i)`. -/
theorem queue_nz_conservation {a : ℕ → ℕ} (_ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    nz r + ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) =
      ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
  have hlag_nz : ((digitStr (sums a) n).filter (· ≠ 0)).length =
      ((digitStr a (n + 1)).filter (· ≠ 0)).length + nz r := by
    have h : digitStr (sums a) n = digitStr a (n + 1) ++ D r := lag
    rw [h, nz_append, nz_eq_D]
  rw [digitStr_nz_eq_sum, digitStr_nz_eq_sum] at hlag_nz
  have hsum : ∑ i ∈ Finset.range n, nz (a i + a (i + 1)) +
      ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) =
      ∑ i ∈ Finset.range n, (nz (a i) + nz (a (i + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => nz_add_eq (a i) (a (i + 1)))
  have hsplit := sum_adj_split (fun i => nz (a i)) (by omega : 1 ≤ n)
  change ∑ i ∈ Finset.range n, nz (a i + a (i + 1)) =
      (∑ i ∈ Finset.range (n + 1), nz (a i)) + nz r at hlag_nz
  omega

/-- Exact stepwise nonzero-digit balance of the queue remainder:
`nz r2 + nzDeficit (a n) (a (n + 1)) = nz r1 + nz (a n)`. -/
theorem queue_nz_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r1 r2 : ℕ}
    (hn : 11 ≤ n) (lag1 : Lag a (n + 1) r1) (lag2 : Lag a (n + 2) r2) :
    nz r2 + nzDeficit (a n) (a (n + 1)) = nz r1 + nz (a n) := by
  have h1 := queue_nz_conservation ha hn lag1
  have h2 := queue_nz_conservation ha (by omega : 11 ≤ n + 1) lag2
  rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ n)] at h2
  omega

/-- Unconditional global overlap budget: cumulative nonzero-digit deficits up to
`n` are strictly less than `∑_{1 ≤ i < n} nz (a i)`. -/
theorem queue_nz_deficit_lt_sum {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) <
      ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
  obtain ⟨r, lag, hr, _⟩ := lag_large ha (n := n + 1) (by omega)
  have hcons := queue_nz_conservation ha hn lag
  have hr_pos : 0 < nz r := nz_pos (by omega)
  omega

/-- Unconditional linear conservation floor: for every `n ≥ 11` and `Lag a (n + 1) r`,
`n - 1 ≤ nz r + ∑ i < n, nzDeficit (a i) (a (i + 1))`. -/
theorem queue_nz_plus_deficit_ge {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    n - 1 ≤ nz r + ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  rw [queue_nz_conservation ha hn lag]
  calc
    n - 1 = (Finset.Ico 1 n).card := by simp
    _ = ∑ _i ∈ Finset.Ico 1 n, 1 := by simp
    _ ≤ ∑ i ∈ Finset.Ico 1 n, nz (a i) :=
      Finset.sum_le_sum (fun i _ => nz_pos (hv.1 i))

/-- Bounded-queue dichotomy: if the queue remainder never exceeds `C` nonzero digits,
then the fraction of adjacent pairs `(a i, a (i + 1))` with positive nonzero-digit
overlap deficit is uniformly bounded away from zero (`≥ (n - 1 - C) / (2 * C)`). -/
theorem bounded_nz_forces_linear_deficits {a : ℕ → ℕ} (ha : IsLexEarliest a) {C : ℕ}
    (hC : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → nz r ≤ C)
    (hC_terms : ∀ i, nz (a i) ≤ C) :
    ∀ n ≥ 11, n - 1 ≤ C + (2 * C) *
      ((Finset.range n).filter (fun i => 0 < nzDeficit (a i) (a (i + 1)))).card := by
  intro n hn
  obtain ⟨r, lag, _, _⟩ := lag_large ha (n := n + 1) (by omega)
  have hge := queue_nz_plus_deficit_ge ha hn lag
  have hrC := hC n hn r lag
  let P := (Finset.range n).filter (fun i => 0 < nzDeficit (a i) (a (i + 1)))
  have hsum_le : ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) ≤ (2 * C) * P.card := by
    have hzero : ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) =
        ∑ i ∈ P, nzDeficit (a i) (a (i + 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun i => 0 < nzDeficit (a i) (a (i + 1)))]
      have h0 : ∑ i ∈ (Finset.range n).filter (fun i => ¬ 0 < nzDeficit (a i) (a (i + 1))),
          nzDeficit (a i) (a (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hnot := (Finset.mem_filter.mp hi).2
        omega
      rw [h0, Nat.add_zero]
    rw [hzero]
    calc
      ∑ i ∈ P, nzDeficit (a i) (a (i + 1)) ≤ ∑ _i ∈ P, (2 * C) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := hC_terms i
        have h2 := hC_terms (i + 1)
        unfold nzDeficit; omega
      _ = (2 * C) * P.card := by simp [Nat.mul_comm]
  change n - 1 ≤ C + (2 * C) * P.card
  omega

/-- Exact unconditional Kummer carry conservation law for A301743:
for every `n ≥ 11` and `Lag a (n + 1) r`,
`digitSum r + 9 * ∑ i < n, carries (a i) (a (i + 1)) = ∑ i ∈ Ico 1 n, digitSum (a i)`. -/
theorem queue_digitSum_conservation {a : ℕ → ℕ} (_ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    digitSum r + 9 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) =
      ∑ i ∈ Finset.Ico 1 n, digitSum (a i) := by
  have hlag_sum : (digitStr (sums a) n).sum = (digitStr a (n + 1)).sum + digitSum r := by
    have h : digitStr (sums a) n = digitStr a (n + 1) ++ D r := lag
    rw [h, List.sum_append, digitSum_eq_D]
  rw [digitStr_sum_eq_sum, digitStr_sum_eq_sum] at hlag_sum
  have hsum : ∑ i ∈ Finset.range n, digitSum (a i + a (i + 1)) +
      9 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) =
      ∑ i ∈ Finset.range n, (digitSum (a i) + digitSum (a (i + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => kummer_carries (a i) (a (i + 1)))
  have hsplit := sum_adj_split (fun i => digitSum (a i)) (by omega : 1 ≤ n)
  change ∑ i ∈ Finset.range n, digitSum (a i + a (i + 1)) =
      (∑ i ∈ Finset.range (n + 1), digitSum (a i)) + digitSum r at hlag_sum
  omega

/-- Exact stepwise digit-sum and carry balance of the queue remainder:
`digitSum r2 + 9 * carries (a n) (a (n + 1)) = digitSum r1 + digitSum (a n)`. -/
theorem queue_digitSum_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r1 r2 : ℕ}
    (hn : 11 ≤ n) (lag1 : Lag a (n + 1) r1) (lag2 : Lag a (n + 2) r2) :
    digitSum r2 + 9 * carries (a n) (a (n + 1)) = digitSum r1 + digitSum (a n) := by
  have h1 := queue_digitSum_conservation ha hn lag1
  have h2 := queue_digitSum_conservation ha (by omega : 11 ≤ n + 1) lag2
  rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ n)] at h2
  omega

/-- Exact unconditional mod-9 invariant of the A301743 pending queue remainder:
for every `n ≥ 11` and `Lag a (n + 1) r`,
`r % 9 = (∑ i ∈ Finset.Ico 1 n, a i) % 9`. -/
theorem queue_mod_nine_invariant {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    r % 9 = (∑ i ∈ Finset.Ico 1 n, a i) % 9 := by
  have hcons := queue_digitSum_conservation ha hn lag
  have hr : digitSum r % 9 = r % 9 := digitSum_mod_nine r
  have hmod_sum : ∀ (S : Finset ℕ), (∑ i ∈ S, digitSum (a i)) % 9 = (∑ i ∈ S, a i) % 9 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
      have hx := digitSum_mod_nine (a x)
      omega
  have h1 := congrArg (· % 9) hcons
  rw [hmod_sum] at h1
  omega

/-- Unconditional global carry budget: `9 * ∑ i < n, carries (a i) (a (i + 1))`
is strictly less than `∑ i ∈ Ico 1 n, digitSum (a i)`. -/
theorem queue_carry_budget_lt {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    9 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) <
      ∑ i ∈ Finset.Ico 1 n, digitSum (a i) := by
  obtain ⟨r, lag, hr, _⟩ := lag_large ha (n := n + 1) (by omega)
  have hcons := queue_digitSum_conservation ha hn lag
  have hr_pos : 0 < digitSum r := digitSum_pos (by omega)
  omega

/-- Coupling the Kummer carry conservation law with the queue-length telescoping
identity: the sum of all digit sums up to `n` is bounded by `9` times the
cumulative carries plus `9` times the cumulative digit-length excess. -/
theorem queue_digitSum_length_bound {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, digitSum (a i) + 9 ≤
      9 * ∑ i ∈ Finset.range n,
        (carries (a i) (a (i + 1)) + ((D (a i + a (i + 1))).length - (D (a (i + 1))).length)) := by
  obtain ⟨r, lag, _, _⟩ := lag_large ha (n := n + 1) (by omega)
  have hcons := queue_digitSum_conservation ha hn lag
  have htel := queue_length_telescoping ha hn lag
  have hle := digitSum_le_nine_mul_len r
  rw [Finset.sum_add_distrib, Nat.mul_add]
  omega

end Sum301.NonzeroFlow
