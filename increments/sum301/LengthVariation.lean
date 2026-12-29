import ParentChain

/-!
# Exact decimal-length variation, top-carry / descent decomposition, and linear queue regimes
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Decomposes `QueueCarry.queue_length_telescoping` into exact decimal-length descents
(`lenDrop`), decimal-length ascents (`lenRise`), and binary top-digit overflow carries
(`topCarry ∈ {0, 1}`), establishing exact conservation identities and unconditional
dichotomies on OEIS A301743:

1. **Pointwise excess identity (`lenDrop_add_topCarry_eq_excess`, `topCarry_le_one`,
   `topCarry_eq_one_iff`)**:
   For all `x, y > 0`,
   `(D (x + y)).length - (D y).length = lenDrop x y + topCarry x y`,
   with `topCarry x y ≤ 1` and `topCarry x y = 1 ↔ 10 ^ max (D x).length (D y).length ≤ x + y`.
2. **Exact queue-length conservation laws (`queue_len_eq_drops_add_topCarries`,
   `queue_len_add_term_len_eq_rises_add_topCarries`, `queue_len_total_variation_exact`)**:
   For every `n ≥ 11` with `Lag a (n + 1) r`:
   - `(D r).length + 1 = ∑_{i < n} lenDrop (a i) (a (i+1)) + ∑_{i < n} topCarry (a i) (a (i+1))`,
   - `(D r).length + (D (a n)).length = ∑_{i < n} lenRise (a i) (a (i+1)) + ∑_{i < n} topCarry (a i) (a (i+1))`,
   - `2 * (D r).length + (D (a n)).length + 1 = TV_len(a, n) + 2 * ∑_{i < n} topCarry (a i) (a (i+1))`.
3. **Unconditional historical peak ceiling (`past_term_len_le_queue_add_curr`)**:
   For every `n ≥ 11` with `Lag a (n + 1) r` and every `i ≤ n`,
   `(D (a i)).length ≤ (D r).length + (D (a n)).length + 1`.
4. **Queue/term ceiling from cumulative length drops (`queue_len_le_n_add_drops`,
   `next_term_len_le_n_add_drops`, `bounded_avg_drops_implies_linear_queue_and_term`)**:
   For every `n ≥ 11` with `Lag a (n + 1) r`,
   `(D r).length + 1 ≤ n + ∑_{i < n} lenDrop (a i) (a (i+1))` and
   `(D (a (n + 1))).length ≤ n + ∑_{i < n} lenDrop (a i) (a (i+1))`.
   Hence super-linear growth of either `(D r).length` or `(D (a n)).length` requires
   super-linear cumulative decimal-length drops!
5. **Unconditional descent / top-carry dichotomies
   (`no_late_drops_implies_linear_len_and_inf_topCarries`,
   `no_late_topCarries_implies_inf_drops`,
   `greedy_infinitely_many_drops_or_linear_and_topCarries`)**:
   - Only finitely many strict length descents force linear `(D r).length` and `(D (a n)).length`
     (with slope 1) AND infinitely many top-digit overflow carries.
   - Only finitely many top-digit overflow carries force infinitely many strict length descents.
-/

namespace Sum301.LengthVariation
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.ExactFlow
open Sum301.ParentChain Sum301.Transport
open scoped Classical

/-- Strict decimal-length drop from `x` to `y`. -/
def lenDrop (x y : ℕ) : ℕ := (D x).length - (D y).length

/-- Strict decimal-length rise from `x` to `y`. -/
def lenRise (x y : ℕ) : ℕ := (D y).length - (D x).length

/-- Binary top-digit overflow carry indicator: `1` iff `|D(x + y)| > max |D x| |D y|`. -/
def topCarry (x y : ℕ) : ℕ := (D (x + y)).length - max (D x).length (D y).length

theorem lenDrop_add_topCarry_eq_excess (x y : ℕ) :
    lenDrop x y + topCarry x y = (D (x + y)).length - (D y).length := by
  unfold lenDrop topCarry
  have h1 : (D x).length ≤ (D (x + y)).length := len_mono (Nat.le_add_right x y)
  have h2 : (D y).length ≤ (D (x + y)).length := len_mono (Nat.le_add_left y x)
  rcases le_or_gt (D x).length (D y).length with hle | hlt
  · rw [max_eq_right hle]; omega
  · rw [max_eq_left hlt.le]; omega

theorem topCarry_le_one (x y : ℕ) : topCarry x y ≤ 1 := by
  unfold topCarry
  let m := max (D x).length (D y).length
  have hx : x < 10 ^ m := by
    have h1 : x < 10 ^ (D x).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) x).mp le_rfl
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hy : y < 10 ^ m := by
    have h1 : y < 10 ^ (D y).length := by
      simpa only [D, List.length_reverse] using
        (Nat.digits_length_le_iff (by decide : 1 < 10) y).mp le_rfl
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hxy : x + y < 10 ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hlen : (D (x + y)).length ≤ m + 1 := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mpr hxy
  omega

theorem topCarry_eq_one_iff (x y : ℕ) :
    topCarry x y = 1 ↔ 10 ^ max (D x).length (D y).length ≤ x + y := by
  have hle1 := topCarry_le_one x y
  unfold topCarry at hle1 ⊢
  let m := max (D x).length (D y).length
  have hge : m ≤ (D (x + y)).length :=
    max_le (len_mono (Nat.le_add_right x y)) (len_mono (Nat.le_add_left y x))
  have hiff : m < (D (x + y)).length ↔ 10 ^ m ≤ x + y := by
    simpa only [D, List.length_reverse] using
      (Nat.lt_digits_length_iff (by decide : 1 < 10) (x + y))
  constructor
  · intro h1; exact hiff.mp (by omega)
  · intro hpow; have := hiff.mpr hpow; omega

/-- **Exact unconditional queue-length decomposition into length drops and top carries**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`(D r).length + 1 = ∑_{i < n} lenDrop (a i) (a (i+1)) + ∑_{i < n} topCarry (a i) (a (i+1))`. -/
theorem queue_len_eq_drops_add_topCarries {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D r).length + 1 =
      (∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) := by
  have htel := queue_length_telescoping ha hn lag
  rw [htel, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (lenDrop_add_topCarry_eq_excess (a i) (a (i + 1))).symm

private theorem sum_lenRise_add_first_eq_sum_lenDrop_add_last (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, lenRise (a i) (a (i + 1))) + (D (a 0)).length =
      (∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1))) + (D (a n)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : lenRise (a n) (a (n + 1)) + (D (a n)).length =
        lenDrop (a n) (a (n + 1)) + (D (a (n + 1))).length := by
      unfold lenRise lenDrop; omega
    omega

/-- **Exact dual rise-decomposition of queue length**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`(D r).length + (D (a n)).length = ∑_{i < n} lenRise (a i) (a (i+1)) + ∑_{i < n} topCarry (a i) (a (i+1))`. -/
theorem queue_len_add_term_len_eq_rises_add_topCarries {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D r).length + (D (a n)).length =
      (∑ i ∈ Finset.range n, lenRise (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) := by
  have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  have hD0 : (D (a 0)).length = 1 := by rw [ha0]; decide
  have h1 := queue_len_eq_drops_add_topCarries ha hn lag
  have h2 := sum_lenRise_add_first_eq_sum_lenDrop_add_last a n
  rw [hD0] at h2
  omega

/-- **Exact decimal-length total-variation law on OEIS A301743**:
`2 * |D r| + |D (a n)| + 1 = ∑_{i < n} (lenDrop + lenRise) + 2 * ∑_{i < n} topCarry`. -/
theorem queue_len_total_variation_exact {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    2 * (D r).length + (D (a n)).length + 1 =
      (∑ i ∈ Finset.range n, (lenDrop (a i) (a (i + 1)) + lenRise (a i) (a (i + 1)))) +
        2 * ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) := by
  have h1 := queue_len_eq_drops_add_topCarries ha hn lag
  have h2 := queue_len_add_term_len_eq_rises_add_topCarries ha hn lag
  rw [Finset.sum_add_distrib]
  omega

theorem sum_lenDrop_le_queue_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    ∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1)) ≤ (D r).length + 1 := by
  have h := queue_len_eq_drops_add_topCarries ha hn lag
  omega

theorem sum_topCarry_le_queue_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) ≤ (D r).length + 1 := by
  have h := queue_len_eq_drops_add_topCarries ha hn lag
  omega

theorem sum_lenRise_le_queue_len_add_term {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    ∑ i ∈ Finset.range n, lenRise (a i) (a (i + 1)) ≤ (D r).length + (D (a n)).length := by
  have h := queue_len_add_term_len_eq_rises_add_topCarries ha hn lag
  omega

private theorem len_sub_le_sum_lenDrop (a : ℕ → ℕ) {i n : ℕ} (hin : i ≤ n) :
    (D (a i)).length ≤ (D (a n)).length + ∑ j ∈ Finset.Ico i n, lenDrop (a j) (a (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hin
  clear hin
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) = (i + k) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : i ≤ i + k)]
    have hstep : (D (a (i + k))).length ≤
        (D (a (i + k + 1))).length + lenDrop (a (i + k)) (a (i + k + 1)) := by
      unfold lenDrop; omega
    omega

/-- **Unconditional historical peak ceiling**:
every past term `a i` (`i ≤ n`) has decimal length bounded by `|D r_n| + |D (a n)| + 1`. -/
theorem past_term_len_le_queue_add_curr {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) {i : ℕ} (hi : i ≤ n) :
    (D (a i)).length ≤ (D r).length + (D (a n)).length + 1 := by
  have h1 := len_sub_le_sum_lenDrop a hi
  have hsub : Finset.Ico i n ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  have h2 : ∑ j ∈ Finset.Ico i n, lenDrop (a j) (a (j + 1)) ≤
      ∑ j ∈ Finset.range n, lenDrop (a j) (a (j + 1)) :=
    Finset.sum_le_sum_of_subset hsub
  have h3 := sum_lenDrop_le_queue_len ha hn lag
  omega

/-- Supremum form of the historical peak ceiling. -/
theorem past_sup_len_le_queue_add_curr {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (Finset.range (n + 1)).sup (fun i => (D (a i)).length) ≤
      (D r).length + (D (a n)).length + 1 := by
  apply Finset.sup_le
  intro i hi
  exact past_term_len_le_queue_add_curr ha hn lag (by have := Finset.mem_range.mp hi; omega)

/-- **Unconditional queue-length upper bound from cumulative length drops**:
`(D r).length + 1 ≤ n + ∑_{i < n} lenDrop (a i) (a (i+1))`. -/
theorem queue_len_le_n_add_drops {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    (D r).length + 1 ≤ n + ∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1)) := by
  have h1 := queue_len_eq_drops_add_topCarries ha hn lag
  have h2 : ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) ≤ n := by
    calc
      ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1))
          ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum (fun i _ => topCarry_le_one _ _)
      _ = n := by simp
  omega

/-- **Unconditional next-term decimal-length ceiling from cumulative length drops**:
`(D (a (n + 1))).length ≤ n + ∑_{i < n} lenDrop (a i) (a (i+1))`. -/
theorem next_term_len_le_n_add_drops {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : 11 ≤ n) :
    (D (a (n + 1))).length ≤ n + ∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1)) := by
  obtain ⟨r, lag, _, ⟨_, _, ⟨u, hu, _⟩⟩, _⟩ := (actual_queue ha).1.2 n hn
  have hle : (D (a (n + 1))).length ≤ (D r).length := by
    have hlen := congrArg List.length hu
    dsimp only [D] at hlen ⊢
    rw [List.length_append] at hlen
    omega
  have hq := queue_len_le_n_add_drops ha hn lag
  omega

/-- Bounded average length drops unconditionally imply linear queue and term lengths. -/
theorem bounded_avg_drops_implies_linear_queue_and_term {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {C n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r)
    (hdrops : ∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1)) ≤ C * n) :
    (D r).length + 1 ≤ (C + 1) * n ∧ (D (a (n + 1))).length ≤ (C + 1) * n := by
  have hq := queue_len_le_n_add_drops ha hn lag
  have ht := next_term_len_le_n_add_drops ha hn
  constructor <;> nlinarith

/-- Unconditional logarithmic lower bound on drops plus top carries. -/
theorem greedy_drop_topCarry_log_lower {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : 11 ≤ n) :
    Nat.log 10 n + 2 ≤
      (∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) := by
  have hlb := queue_carry_log_lower ha hn
  have heq : ∑ i ∈ Finset.range n, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) =
      (∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (lenDrop_add_topCarry_eq_excess (a i) (a (i + 1))).symm
  omega

/-- If only finitely many strict decimal-length descents occur on OEIS A301743,
then `(D (a n)).length` is slope-1 linear (`≤ C + n`) AND infinitely many
top-digit overflow carries occur. -/
theorem no_late_drops_implies_linear_len_and_inf_topCarries {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hnd : ∀ i ≥ N, (D (a i)).length ≤ (D (a (i + 1))).length) :
    (∃ C, ∀ n, (D (a n)).length ≤ C + n) ∧
    (∀ M, ∃ i ≥ M, topCarry (a i) (a (i + 1)) = 1) := by
  let D0 := ∑ i ∈ Finset.range N, lenDrop (a i) (a (i + 1))
  have hdrop_le : ∀ n, ∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1)) ≤ D0 := by
    intro n
    by_cases hn : n ≤ N
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)
    · have hN_le : N ≤ n := by omega
      have hsplit : ∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1)) =
          D0 + ∑ i ∈ Finset.Ico N n, lenDrop (a i) (a (i + 1)) := by
        dsimp only [D0]
        rw [← Finset.sum_range_add_sum_Ico _ hN_le]
      have htail0 : ∑ i ∈ Finset.Ico N n, lenDrop (a i) (a (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hle := hnd i (Finset.mem_Ico.mp hi).1
        unfold lenDrop; omega
      omega
  constructor
  · refine ⟨D0 + 3, fun n => ?_⟩
    by_cases hn12 : n < 12
    · have hseed := (actual_queue ha).1.1 n (by omega)
      have hle3 : (D (a n)).length ≤ 3 := by
        rw [hseed]
        interval_cases n <;> decide
      omega
    · cases n with
      | zero => omega
      | succ m =>
        have ht := next_term_len_le_n_add_drops ha (by omega : 11 ≤ m)
        have hd := hdrop_le m
        omega
  · intro M
    by_contra! hno
    have htc_zero : ∀ i ≥ M, topCarry (a i) (a (i + 1)) = 0 := by
      intro i hi
      have hle1 := topCarry_le_one (a i) (a (i + 1))
      have hne1 := hno i hi
      omega
    let T0 := ∑ i ∈ Finset.range M, topCarry (a i) (a (i + 1))
    let n := max 11 (max M (10 ^ (D0 + T0)))
    have htc_le : ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) ≤ T0 := by
      have hM_le : M ≤ n := (le_max_left M _).trans (le_max_right 11 _)
      have hsplit : ∑ i ∈ Finset.range n, topCarry (a i) (a (i + 1)) =
          T0 + ∑ i ∈ Finset.Ico M n, topCarry (a i) (a (i + 1)) := by
        dsimp only [T0]
        rw [← Finset.sum_range_add_sum_Ico _ hM_le]
      have htail0 : ∑ i ∈ Finset.Ico M n, topCarry (a i) (a (i + 1)) = 0 :=
        Finset.sum_eq_zero (fun i hi => htc_zero i (Finset.mem_Ico.mp hi).1)
      omega
    have hlog : D0 + T0 ≤ Nat.log 10 n :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 10) (by dsimp only [n]; omega)).mpr
        ((le_max_right M _).trans (le_max_right 11 _))
    have hlb := greedy_drop_topCarry_log_lower ha (n := n) (le_max_left 11 _)
    have hd := hdrop_le n
    omega

/-- If only finitely many top-digit overflow carries occur on OEIS A301743,
then infinitely many strict decimal-length descents must occur. -/
theorem no_late_topCarries_implies_inf_drops {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hnt : ∀ i ≥ N, topCarry (a i) (a (i + 1)) = 0) (M : ℕ) :
    ∃ i ≥ M, (D (a (i + 1))).length < (D (a i)).length := by
  by_contra! hnd
  have ⟨_, htc⟩ := no_late_drops_implies_linear_len_and_inf_topCarries ha hnd
  obtain ⟨i, hi, h1⟩ := htc N
  have h0 := hnt i hi
  omega

/-- **Unconditional descent / linear-length + top-carry dichotomy on OEIS A301743**:
either infinitely many strict decimal-length descents occur, or else `(D (a n)).length`
grows at most linearly with slope 1 AND infinitely many top-digit overflow carries occur. -/
theorem greedy_infinitely_many_drops_or_linear_and_topCarries {a : ℕ → ℕ}
    (ha : IsLexEarliest a) :
    (∀ M, ∃ i ≥ M, (D (a (i + 1))).length < (D (a i)).length) ∨
    ((∃ C, ∀ n, (D (a n)).length ≤ C + n) ∧
     (∀ M, ∃ i ≥ M, topCarry (a i) (a (i + 1)) = 1)) := by
  by_cases h : ∀ M, ∃ i ≥ M, (D (a (i + 1))).length < (D (a i)).length
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨N, hN⟩ := h
    exact no_late_drops_implies_linear_len_and_inf_topCarries ha hN

end Sum301.LengthVariation
