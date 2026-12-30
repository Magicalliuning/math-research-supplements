import ZerolessMonotonicity
import SharpLength
import HalfCutWindow

/-!
# Cross-Scale All-Nines Cut-Parity Lock and `(3/4) log₁₀` Zero-Run Corridor Trapping

Establishes two sharp structural theorems connecting `PrefixParityLock`, `FiberMonotonicity`,
`SharpLength`, `ZeroRunCorridors`, and `HalfCutWindow` on the true greedy orbit of OEIS A303462:

1. **Cross-Scale All-Nines Cut-Parity Lock & Global Dual Exclusion**:
   * `missing_append_nines_missing`: any missing integer `m ≥ 1` forces `m * 10^t + (10^t - 1)`
     (decimal word `word m ++ 9^t`) to be missing for EVERY `t ≥ 1`.
   * `missing_all_nines_even_locks_repunit9_odd_cut`: if ANY missing integer `m ≥ 1` has all
     even-indexed decimal digits equal to `9`, then for EVERY `d ≥ max 2 (|word m| + 1)`, the
     all-nines repunit `10^d - 1` is forced to appear exclusively at an **ODD cut** (`cut k % 2 = 1`).
   * `missing_all_nines_odd_locks_repunit9_even_cut`: dually, if ANY missing `m ≥ 1` has all
     odd-indexed decimal digits equal to `9`, then `10^d - 1` is forced to appear exclusively at
     an **EVEN cut** (`cut k % 2 = 0`) for every `d ≥ max 2 (|word m| + 1)`.
   * `no_dual_missing_all_nines_halves`: **unconditional cross-scale exclusion** — OEIS A303462
     cannot simultaneously miss an integer with all-9 even-indexed digits AND an integer with
     all-9 odd-indexed digits at ANY (completely unrelated) decimal lengths.
   * `missing_nines_tail_sibling_parity_lock`: for ANY missing `m ≥ 1`, every attained larger
     same-length odd-fiber (resp. even-fiber) sibling of `m * 10^t + (10^t - 1)` is locked to
     even (resp. odd) cuts.

2. **`(3/4) log₁₀` Zero-Run Corridor Trapping (via `SharpLength.length_le_three_halves_log10`)**:
   * `exists_straddling_cut`: every position `X ≥ 1` is straddled by a unique cut `cut k ≤ X < cut (k + 1)`.
   * `long_zero_run_traps_odd_cut`: any zero run `D[a₀ .. a₀ + L - 1] = 0^L` (`a₀ ≥ 1`) with
     `4 * L ≥ 3 * log₁₀(2 a₀ + 1) + 57 * log₁₀(log₁₀(2 a₀ + 1) + 2) + 222 + 4 * r`
     cannot be jumped over by any greedy term, unconditionally trapping an **ODD cut**
     `cut (k + 1) = 2u + 1` inside `[2 a₀, 2(a₀ + L - r))` whose `r`-digit half-window is `0^r`.
   * `long_zero_run_captures_all_zero_odd_even_len`: any single sufficiently late zero run of
     length exceeding `(3/4) log₁₀(2 a₀ + 1) + O(log log a₀) + r` simultaneously forces ALL
     `9 * 10^(r - 1)` even-length (`2r`-digit) positive integers whose odd-indexed digits are `0`
     to appear in OEIS A303462.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Cross-Scale All-Nines Cut-Parity Lock & Global Dual Exclusion -/

private lemma word_append_nines (m : ℕ) (hm : 1 ≤ m) :
    ∀ t : ℕ, word (m * 10 ^ t + (10 ^ t - 1)) = word m ++ List.replicate t 9
  | 0 => by simp
  | t + 1 => by
    have ih := word_append_nines m hm t
    let x := m * 10 ^ t + (10 ^ t - 1)
    have hpow1 : 1 ≤ 10 ^ t := Nat.one_le_pow _ _ (by decide)
    have hpow2 : 1 ≤ 10 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
    have hmul : m * 10 ^ (t + 1) + (10 ^ (t + 1) - 1) = 10 * x + 9 := by
      dsimp [x]
      rw [pow_succ]
      have hcomm : m * (10 ^ t * 10) = 10 * (m * 10 ^ t) := by ring
      omega
    rw [hmul]
    have hdig : Nat.digits 10 (10 * x + 9) = 9 :: Nat.digits 10 x := by
      have hmod : (10 * x + 9) % 10 = 9 := by omega
      have hdiv : (10 * x + 9) / 10 = x := by omega
      rw [Nat.digits_def' (by decide) (by omega), hmod, hdiv]
    have hword_step : word (10 * x + 9) = word x ++ [9] := by
      unfold word; rw [hdig, List.reverse_cons]
    rw [hword_step, ih, List.append_assoc]
    congr 1
    rw [show t + 1 = t + 1 from rfl, List.replicate_add, List.replicate_one]

/-- Any missing integer `m ≥ 1` forces `m * 10^t + (10^t - 1)` (whose decimal word is
`word m ++ 9^t`) to be missing for every `t ≥ 1`. -/
theorem missing_append_nines_missing {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hmiss : ∀ i ≥ 1, a i ≠ m) :
    ∀ i ≥ 1, a i ≠ m * 10 ^ t + (10 ^ t - 1) := by
  intro i hi hax
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hWk : W k = word m ++ List.replicate t 9 := by
    change word (a (k + 1)) = _
    rw [hax, word_append_nines m hm t]
  have hpre : word m <+: W k := ⟨List.replicate t 9, hWk.symm⟩
  have hprop : (word m).length < (W k).length := by
    rw [hWk, List.length_append, List.length_replicate]; omega
  have hdig0 := (missing_proper_prefix_locks_parity_and_half_zero hm hpre hprop
    (fun j _ => hmiss (j + 1) (by omega))).2.1
  have hdig9 : (W k).getD (word m).length 0 = 9 := by
    rw [hWk, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  omega

private lemma word_repunit_nine (d : ℕ) (hd : 1 ≤ d) :
    word (10 ^ d - 1) = List.replicate d 9 := by
  have h := word_append_nines 9 (by decide) (d - 1)
  have hpow : 1 ≤ 10 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
  have hval : 9 * 10 ^ (d - 1) + (10 ^ (d - 1) - 1) = 10 ^ d - 1 := by
    have hp : 10 ^ d = 10 * 10 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    omega
  rw [hval] at h
  have hw9 : word 9 = [9] := by decide
  rw [hw9] at h
  rw [h, show [9] = List.replicate 1 9 from rfl, ← List.replicate_add]
  congr 1; omega

/-- Cross-scale all-nines parity lock (even side): if ANY missing positive integer `m ≥ 1` has
all even-indexed decimal digits equal to `9`, then for EVERY `d ≥ max 2 (|word m| + 1)` and
arrival step `k ≥ 10` of the all-nines repunit `10^d - 1`, `cut k % 2 = 1` (ODD cut only). -/
theorem missing_all_nines_even_locks_repunit9_odd_cut {m d k : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m)
    (heven9 : ∀ j < (word m).length, j % 2 = 0 → (word m).getD j 0 = 9)
    (hd2 : 2 ≤ d) (hd : (word m).length + 1 ≤ d) (hk10 : 10 ≤ k)
    (hak : a (k + 1) = 10 ^ d - 1) :
    cut k % 2 = 1 := by
  let t := d - (word m).length
  have ht : 1 ≤ t := by dsimp [t]; omega
  let x := m * 10 ^ t + (10 ^ t - 1)
  have hx_miss : ∀ i ≥ 1, a i ≠ x := missing_append_nines_missing hm ht hmiss
  have hwx : word x = word m ++ List.replicate t 9 := word_append_nines m hm t
  have hwx_len : (word x).length = d := by
    rw [hwx, List.length_append, List.length_replicate]; dsimp [t]; omega
  have hWk_len : (W k).length = d := by
    change (word (a (k + 1))).length = d
    rw [hak, word_repunit_nine d (by omega), List.length_replicate]
  have hx1 : 1 ≤ x := Nat.le_add_right_of_le (Nat.mul_pos (by omega) (by positivity))
  have hx_lt_pow : x < 10 ^ d := by
    have hdig : (Nat.digits 10 x).length = d := by simpa [word] using hwx_len
    rw [← hdig]; exact Nat.lt_base_pow_length_digits (by decide)
  have hx_ne : x ≠ 10 ^ d - 1 := fun heq => hx_miss (k + 1) (by omega) (by rw [hak, heq])
  have hx_lt : x < a (k + 1) := by rw [hak]; omega
  have hmatch_even : ∀ j < (W k).length, j % 2 = 0 → (word x).getD j 0 = (W k).getD j 0 := by
    intro j hj hje
    have hjd : j < d := by omega
    have hWk_j : (W k).getD j 0 = 9 := by
      change (word (a (k + 1))).getD j 0 = 9
      rw [hak, word_repunit_nine d (by omega),
        List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hjd), List.getElem_replicate]
    rw [hWk_j, hwx]
    by_cases hjm : j < (word m).length
    · rw [List.getD_append _ _ _ _ hjm]
      exact heven9 j hjm hje
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by rw [List.length_replicate]; dsimp [t]; omega),
        List.getElem_replicate]
  exact missing_locks_larger_even_sibling_odd_cut hx1 hx_miss hk10 hx_lt
    (by rw [hwx_len, hWk_len]) hmatch_even

/-- Cross-scale all-nines parity lock (odd side): if ANY missing positive integer `m ≥ 1` has
all odd-indexed decimal digits equal to `9`, then for EVERY `d ≥ max 2 (|word m| + 1)` and
arrival step `k ≥ 10` of the all-nines repunit `10^d - 1`, `cut k % 2 = 0` (EVEN cut only). -/
theorem missing_all_nines_odd_locks_repunit9_even_cut {m d k : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m)
    (hodd9 : ∀ j < (word m).length, j % 2 = 1 → (word m).getD j 0 = 9)
    (hd2 : 2 ≤ d) (hd : (word m).length + 1 ≤ d) (hk10 : 10 ≤ k)
    (hak : a (k + 1) = 10 ^ d - 1) :
    cut k % 2 = 0 := by
  let t := d - (word m).length
  have ht : 1 ≤ t := by dsimp [t]; omega
  let x := m * 10 ^ t + (10 ^ t - 1)
  have hx_miss : ∀ i ≥ 1, a i ≠ x := missing_append_nines_missing hm ht hmiss
  have hwx : word x = word m ++ List.replicate t 9 := word_append_nines m hm t
  have hwx_len : (word x).length = d := by
    rw [hwx, List.length_append, List.length_replicate]; dsimp [t]; omega
  have hWk_len : (W k).length = d := by
    change (word (a (k + 1))).length = d
    rw [hak, word_repunit_nine d (by omega), List.length_replicate]
  have hx1 : 1 ≤ x := Nat.le_add_right_of_le (Nat.mul_pos (by omega) (by positivity))
  have hx_lt_pow : x < 10 ^ d := by
    have hdig : (Nat.digits 10 x).length = d := by simpa [word] using hwx_len
    rw [← hdig]; exact Nat.lt_base_pow_length_digits (by decide)
  have hx_ne : x ≠ 10 ^ d - 1 := fun heq => hx_miss (k + 1) (by omega) (by rw [hak, heq])
  have hx_lt : x < a (k + 1) := by rw [hak]; omega
  have hmatch_odd : ∀ j < (W k).length, j % 2 = 1 → (word x).getD j 0 = (W k).getD j 0 := by
    intro j hj hjo
    have hjd : j < d := by omega
    have hWk_j : (W k).getD j 0 = 9 := by
      change (word (a (k + 1))).getD j 0 = 9
      rw [hak, word_repunit_nine d (by omega),
        List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hjd), List.getElem_replicate]
    rw [hWk_j, hwx]
    by_cases hjm : j < (word m).length
    · rw [List.getD_append _ _ _ _ hjm]
      exact hodd9 j hjm hjo
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by rw [List.length_replicate]; dsimp [t]; omega),
        List.getElem_replicate]
  exact missing_locks_larger_odd_sibling_even_cut hx1 hx_miss hk10 hx_lt
    (by rw [hwx_len, hWk_len]) hmatch_odd

/-- **Unconditional cross-scale global dual exclusion**: OEIS A303462 CANNOT simultaneously miss
a positive integer `m₁` with all even-indexed digits equal to `9` AND a positive integer `m₂`
with all odd-indexed digits equal to `9` — at ANY (completely unrelated) decimal lengths! -/
theorem no_dual_missing_all_nines_halves :
    ¬ ((∃ m₁ : ℕ, 1 ≤ m₁ ∧ (∀ i ≥ 1, a i ≠ m₁) ∧
          ∀ j < (word m₁).length, j % 2 = 0 → (word m₁).getD j 0 = 9) ∧
       (∃ m₂ : ℕ, 1 ≤ m₂ ∧ (∀ i ≥ 1, a i ≠ m₂) ∧
          ∀ j < (word m₂).length, j % 2 = 1 → (word m₂).getD j 0 = 9)) := by
  rintro ⟨⟨m₁, hm₁, hmiss₁, hev9⟩, ⟨m₂, hm₂, hmiss₂, hodd9⟩⟩
  obtain ⟨D₀, _, hD₀⟩ := exists_shell_above_first_ten
  let d := max D₀ (max 2 (max (word m₁).length (word m₂).length + 1))
  have hdD₀ : D₀ ≤ d := le_max_left _ _
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd1 : (word m₁).length + 1 ≤ d :=
    le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hd2' : (word m₂).length + 1 ≤ d :=
    le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨n, hn1, han⟩ := repunit_attained (c := 9) (d := d) (by decide) (by decide) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.mul_div_cancel_left (10 ^ d - 1) (by decide : 0 < 9)] at han
  have hk10 : 10 ≤ k := by
    by_contra hlt
    have hsmall := hD₀ d hdD₀ k (by omega)
    have hpow : 10 ^ d = 10 * 10 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpow1 : 1 ≤ 10 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hodd_cut := missing_all_nines_even_locks_repunit9_odd_cut hm₁ hmiss₁ hev9 hd2 hd1 hk10 han
  have heven_cut := missing_all_nines_odd_locks_repunit9_even_cut hm₂ hmiss₂ hodd9 hd2 hd2' hk10 han
  omega

/-- For ANY missing `m ≥ 1`, every attained larger sibling of `m * 10^t + (10^t - 1)` (`t ≥ 1`,
appearing at `k ≥ 10`) sharing its odd-indexed digits is locked to EVEN cuts, and every attained
larger sibling sharing its even-indexed digits is locked to ODD cuts. -/
theorem missing_nines_tail_sibling_parity_lock {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hmiss : ∀ i ≥ 1, a i ≠ m) (hk : 10 ≤ k)
    (hgt : m * 10 ^ t + (10 ^ t - 1) < a (k + 1))
    (hlen : (word m).length + t = (W k).length) :
    ((∀ j < (W k).length, j % 2 = 1 →
        (word (m * 10 ^ t + (10 ^ t - 1))).getD j 0 = (W k).getD j 0) → cut k % 2 = 0) ∧
    ((∀ j < (W k).length, j % 2 = 0 →
        (word (m * 10 ^ t + (10 ^ t - 1))).getD j 0 = (W k).getD j 0) → cut k % 2 = 1) := by
  let x := m * 10 ^ t + (10 ^ t - 1)
  have hx1 : 1 ≤ x := Nat.le_add_right_of_le (Nat.mul_pos (by omega) (by positivity))
  have hx_miss : ∀ i ≥ 1, a i ≠ x := missing_append_nines_missing hm ht hmiss
  have hx_len : (word x).length = (W k).length := by
    rw [word_append_nines m hm t, List.length_append, List.length_replicate, hlen]
  exact ⟨fun hodd => missing_locks_larger_odd_sibling_even_cut hx1 hx_miss hk hgt hx_len hodd,
    fun heven => missing_locks_larger_even_sibling_odd_cut hx1 hx_miss hk hgt hx_len heven⟩

/-! ## 2. `(3/4) log₁₀` Zero-Run Corridor Trapping & Simultaneous Batch Capture -/

private lemma cut_step_eq (k : ℕ) : cut (k + 1) = cut k + (W k).length := by
  unfold cut stream W
  rw [terms, ← unroll, tape_add, tape_single, List.length_append]

private lemma cut_zero_eq : cut 0 = 0 := by
  simp [cut, stream, terms, tape]

private lemma cut_ge_self : ∀ k : ℕ, k ≤ cut k
  | 0 => by rw [cut_zero_eq]
  | k + 1 => by
    have ih := cut_ge_self k
    have hstep := cut_step_eq k
    have hlen : 1 ≤ (W k).length := by
      have ha_pos : 0 < a (k + 1) := (step k).1.1
      unfold W word
      rw [List.length_reverse]
      have hne : Nat.digits 10 (a (k + 1)) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ha_pos.ne'
      exact List.length_pos_iff.mpr hne
    omega

private lemma cut_mono_le {i j : ℕ} (hij : i ≤ j) : cut i ≤ cut j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    by_cases h : i ≤ j
    · exact (ih h).trans (by rw [cut_step_eq]; omega)
    · have : i = j + 1 := by omega
      subst this; exact le_rfl

/-- Every position `X : ℕ` is straddled by a unique greedy cut `cut k ≤ X < cut (k + 1)`. -/
theorem exists_straddling_cut (X : ℕ) : ∃ k : ℕ, cut k ≤ X ∧ X < cut (k + 1) := by
  have hex : ∃ n : ℕ, X < cut n := ⟨X + 1, lt_of_lt_of_le (Nat.lt_succ_self X) (cut_ge_self (X + 1))⟩
  let n := Nat.find hex
  have hn_gt : X < cut n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, cut_zero_eq] at hn_gt
    omega
  refine ⟨n - 1, ?_, ?_⟩
  · have hle := Nat.find_min hex (show n - 1 < n by omega)
    omega
  · rwa [show n - 1 + 1 = n by omega]

/-- **`(3/4) log₁₀` Zero-Run Corridor Trapping Theorem**:
If `D` contains a zero run `D[a₀ .. a₀ + L - 1] = 0^L` (`a₀ ≥ max 1 r`) satisfying
`4 * L ≥ 3 * log₁₀(2 a₀ + 1) + 57 * log₁₀(log₁₀(2 a₀ + 1) + 2) + 222 + 4 * r`,
then `SharpLength.length_le_three_halves_log10` forbids any greedy term from jumping over the
corridor, trapping an **ODD cut** `cut (k + 1)` strictly inside `[2 a₀, 2(a₀ + L - r))` whose
`r`-digit half-cut window `stream (k + 1) [u + 1 .. u + r]` is identically `0^r`. -/
theorem long_zero_run_traps_odd_cut {a₀ L r : ℕ} (_ha₀ : 1 ≤ a₀) (hr_le : r ≤ a₀)
    (hzeros : ∀ j < L, D (a₀ + j) = 0)
    (hlong : 3 * Nat.log 10 (2 * a₀ + 1) +
        57 * Nat.log 10 (Nat.log 10 (2 * a₀ + 1) + 2) + 222 + 4 * r ≤ 4 * L) :
    ∃ k : ℕ, 2 * a₀ < cut (k + 1) ∧ cut (k + 1) < 2 * (a₀ + L) ∧
      cut (k + 1) % 2 = 1 ∧
      ∀ j : Fin r, (stream (k + 1)).getD (cut (k + 1) / 2 + 1 + j.val) 0 = 0 := by
  obtain ⟨k, hlo, hhi⟩ := exists_straddling_cut (2 * a₀)
  have hk_lt : k < 2 * a₀ + 1 := by have := cut_ge_self k; omega
  have hlen := length_le_three_halves_log10 hk_lt
  have hcut_step : cut (k + 1) = cut k + (W k).length := cut_step_eq k
  have hcut_ub : cut (k + 1) + 2 * r < 2 * (a₀ + L) := by omega
  have hcut_pos : 0 < cut (k + 1) := by omega
  have hodd : cut (k + 1) % 2 = 1 :=
    zero_run_forbids_even_cuts hzeros hcut_pos (by omega) (by omega)
  refine ⟨k, hhi, by omega, hodd, fun j => ?_⟩
  have hj := j.isLt
  have hidx_lt : cut (k + 1) / 2 + 1 + j.val < cut (k + 1) := by omega
  rw [stable hidx_lt]
  have hge_a₀ : a₀ ≤ cut (k + 1) / 2 + 1 + j.val := by omega
  have hsub_lt : cut (k + 1) / 2 + 1 + j.val - a₀ < L := by omega
  have heq : a₀ + (cut (k + 1) / 2 + 1 + j.val - a₀) = cut (k + 1) / 2 + 1 + j.val := by omega
  rw [← heq]
  exact hzeros _ hsub_lt

/-- **Simultaneous Zero-Run Batch Capture**:
For any `r ≥ 1` and any `2r`-digit positive integer `m` whose `r` odd-indexed decimal digits are
all `0`, let `K` be any threshold past which `a (i + 1) > m` (which always exists by `eventually_gt`).
Then ANY single zero run `D[a₀ .. a₀ + L - 1] = 0^L` with `2 * a₀ ≥ max (cut K) (2 * r + 1)` and
`4 * L ≥ 3 * log₁₀(2 a₀ + 1) + 57 * log₁₀(log₁₀(2 a₀ + 1) + 2) + 222 + 4 * r`
unconditionally forces `m` to appear in OEIS A303462! -/
theorem long_zero_run_captures_all_zero_odd_even_len {r m K a₀ L : ℕ}
    (hr : 1 ≤ r) (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r)
    (hm_zero_odd : ∀ j : Fin r, (word m).getD (2 * j.val + 1) 0 = 0)
    (hK : ∀ i ≥ K, m < a (i + 1))
    (ha₀_K : cut K ≤ 2 * a₀) (ha₀_r : 2 * r + 1 ≤ 2 * a₀)
    (hzeros : ∀ j < L, D (a₀ + j) = 0)
    (hlong : 3 * Nat.log 10 (2 * a₀ + 1) +
        57 * Nat.log 10 (Nat.log 10 (2 * a₀ + 1) + 2) + 222 + 4 * r ≤ 4 * L) :
    ∃ i : ℕ, a (i + 1) = m := by
  have ha₀ : 1 ≤ a₀ := by omega
  obtain ⟨k, hcut_gt, _, hodd, hwin⟩ := long_zero_run_traps_odd_cut ha₀ (by omega) hzeros hlong
  have hk_ge_K : K ≤ k + 1 := by
    by_contra hlt
    have hle := cut_mono_le (show k + 1 ≤ K by omega)
    omega
  have hm_lt : m < a (k + 1 + 1) := hK (k + 1) hk_ge_K
  have hcut_ge : 2 * r + 1 ≤ cut (k + 1) := by omega
  have hmatch : ∀ j : Fin r,
      (stream (k + 1)).getD (cut (k + 1) / 2 + 1 + j.val) 0 = (word m).getD (2 * j.val + 1) 0 :=
    fun j => by rw [hwin j, hm_zero_odd j]
  obtain ⟨i, _, hai⟩ := odd_cut_half_window_captures_all hr hcut_ge hodd hm_pos hm_len hm_lt hmatch
  exact ⟨i, hai⟩

end
end Suffix303

#print axioms Suffix303.missing_append_nines_missing
#print axioms Suffix303.missing_all_nines_even_locks_repunit9_odd_cut
#print axioms Suffix303.missing_all_nines_odd_locks_repunit9_even_cut
#print axioms Suffix303.no_dual_missing_all_nines_halves
#print axioms Suffix303.missing_nines_tail_sibling_parity_lock
#print axioms Suffix303.exists_straddling_cut
#print axioms Suffix303.long_zero_run_traps_odd_cut
#print axioms Suffix303.long_zero_run_captures_all_zero_odd_even_len
