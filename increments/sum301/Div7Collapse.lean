import StuckTransfer

/-!
# Degree collapse, carry-vs-`bad7` conservation, and linear-queue / sub-polynomial-`v10`
incompatibility under eventual `7 ∣ a i` on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Exploits the decimal-addition arithmetic of `{0, 7}`-tails forced by
`UnboundedSig.greedy_div3_7_9_tail_digits` under eventual `7 ∣ a i`:

For any digits `d₁, d₂ ∈ {0, 7}` and incoming carry `c ∈ {0, 1}`,
`d₁ + d₂ + c ∈ {0, 1, 7, 8, 14, 15}`:
1. It NEVER equals `10`, so **zero-producing carries are impossible** in the common
   `{0, 7}`-tail!
2. Whenever an outgoing carry occurs (`d₁ + d₂ + c ≥ 10`), the output digit is `4` or `5`
   (both outside `{0, 7}`), so **every tail carry creates a non-`{0, 7}` digit**!
3. At `m = min (v10 x) (v10 y)` inside the common `{0, 7}`-tail, `d₁ + d₂ ∈ {7, 14}` is
   never `0 (mod 10)`, so `v10 (x + y) = min (v10 x) (v10 y)`!

This yields four sharp consequences on OEIS A301743 under eventual `7 ∣ a i`:
- **Constant zero-carry bound & degree collapse (`zeroCarries_le_of_tail_zero_seven`,
  `div7_linear_zeroRun`, `div7_linear_v10`, `div7_quad_len`)**:
  `zeroCarries (a i) (a (i + 1)) ≤ 2 * (L + 1)` past the seed, collapsing `maxZeroRun`
  and `v10` from `O(n²)` to **linear `O(n)`**, and `(D (a n)).length` from `O(n³)` to
  **quadratic `O(n²)`** (matching the `10 ∣ a i` collapse of `DivisorSparsity.lean`).
- **Exact `bad7` queue conservation (`bad7_queue_conservation`)**:
  Unconditionally for every `n ≥ 11` with `Lag a (n + 1) r`,
  `bad7 r + ∑_{i ≤ n} bad7 (a i) = ∑_{i < n} bad7 (a i + a (i + 1))`.
- **Carry and `nz` ceilings from queue length (`carries_le_bad7_add_of_tail_zero_seven`,
  `div7_sum_carries_le_queue_bad7`, `div7_sum_nz_le_queue_len`)**:
  Under eventual `7 ∣ a i`, `∑_{i < n} carries (a i) (a (i + 1)) ≤ bad7 r + O(n)` and
  `∑_{i < n} nz (a i) ≤ 18 * (D r).length + O(n)`.
- **Incompatibility with `{sub-polynomial v10 + linear queue length}`
  (`div7_linear_queue_forces_bounded_avg_nz_and_poly_v10`,
  `div7_incompatible_with_subpoly_v10_and_linear_queue`)**:
  Eventual `7 ∣ a i` combined with linear queue length `(D r).length ≤ C * n` forces
  bounded average `nz` and polynomial `v10` growth (`sup_{j < n} v10 (a j) ≥ Ω(n^(1/(2K)))`),
  ruling out sub-polynomial `v10`!
-/

namespace Sum301.Div7Collapse

open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.ExactFlow
open Sum301.ParentChain Sum301.LengthVariation Sum301.ResidueSparsity
open Sum301.NzLengthTradeoff Sum301.QueueExposure Sum301.DigitSumSigBounds Sum301.Transport
open scoped Classical

/-- Count of digits outside `{0, 7}` in a digit list. -/
def bad7List (l : List ℕ) : ℕ := (l.filter (fun d => d ≠ 0 ∧ d ≠ 7)).length

/-- Count of decimal digits of `z` outside `{0, 7}`. -/
def bad7 (z : ℕ) : ℕ := bad7List (D z)

private theorem bad7List_append (u v : List ℕ) :
    bad7List (u ++ v) = bad7List u + bad7List v := by
  unfold bad7List
  rw [List.filter_append, List.length_append]

private theorem bad7List_reverse (l : List ℕ) : bad7List l.reverse = bad7List l := by
  unfold bad7List
  rw [List.filter_reverse, List.length_reverse]

private theorem bad7List_digitStr (g : ℕ → ℕ) (n : ℕ) :
    bad7List (digitStr g n) = ∑ i ∈ Finset.range n, bad7 (g i) := by
  induction n with
  | zero => simp [digitStr, bad7List]
  | succ n ih =>
    have hstep : digitStr g (n + 1) = digitStr g n ++ D (g n) := by
      unfold digitStr D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep, bad7List_append, ih, Finset.sum_range_succ, bad7]

private theorem digit_eq_getD_digits (z k : ℕ) :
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

private theorem digit_eq_D_getElem_div7 {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  have hk' : k < (Nat.digits 10 z).length := by simpa [D] using hk
  rw [digit_eq_getD_digits, List.getD_eq_getElem _ _ hk']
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

private theorem digit_eq_zero_of_len_le {z k : ℕ} (hk : (D z).length ≤ k) :
    digit z k = 0 := by
  have hdig : (Nat.digits 10 z).length ≤ k := by simpa [D] using hk
  have hlt : z < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp hdig
  unfold digit
  rw [Nat.div_eq_of_lt hlt]

private theorem bad7List_eq_sum_getD (l : List ℕ) :
    bad7List l = ∑ i ∈ Finset.range l.length,
      if l.getD i 0 ≠ 0 ∧ l.getD i 0 ≠ 7 then 1 else 0 := by
  induction l with
  | nil => simp [bad7List]
  | cons d t ih =>
    unfold bad7List at ih ⊢
    rw [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← ih]
    by_cases hd : d ≠ 0 ∧ d ≠ 7
    · rw [if_pos (by simpa using hd), if_pos hd, List.length_cons]
    · rw [if_neg (by simpa using hd), if_neg hd]
      omega

/-- Exact column-sum formula for `bad7 z`. -/
theorem bad7_eq_sum_digit (z : ℕ) :
    bad7 z = ∑ k ∈ Finset.range (D z).length, if digit z k ≠ 0 ∧ digit z k ≠ 7 then 1 else 0 := by
  have h1 : bad7 z = bad7List (Nat.digits 10 z) := by
    unfold bad7 D; exact bad7List_reverse _
  rw [h1, bad7List_eq_sum_getD]
  have hlen : (Nat.digits 10 z).length = (D z).length := by simp [D]
  rw [hlen]
  apply Finset.sum_congr rfl
  intro k _
  rw [digit_eq_getD_digits]

/-- Any integer whose digits past left-index `L` are divisible by `7` has `bad7 z ≤ L + 1`. -/
theorem tail_zero_seven_bad7_le {z L : ℕ}
    (htail : ∀ p (hp : p < (D z).length), L < p → 7 ∣ (D z)[p]'hp) :
    bad7 z ≤ L + 1 := by
  unfold bad7
  rw [bad7List_eq_sum_getD]
  have hsplit : ∑ i ∈ Finset.range (D z).length,
      (if (D z).getD i 0 ≠ 0 ∧ (D z).getD i 0 ≠ 7 then 1 else 0) ≤
      ∑ i ∈ Finset.range (D z).length, if i ≤ L then 1 else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi_lt : i < (D z).length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hi_lt]
    by_cases hiL : i ≤ L
    · rw [if_pos hiL]
      split_ifs <;> omega
    · rw [if_neg hiL]
      have hdvd : 7 ∣ (D z)[i]'hi_lt := htail i hi_lt (by omega)
      have hlt10 : (D z)[i]'hi_lt < 10 := by
        have hmem : (D z)[i]'hi_lt ∈ Nat.digits 10 z :=
          List.mem_reverse.mp (List.getElem_mem hi_lt)
        exact Nat.digits_lt_base (by decide : 1 < 10) hmem
      have hor : (D z)[i]'hi_lt = 0 ∨ (D z)[i]'hi_lt = 7 := by
        obtain ⟨q, hq⟩ := hdvd
        omega
      have hneg : ¬ ((D z)[i]'hi_lt ≠ 0 ∧ (D z)[i]'hi_lt ≠ 7) := by omega
      rw [if_neg hneg]
  have hcard : (∑ i ∈ Finset.range (D z).length, if i ≤ L then 1 else 0) ≤ L + 1 := by
    rw [← Finset.card_filter]
    have hsub : (Finset.range (D z).length).filter (fun i => i ≤ L) ⊆ Finset.range (L + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  exact hsplit.trans hcard

private theorem tail_zero_seven_digit_in {z L k : ℕ}
    (htail : ∀ p (hp : p < (D z).length), L < p → 7 ∣ (D z)[p]'hp)
    (hnot : k ∉ Finset.Ico ((D z).length - (L + 1)) (D z).length) :
    digit z k = 0 ∨ digit z k = 7 := by
  by_cases hlen : (D z).length ≤ k
  · exact Or.inl (digit_eq_zero_of_len_le hlen)
  · have hk_lt : k < (D z).length := by omega
    have hk_low : k < (D z).length - (L + 1) := by
      by_contra! hge
      exact hnot (Finset.mem_Ico.mpr ⟨hge, hk_lt⟩)
    rw [digit_eq_D_getElem_div7 hk_lt]
    have hp_gt : L < (D z).length - 1 - k := by omega
    have hdvd := htail ((D z).length - 1 - k) (by omega) hp_gt
    have hlt10 : (D z)[(D z).length - 1 - k]'(by omega) < 10 := by
      have hmem : (D z)[(D z).length - 1 - k]'(by omega) ∈ Nat.digits 10 z :=
        List.mem_reverse.mp (List.getElem_mem _)
      exact Nat.digits_lt_base (by decide : 1 < 10) hmem
    obtain ⟨q, hq⟩ := hdvd
    omega

/-! ### Part 1: Universal `{0, 7}`-tail addition bounds -/

/-- **Zero-producing carries are impossible in the common `{0, 7}`-tail**:
for any `x, y` whose digits past left-index `L` are divisible by `7`,
`zeroCarries x y ≤ 2 * (L + 1)`. -/
theorem zeroCarries_le_of_tail_zero_seven {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 7 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 7 ∣ (D y)[p]'hp) :
    zeroCarries x y ≤ 2 * (L + 1) := by
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold zeroCarries zc
  have hle_bad : ∑ k ∈ Finset.range (D (x + y)).length,
      (if digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) ≤
      ∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      have hnx : k ∉ Finset.Ico ((D x).length - (L + 1)) (D x).length :=
        fun h => hk (Finset.mem_union_left _ h)
      have hny : k ∉ Finset.Ico ((D y).length - (L + 1)) (D y).length :=
        fun h => hk (Finset.mem_union_right _ h)
      have hdx := tail_zero_seven_digit_in hx hnx
      have hdy := tail_zero_seven_digit_in hy hny
      have hstep := digit_add_carryAt x y k
      have hc := carryAt_le_one x y k
      have hno : ¬ (digit (x + y) k = 0 ∧ carryAt x y (k + 1) = 1) := by omega
      rw [if_neg hno]
  have hcard : (∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad_card : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]
    omega
  exact hle_bad.trans (hcard.trans hBad_card)

/-- **Every carry in the common `{0, 7}`-tail produces a non-`{0, 7}` digit (`4` or `5`)**:
for any `x, y` whose digits past left-index `L` are divisible by `7`,
`carries x y ≤ bad7 (x + y) + 2 * (L + 1)`. -/
theorem carries_le_bad7_add_of_tail_zero_seven {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 7 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 7 ∣ (D y)[p]'hp) :
    carries x y ≤ bad7 (x + y) + 2 * (L + 1) := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  rw [← sum_carryAt_eq_carries hxy_lt, bad7_eq_sum_digit]
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  have hpt : ∀ k ∈ Finset.range M,
      carryAt x y (k + 1) ≤
        (if digit (x + y) k ≠ 0 ∧ digit (x + y) k ≠ 7 then 1 else 0) +
        (if k ∈ Bad then 1 else 0) := by
    intro k _
    have hc1 := carryAt_le_one x y (k + 1)
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; omega
    · rw [if_neg hk]
      have hnx : k ∉ Finset.Ico ((D x).length - (L + 1)) (D x).length :=
        fun h => hk (Finset.mem_union_left _ h)
      have hny : k ∉ Finset.Ico ((D y).length - (L + 1)) (D y).length :=
        fun h => hk (Finset.mem_union_right _ h)
      have hdx := tail_zero_seven_digit_in hx hnx
      have hdy := tail_zero_seven_digit_in hy hny
      have hstep := digit_add_carryAt x y k
      have hc0 := carryAt_le_one x y k
      by_cases hcout : carryAt x y (k + 1) = 1
      · have hbad : digit (x + y) k ≠ 0 ∧ digit (x + y) k ≠ 7 := by omega
        rw [hcout, if_pos hbad]
      · have h0 : carryAt x y (k + 1) = 0 := by omega
        rw [h0]
        omega
  have hsum : ∑ k ∈ Finset.range M, carryAt x y (k + 1) ≤
      (∑ k ∈ Finset.range M, if digit (x + y) k ≠ 0 ∧ digit (x + y) k ≠ 7 then 1 else 0) +
      (∑ k ∈ Finset.range M, if k ∈ Bad then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hcard : (∑ k ∈ Finset.range M, if k ∈ Bad then 1 else 0) ≤ 2 * (L + 1) := by
    rw [← Finset.card_filter]
    refine (Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]
    omega
  change ∑ k ∈ Finset.range M, carryAt x y (k + 1) ≤
    (∑ k ∈ Finset.range M, if digit (x + y) k ≠ 0 ∧ digit (x + y) k ≠ 7 then 1 else 0) + 2 * (L + 1)
  omega

/-- **Exact non-increasing `v10` law in `{0, 7}`-tails**:
if both `x, y > 0` have `{0, 7}`-tails past `L` and their lowest nonzero digits lie strictly
inside the `{0, 7}`-tail (`L + 1 + v10 x < (D x).length` and `L + 1 + v10 y < (D y).length`),
then `v10 (x + y) = min (v10 x) (v10 y)` (since `7 + 7 = 14 ≢ 0 (mod 10)`). -/
theorem v10_add_eq_min_of_tail_zero_seven {x y L : ℕ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : ∀ p (hp : p < (D x).length), L < p → 7 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 7 ∣ (D y)[p]'hp)
    (hvx : L + 1 + v10 x < (D x).length) (hvy : L + 1 + v10 y < (D y).length) :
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
    have hdx_in : digit x m = 0 ∨ digit x m = 7 := by
      apply tail_zero_seven_digit_in hx
      intro hmem
      have h1 := (Finset.mem_Ico.mp hmem).1
      have hm_le : m ≤ v10 x := min_le_left _ _
      omega
    have hdy_in : digit y m = 0 ∨ digit y m = 7 := by
      apply tail_zero_seven_digit_in hy
      intro hmem
      have h1 := (Finset.mem_Ico.mp hmem).1
      have hm_le : m ≤ v10 y := min_le_right _ _
      omega
    have hc0 : carryAt x y m = 0 := by
      unfold carryAt
      have hxmod : x % 10 ^ m = 0 := Nat.mod_eq_zero_of_dvd hxm
      have hymod : y % 10 ^ m = 0 := Nat.mod_eq_zero_of_dvd hym
      rw [hxmod, hymod]
      simp
    have hxy0 : digit (x + y) m = 0 := by
      unfold digit
      obtain ⟨q, hq⟩ := hdvd1
      rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    have hstep := digit_add_carryAt x y m
    have hboth0 : digit x m = 0 ∧ digit y m = 0 := by omega
    rcases le_total (v10 x) (v10 y) with hle | hle
    · have hmeq : m = v10 x := min_eq_left hle
      have hdx0 : (x / 10 ^ v10 x) % 10 = 0 := by rw [← hmeq]; exact hboth0.1
      have h10 : 10 ∣ x / 10 ^ v10 x := Nat.dvd_of_mod_eq_zero hdx0
      obtain ⟨q, hq⟩ := h10
      have hsucc : 10 ^ (v10 x + 1) ∣ x := by
        refine ⟨q, ?_⟩
        calc
          x = 10 ^ v10 x * (x / 10 ^ v10 x) := (Nat.mul_div_cancel' (v10_exact hx0).1).symm
          _ = 10 ^ v10 x * (10 * q) := by rw [hq]
          _ = 10 ^ (v10 x + 1) * q := by rw [pow_succ, Nat.mul_assoc]
      exact (v10_exact hx0).2 hsucc
    · have hmeq : m = v10 y := min_eq_right hle
      have hdy0 : (y / 10 ^ v10 y) % 10 = 0 := by rw [← hmeq]; exact hboth0.2
      have h10 : 10 ∣ y / 10 ^ v10 y := Nat.dvd_of_mod_eq_zero hdy0
      obtain ⟨q, hq⟩ := h10
      have hsucc : 10 ^ (v10 y + 1) ∣ y := by
        refine ⟨q, ?_⟩
        calc
          y = 10 ^ v10 y * (y / 10 ^ v10 y) := (Nat.mul_div_cancel' (v10_exact hy0).1).symm
          _ = 10 ^ v10 y * (10 * q) := by rw [hq]
          _ = 10 ^ (v10 y + 1) * q := by rw [pow_succ, Nat.mul_assoc]
      exact (v10_exact hy0).2 hsucc
  have hle : v10 (x + y) ≤ m := by
    by_contra! hgt
    have h1 : 10 ^ (m + 1) ∣ x + y :=
      (Nat.pow_dvd_pow 10 (by omega : m + 1 ≤ v10 (x + y))).trans
        (v10_exact (show 0 < x + y by omega)).1
    exact hnot_succ h1
  omega

/-! ### Part 2: Exact `bad7` queue conservation and `7 ∣ a i` degree collapse on A301743 -/

/-- **Unconditional exact `bad7` conservation law on OEIS A301743**:
for every `n ≥ 11` with `Lag a (n + 1) r`,
`bad7 r + ∑ i ∈ Finset.range (n + 1), bad7 (a i) = ∑ i ∈ Finset.range n, bad7 (a i + a (i + 1))`. -/
theorem bad7_queue_conservation {a : ℕ → ℕ} {n r : ℕ} (lag : Lag a (n + 1) r) :
    bad7 r + ∑ i ∈ Finset.range (n + 1), bad7 (a i) =
      ∑ i ∈ Finset.range n, bad7 (a i + a (i + 1)) := by
  unfold Lag at lag
  have h1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [h1] at lag
  have hlen := congrArg bad7List lag
  rw [bad7List_append, bad7List_digitStr, bad7List_digitStr] at hlen
  change bad7List (D r) + ∑ i ∈ Finset.range (n + 1), bad7 (a i) = _
  unfold sums at hlen
  omega

/-- Constant zero-producing carry ceiling under eventual `7 ∣ a i`. -/
theorem div7_zeroCarries_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, zeroCarries (a i) (a (i + 1)) ≤ 2 * (L + 1) := by
  intro S L i hi
  have htail := greedy_div3_7_9_tail_digits ha (q := 7) (Or.inr (Or.inl rfl)) hdvd
  exact zeroCarries_le_of_tail_zero_seven (htail i hi) (htail (i + 1) (by omega))

/-- **Linear `maxZeroRun` collapse under eventual `7 ∣ a i`**:
collapses `maxZeroRun (D (a n))` from unconditional `O(n²)` down to linear `O(n)`. -/
theorem div7_linear_zeroRun {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    ∃ A B : ℕ, ∀ n, maxZeroRun (D (a n)) ≤ A * n + B := by
  let S := max 12 N
  have hzc_raw := div7_zeroCarries_le ha hdvd
  obtain ⟨L, hzc⟩ : ∃ L, ∀ n ≥ S, zeroCarries (a n) (a (n + 1)) ≤ 2 * (L + 1) :=
    ⟨(Finset.range (max 12 N)).sup (fun t => (D (a t)).length), hzc_raw⟩
  obtain ⟨B0, hB0_sum, hB0_2⟩ : ∃ B0, sumZeroRun a S ≤ B0 ∧ 2 ≤ B0 :=
    ⟨max (sumZeroRun a S) 2, le_max_left _ _, le_max_right _ _⟩
  have hsum_le : ∀ k, sumZeroRun a (S + k) ≤ 2 * (L + 1) * k + B0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      exact hB0_sum
    | succ k ih =>
      have hstep := sumZeroRun_step_zeroCarries ha (n := S + k) (by dsimp only [S]; omega)
      have hz := hzc (S + k) (by omega)
      have hmax : max (sumZeroRun a (S + k)) 2 ≤ 2 * (L + 1) * k + B0 := max_le ih (by omega)
      have heq : S + (k + 1) = (S + k) + 1 := by omega
      rw [heq]
      have hmul : 2 * (L + 1) * (k + 1) = 2 * (L + 1) * k + 2 * (L + 1) := by ring
      omega
  obtain ⟨B1, hB01, hBsup⟩ : ∃ B1, B0 ≤ B1 ∧
      (Finset.range (S + 1)).sup (fun i => maxZeroRun (D (a i))) ≤ B1 :=
    ⟨max B0 ((Finset.range (S + 1)).sup (fun i => maxZeroRun (D (a i)))),
      le_max_left _ _, le_max_right _ _⟩
  refine ⟨2 * (L + 1), B1, fun n => ?_⟩
  by_cases hn : n ≤ S
  · have hmem : n ∈ Finset.range (S + 1) := Finset.mem_range.mpr (by omega)
    have hsup : maxZeroRun (D (a n)) ≤ (Finset.range (S + 1)).sup (fun i => maxZeroRun (D (a i))) :=
      Finset.le_sup (f := fun i => maxZeroRun (D (a i))) hmem
    exact (hsup.trans hBsup).trans (Nat.le_add_left _ _)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show S + 1 ≤ n by omega)
    have h1 : maxZeroRun (D (a ((S + k) + 1))) ≤ sumZeroRun a (S + k) :=
      term_zeroRun_le_sumZeroRun ha (n := S + k) (by dsimp only [S]; omega)
    have h2 := hsum_le k
    have hmul : 2 * (L + 1) * k ≤ 2 * (L + 1) * ((S + k) + 1) := Nat.mul_le_mul_left _ (by omega)
    have heq : S + 1 + k = (S + k) + 1 := by omega
    rw [heq]
    exact h1.trans (h2.trans (Nat.add_le_add hmul hB01))

/-- **Linear `v10` collapse under eventual `7 ∣ a i`**:
collapses `v10 (a n)` from unconditional `O(n²)` down to linear `O(n)`. -/
theorem div7_linear_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    ∃ A B : ℕ, ∀ n, v10 (a n) ≤ A * n + B := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨A, B, hzr⟩ := div7_linear_zeroRun ha hdvd
  exact ⟨A, B, fun n => (v10_le_maxZeroRun (hv.1 n)).trans (hzr n)⟩

/-- **Quadratic decimal-length collapse under eventual `7 ∣ a i`**:
collapses `(D (a n)).length` from unconditional `O(n³)` down to quadratic `O(n²)`. -/
theorem div7_quad_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    ∃ A B : ℕ, ∀ n, (D (a n)).length ≤ A * n * n + B := by
  obtain ⟨A0, B0, hzr⟩ := div7_linear_zeroRun ha hdvd
  refine ⟨2 * A0 + B0 + 1, B0 + 1, fun n => ?_⟩
  have hlen := len_le_nz_mul_maxZeroRun_succ (a n)
  have hnz : nz (a n) ≤ n + 1 := greedy_nz_le_index_all ha n
  have hzr_n := hzr n
  have hprod : nz (a n) * (maxZeroRun (D (a n)) + 1) ≤ (n + 1) * (A0 * n + B0 + 1) :=
    Nat.mul_le_mul hnz (by omega)
  have hquad : (n + 1) * (A0 * n + B0 + 1) ≤ (2 * A0 + B0 + 1) * n * n + (B0 + 1) := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have h1 : 1 ≤ n := by omega
      have hnn : n ≤ n * n := Nat.le_mul_self n
      have hA : A0 * n ≤ A0 * (n * n) := Nat.mul_le_mul_left A0 hnn
      have hB : B0 * n ≤ B0 * (n * n) := Nat.mul_le_mul_left B0 hnn
      nlinarith
  exact hlen.trans (hprod.trans hquad)

/-! ### Part 3: Carry & `nz` queue ceilings and incompatibility with `{subpoly v10 + linear queue}` -/

/-- **Cumulative Kummer carry ceiling from `bad7 r` under eventual `7 ∣ a i`**:
`∑_{i < n} carries (a i) (a (i + 1)) ≤ bad7 r + A * n + B`. -/
theorem div7_sum_carries_le_queue_bad7 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤ bad7 r + A * n + B := by
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  have htail := greedy_div3_7_9_tail_digits ha (q := 7) (Or.inr (Or.inl rfl)) hdvd
  let C_head := ∑ i ∈ Finset.range S, carries (a i) (a (i + 1))
  let B_head := ∑ i ∈ Finset.range S, bad7 (a i)
  refine ⟨3 * (L + 1), C_head + B_head + (L + 1), fun n hn r lag => ?_⟩
  have hcons := bad7_queue_conservation lag
  by_cases hnS : n ≤ S
  · have hsub : Finset.range n ⊆ Finset.range S := fun i hi =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hnS)
    have hle : ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤ C_head :=
      Finset.sum_le_sum_of_subset hsub
    omega
  · have hSn : S ≤ n := by omega
    have hsplit : Finset.range n = Finset.range S ∪ Finset.Ico S n := by
      ext i; simp; omega
    have hdisj : Disjoint (Finset.range S) (Finset.Ico S n) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    have hcar_split : ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) =
        C_head + ∑ i ∈ Finset.Ico S n, carries (a i) (a (i + 1)) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hcar_tail : ∑ i ∈ Finset.Ico S n, carries (a i) (a (i + 1)) ≤
        (∑ i ∈ Finset.Ico S n, bad7 (a i + a (i + 1))) + (n - S) * (2 * (L + 1)) := by
      calc
        ∑ i ∈ Finset.Ico S n, carries (a i) (a (i + 1))
            ≤ ∑ i ∈ Finset.Ico S n, (bad7 (a i + a (i + 1)) + 2 * (L + 1)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiS : S ≤ i := (Finset.mem_Ico.mp hi).1
              exact carries_le_bad7_add_of_tail_zero_seven (htail i hiS) (htail (i + 1) (by omega))
        _ = (∑ i ∈ Finset.Ico S n, bad7 (a i + a (i + 1))) +
              ∑ _i ∈ Finset.Ico S n, (2 * (L + 1)) := Finset.sum_add_distrib
        _ = (∑ i ∈ Finset.Ico S n, bad7 (a i + a (i + 1))) + (n - S) * (2 * (L + 1)) := by
              rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hbad_sums_le : ∑ i ∈ Finset.Ico S n, bad7 (a i + a (i + 1)) ≤
        ∑ i ∈ Finset.range n, bad7 (a i + a (i + 1)) :=
      Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    have hbad_terms : ∑ i ∈ Finset.range (n + 1), bad7 (a i) ≤ B_head + (n + 1 - S) * (L + 1) := by
      have hsp : Finset.range (n + 1) = Finset.range S ∪ Finset.Ico S (n + 1) := by
        ext i; simp; omega
      have hdj : Disjoint (Finset.range S) (Finset.Ico S (n + 1)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      apply Nat.add_le_add_left
      calc
        ∑ i ∈ Finset.Ico S (n + 1), bad7 (a i)
            ≤ ∑ _i ∈ Finset.Ico S (n + 1), (L + 1) := by
              apply Finset.sum_le_sum
              intro i hi
              exact tail_zero_seven_bad7_le (htail i (Finset.mem_Ico.mp hi).1)
        _ = (n + 1 - S) * (L + 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hlin : (n - S) * (2 * (L + 1)) + (n + 1 - S) * (L + 1) ≤ 3 * (L + 1) * n + (L + 1) := by
      have h1 : (n - S) * (2 * (L + 1)) ≤ n * (2 * (L + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (n + 1 - S) * (L + 1) ≤ (n + 1) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 : n * (2 * (L + 1)) + (n + 1) * (L + 1) = 3 * (L + 1) * n + (L + 1) := by ring
      omega
    omega

/-- **Cumulative `nz` ceiling from queue length under eventual `7 ∣ a i`**:
`∑_{i < n} nz (a i) ≤ 18 * (D r).length + A * n + B`. -/
theorem div7_sum_nz_le_queue_len {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      ∑ i ∈ Finset.range n, nz (a i) ≤ 18 * (D r).length + A * n + B := by
  obtain ⟨A0, B0, hcar⟩ := div7_sum_carries_le_queue_bad7 ha hdvd
  refine ⟨9 * A0, 9 * B0 + 1, fun n hn r lag => ?_⟩
  have h1 := greedy_queue_len_add_carries_ge_sum_nz ha hn lag
  have h2 := hcar n hn r lag
  have hbad_le : bad7 r ≤ (D r).length := by
    unfold bad7 bad7List
    exact List.length_filter_le _ _
  have hmul : 9 * (A0 * n) = 9 * A0 * n := by ring
  omega

/-- **Eventual `7 ∣ a i` + linear queue length forces bounded average `nz` and polynomial `v10` growth**. -/
theorem div7_linear_queue_forces_bounded_avg_nz_and_poly_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N C : ℕ} (hdvd : ∀ i ≥ N, 7 ∣ a i)
    (hqueue : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (D r).length ≤ C * n) :
    ∃ K ≥ 1, ∀ n ≥ 11,
      ∑ i ∈ Finset.range n, nz (a i) ≤ K * n ∧
      n ≤ 12 + 2 * (18 * K * ((Finset.range n).sup (fun j => v10 (a j)) + 1) + 1) ^ (2 * K) := by
  obtain ⟨A, B, hnz⟩ := div7_sum_nz_le_queue_len ha hdvd
  let K := 18 * C + A + B + 1
  refine ⟨K, by dsimp only [K]; omega, fun n hn => ?_⟩
  obtain ⟨r, lag, _, _, _⟩ := (actual_queue ha).1.2 n hn
  have h1 := hnz n hn r lag
  have hq := hqueue n hn r lag
  have havg : ∑ i ∈ Finset.range n, nz (a i) ≤ K * n := by
    have h18 : 18 * (D r).length ≤ 18 * (C * n) := Nat.mul_le_mul_left 18 hq
    have hB : B ≤ B * n := Nat.le_mul_of_pos_right B (by omega)
    have hKeq : K * n = 18 * (C * n) + A * n + B * n + n := by dsimp only [K]; ring
    omega
  exact ⟨havg, greedy_avg_nz_v10_uncertainty ha (by dsimp only [K]; omega) havg⟩

/-- **Incompatibility of eventual `7 ∣ a i` with `{sub-polynomial v10 + linear queue length}`**:
if `v10 (a n) = o(n^ε)` and `(D r_n).length ≤ C * n`, then `7 ∤ a i` infinitely often! -/
theorem div7_incompatible_with_subpoly_v10_and_linear_queue {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (v10 (a n) + 1) ^ d < n)
    {C : ℕ} (hqueue : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (D r).length ≤ C * n) :
    ∀ N, ∃ i ≥ N, ¬ (7 ∣ a i) := by
  intro N
  by_contra hall
  push Not at hall
  obtain ⟨K, _, hK⟩ := div7_linear_queue_forces_bounded_avg_nz_and_poly_v10 ha hall hqueue
  obtain ⟨N₀, hN₀⟩ := greedy_subpoly_v10_forces_superlinear_nz ha hsub K
  let n := max N₀ 11
  have hgt := hN₀ n (le_max_left N₀ 11)
  have hle := (hK n (le_max_right N₀ 11)).1
  omega

end Sum301.Div7Collapse
