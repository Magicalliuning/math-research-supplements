import NineDigitFlow

/-!
# Eventual `3 ∣ a i` (`{0, 3, 6, 9}`-tail) exact `bad3` / carry-run bijection and conservation lock
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Establishes an exact mod-3 arithmetic bijection between carry-run endpoints and non-`{0, 3, 6, 9}`
digits in any common `{0, 3, 6, 9}`-tail past left-index `L`:

For any column `k` where `3 ∣ digit x k` and `3 ∣ digit y k`, the base-10 carry equation
`digit x k + digit y k + carryAt x y k = digit (x + y) k + 10 * carryAt x y (k + 1)`
reduces modulo `3` to:
`carryAt x y k ≡ digit (x + y) k + carryAt x y (k + 1) (mod 3)`.
Since `carryAt ∈ {0, 1}`, this yields a **two-sided exact bijection** outside the `≤ 2 * (L + 1)`
prefix columns:
- `digit (x + y) k % 3 = 2  ↔  carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1` (`carryStart`)
- `digit (x + y) k % 3 = 1  ↔  carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0` (`carryEnd`)
- `digit (x + y) k % 3 = 0  ↔  carryAt x y k = carryAt x y (k + 1)`.

Consequences formalized unconditionally and on OEIS A301743:
1. **Two-sided bijection & balance (`carryStarts_le_dMod3_2_of_tail_div3`,
   `dMod3_2_le_carryStarts_of_tail_div3`, `carryEnds_le_dMod3_1_of_tail_div3`,
   `dMod3_1_le_carryEnds_of_tail_div3`, `two_mul_carryStarts_le_bad3_of_tail_div3`,
   `bad3_le_two_mul_carryStarts_of_tail_div3`, `zeroCarryStart_le_of_tail_div3`,
   `two_mul_carries_le_two_nzDeficit_add_bad3_of_tail_div3`)**:
   - Both `dMod3_1 (x + y)` and `dMod3_2 (x + y)` agree with `carryStarts x y` up to `2 * (L + 1)`,
     and `bad3 (x + y)` agrees with `2 * carryStarts x y` up to `2 * (L + 1)` in BOTH directions!
   - Zero-producing carry starts (`c_in = 0, c_out = 1, dz = 0`) are bounded by `2 * (L + 1)`.
   - `2 * carries x y ≤ 2 * nzDeficit x y + bad3 (x + y) + 2 * (L + 1)`.
2. **Exact `bad3` queue conservation and two-sided `bad3 r ↔ 2 * ∑ carryStarts` lock on A301743
   (`bad3_queue_conservation`, `div3_two_mul_sum_carryStarts_le_queue_bad3`,
   `div3_queue_bad3_le_two_mul_sum_carryStarts`, `div3_two_mul_sum_freeDeaths_add_absorbs_le`,
   `div3_two_mul_sum_carries_le`, `div3_linear_queue_implies_linear_carryStarts_and_ends`)**:
   - Under eventual `3 ∣ a i`, `bad3 r` and `2 * ∑_{i < n} carryStarts (a i) (a (i + 1))`
     are locked within `O(n)` of each other in BOTH directions!
   - Under eventual `3 ∣ a i` and linear queue length, `∑ carryStarts`, `∑ freeCarryDeaths`,
     and `∑ carryAbsorbs` are all forced to be linear `O(n)`.
-/

namespace Sum301.Div3Collapse
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ModObstructions Sum301.Transport
open Sum301.ZeroCarries Sum301.ExactFlow Sum301.StuckTransfer Sum301.Div7Collapse
open Sum301.Div9AndDualStuck Sum301.ZeroDigitBalance Sum301.NineDigitFlow
open scoped Classical

/-! ### Part 1: Mod-3 digit counters (`bad3`, `dMod3_1`, `dMod3_2`) -/

/-- Count of digits not divisible by `3` in a digit list. -/
def bad3List (l : List ℕ) : ℕ := (l.filter (fun d => decide (d % 3 ≠ 0))).length

/-- Count of digits `≡ 1 (mod 3)` in a digit list. -/
def dMod3_1List (l : List ℕ) : ℕ := (l.filter (fun d => decide (d % 3 = 1))).length

/-- Count of digits `≡ 2 (mod 3)` in a digit list. -/
def dMod3_2List (l : List ℕ) : ℕ := (l.filter (fun d => decide (d % 3 = 2))).length

def bad3 (z : ℕ) : ℕ := bad3List (D z)
def dMod3_1 (z : ℕ) : ℕ := dMod3_1List (D z)
def dMod3_2 (z : ℕ) : ℕ := dMod3_2List (D z)

private theorem bad3List_append (l1 l2 : List ℕ) :
    bad3List (l1 ++ l2) = bad3List l1 + bad3List l2 := by
  unfold bad3List; rw [List.filter_append, List.length_append]

private theorem bad3List_reverse (l : List ℕ) : bad3List l.reverse = bad3List l := by
  unfold bad3List; rw [List.filter_reverse, List.length_reverse]

private theorem dMod3_1List_reverse (l : List ℕ) : dMod3_1List l.reverse = dMod3_1List l := by
  unfold dMod3_1List; rw [List.filter_reverse, List.length_reverse]

private theorem dMod3_2List_reverse (l : List ℕ) : dMod3_2List l.reverse = dMod3_2List l := by
  unfold dMod3_2List; rw [List.filter_reverse, List.length_reverse]

private theorem bad3List_digitStr (g : ℕ → ℕ) (n : ℕ) :
    bad3List (digitStr g n) = ∑ i ∈ Finset.range n, bad3 (g i) := by
  induction n with
  | zero => simp [digitStr, bad3List]
  | succ n ih =>
    have hstep : digitStr g (n + 1) = digitStr g n ++ D (g n) := by
      unfold digitStr D
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hstep, bad3List_append, ih, Finset.sum_range_succ, bad3]

private theorem digit_eq_getD_digits_d3 (z k : ℕ) :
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

private theorem digit_eq_D_getElem_d3 {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  have hk' : k < (Nat.digits 10 z).length := by simpa [D] using hk
  rw [digit_eq_getD_digits_d3, List.getD_eq_getElem _ _ hk']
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

private theorem digit_eq_zero_of_len_le_d3 {z k : ℕ} (hk : (D z).length ≤ k) :
    digit z k = 0 := by
  have hdig : (Nat.digits 10 z).length ≤ k := by simpa [D] using hk
  have hlt : z < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp hdig
  unfold digit
  rw [Nat.div_eq_of_lt hlt]

private theorem filter_length_eq_sum_getD (p : ℕ → Prop) [DecidablePred p] (l : List ℕ) :
    (l.filter (fun d => decide (p d))).length =
      ∑ i ∈ Finset.range l.length, if p (l.getD i 0) then 1 else 0 := by
  induction l with
  | nil => simp
  | cons d t ih =>
    rw [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← ih]
    by_cases hd : p d
    · rw [if_pos (by simpa using hd), if_pos hd, List.length_cons]
    · rw [if_neg (by simpa using hd), if_neg hd]
      omega

theorem bad3_eq_sum_digit (z : ℕ) :
    bad3 z = ∑ k ∈ Finset.range (D z).length, if digit z k % 3 ≠ 0 then 1 else 0 := by
  have h1 : bad3 z = bad3List (Nat.digits 10 z) := by unfold bad3 D; exact bad3List_reverse _
  rw [h1, bad3List, filter_length_eq_sum_getD]
  have hlen : (Nat.digits 10 z).length = (D z).length := by simp [D]
  rw [hlen]
  exact Finset.sum_congr rfl (fun k _ => by rw [digit_eq_getD_digits_d3])

theorem dMod3_1_eq_sum_digit (z : ℕ) :
    dMod3_1 z = ∑ k ∈ Finset.range (D z).length, if digit z k % 3 = 1 then 1 else 0 := by
  have h1 : dMod3_1 z = dMod3_1List (Nat.digits 10 z) := by unfold dMod3_1 D; exact dMod3_1List_reverse _
  rw [h1, dMod3_1List, filter_length_eq_sum_getD]
  have hlen : (Nat.digits 10 z).length = (D z).length := by simp [D]
  rw [hlen]
  exact Finset.sum_congr rfl (fun k _ => by rw [digit_eq_getD_digits_d3])

theorem dMod3_2_eq_sum_digit (z : ℕ) :
    dMod3_2 z = ∑ k ∈ Finset.range (D z).length, if digit z k % 3 = 2 then 1 else 0 := by
  have h1 : dMod3_2 z = dMod3_2List (Nat.digits 10 z) := by unfold dMod3_2 D; exact dMod3_2List_reverse _
  rw [h1, dMod3_2List, filter_length_eq_sum_getD]
  have hlen : (Nat.digits 10 z).length = (D z).length := by simp [D]
  rw [hlen]
  exact Finset.sum_congr rfl (fun k _ => by rw [digit_eq_getD_digits_d3])

/-- Exact partition `bad3 z = dMod3_1 z + dMod3_2 z`. -/
theorem bad3_eq_dMod3_1_add_dMod3_2 (z : ℕ) :
    bad3 z = dMod3_1 z + dMod3_2 z := by
  rw [bad3_eq_sum_digit, dMod3_1_eq_sum_digit, dMod3_2_eq_sum_digit, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> omega

/-- Any integer whose digits past left-index `L` are divisible by `3` has `bad3 z ≤ L + 1`. -/
theorem tail_div3_bad3_le {z L : ℕ}
    (htail : ∀ p (hp : p < (D z).length), L < p → 3 ∣ (D z)[p]'hp) :
    bad3 z ≤ L + 1 := by
  unfold bad3 bad3List
  rw [filter_length_eq_sum_getD]
  have hsplit : ∑ i ∈ Finset.range (D z).length,
      (if (D z).getD i 0 % 3 ≠ 0 then 1 else 0) ≤
      ∑ i ∈ Finset.range (D z).length, if i ≤ L then 1 else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi_lt : i < (D z).length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hi_lt]
    by_cases hiL : i ≤ L
    · rw [if_pos hiL]; split_ifs <;> omega
    · rw [if_neg hiL]
      have hdvd : 3 ∣ (D z)[i]'hi_lt := htail i hi_lt (by omega)
      have hmod0 : (D z)[i]'hi_lt % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod0]
  have hcard : (∑ i ∈ Finset.range (D z).length, if i ≤ L then 1 else 0) ≤ L + 1 := by
    rw [← Finset.card_filter]
    have hsub : (Finset.range (D z).length).filter (fun i => i ≤ L) ⊆ Finset.range (L + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  exact hsplit.trans hcard

private theorem tail_div3_digit_dvd {z L k : ℕ}
    (htail : ∀ p (hp : p < (D z).length), L < p → 3 ∣ (D z)[p]'hp)
    (hnot : k ∉ Finset.Ico ((D z).length - (L + 1)) (D z).length) :
    3 ∣ digit z k := by
  by_cases hlen : (D z).length ≤ k
  · rw [digit_eq_zero_of_len_le_d3 hlen]; exact dvd_zero 3
  · have hk_lt : k < (D z).length := by omega
    have hk_low : k < (D z).length - (L + 1) := by
      by_contra! hge
      exact hnot (Finset.mem_Ico.mpr ⟨hge, hk_lt⟩)
    rw [digit_eq_D_getElem_d3 hk_lt]
    exact htail ((D z).length - 1 - k) (by omega) (by omega)

/-! ### Part 2: Exact two-sided bijection between carry endpoints and mod-3 digits in `{0, 3, 6, 9}`-tails -/

/-- Every carry start outside `Bad` produces a digit `≡ 2 (mod 3)`:
`carryStarts x y ≤ dMod3_2 (x + y) + 2 * (L + 1)`. -/
theorem carryStarts_le_dMod3_2_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    carryStarts x y ≤ dMod3_2 (x + y) + 2 * (L + 1) := by
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryStarts carryStartM
  rw [dMod3_2_eq_sum_digit]
  have hle : ∑ k ∈ Finset.range (D (x + y)).length,
      (if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) ≤
      ∑ k ∈ Finset.range (D (x + y)).length,
      ((if digit (x + y) k % 3 = 2 then 1 else 0) + (if k ∈ Bad then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      obtain ⟨qx, hqx⟩ := tail_div3_digit_dvd hx (fun h => hk (Finset.mem_union_left _ h))
      obtain ⟨qy, hqy⟩ := tail_div3_digit_dvd hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      split_ifs <;> omega
  rw [Finset.sum_add_distrib] at hle
  have hcard : (∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  omega

/-- Conversely, every digit `≡ 2 (mod 3)` outside `Bad` MUST be a carry start:
`dMod3_2 (x + y) ≤ carryStarts x y + 2 * (L + 1)`. -/
theorem dMod3_2_le_carryStarts_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    dMod3_2 (x + y) ≤ carryStarts x y + 2 * (L + 1) := by
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryStarts carryStartM
  rw [dMod3_2_eq_sum_digit]
  have hle : ∑ k ∈ Finset.range (D (x + y)).length,
      (if digit (x + y) k % 3 = 2 then 1 else 0) ≤
      ∑ k ∈ Finset.range (D (x + y)).length,
      ((if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) +
       (if k ∈ Bad then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      obtain ⟨qx, hqx⟩ := tail_div3_digit_dvd hx (fun h => hk (Finset.mem_union_left _ h))
      obtain ⟨qy, hqy⟩ := tail_div3_digit_dvd hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
      have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
      split_ifs <;> omega
  rw [Finset.sum_add_distrib] at hle
  have hcard : (∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  omega

/-- Every carry termination (`freeCarryDeaths + carryAbsorbs = carryStarts`) outside `Bad`
produces a digit `≡ 1 (mod 3)`: `carryStarts x y ≤ dMod3_1 (x + y) + 2 * (L + 1)`. -/
theorem carryStarts_le_dMod3_1_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    carryStarts x y ≤ dMod3_1 (x + y) + 2 * (L + 1) := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have heq_end : carryStarts x y = carryEndM x y M := by
    unfold carryStarts
    have h := carryStartM_eq_carryEndM_add_carryAt x y M
    rw [carryAt_eq_zero_of_lt hxy_lt, Nat.add_zero] at h
    exact h
  rw [heq_end]
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryEndM
  rw [dMod3_1_eq_sum_digit]
  have hle : ∑ k ∈ Finset.range M,
      (if carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0 then 1 else 0) ≤
      ∑ k ∈ Finset.range M,
      ((if digit (x + y) k % 3 = 1 then 1 else 0) + (if k ∈ Bad then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      obtain ⟨qx, hqx⟩ := tail_div3_digit_dvd hx (fun h => hk (Finset.mem_union_left _ h))
      obtain ⟨qy, hqy⟩ := tail_div3_digit_dvd hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      split_ifs <;> omega
  rw [Finset.sum_add_distrib] at hle
  have hcard : (∑ k ∈ Finset.range M, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  dsimp only [M] at *
  omega

/-- Conversely, every digit `≡ 1 (mod 3)` outside `Bad` MUST be a carry termination:
`dMod3_1 (x + y) ≤ carryStarts x y + 2 * (L + 1)`. -/
theorem dMod3_1_le_carryStarts_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    dMod3_1 (x + y) ≤ carryStarts x y + 2 * (L + 1) := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have heq_end : carryStarts x y = carryEndM x y M := by
    unfold carryStarts
    have h := carryStartM_eq_carryEndM_add_carryAt x y M
    rw [carryAt_eq_zero_of_lt hxy_lt, Nat.add_zero] at h
    exact h
  rw [heq_end]
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryEndM
  rw [dMod3_1_eq_sum_digit]
  have hle : ∑ k ∈ Finset.range M,
      (if digit (x + y) k % 3 = 1 then 1 else 0) ≤
      ∑ k ∈ Finset.range M,
      ((if carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0 then 1 else 0) +
       (if k ∈ Bad then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      obtain ⟨qx, hqx⟩ := tail_div3_digit_dvd hx (fun h => hk (Finset.mem_union_left _ h))
      obtain ⟨qy, hqy⟩ := tail_div3_digit_dvd hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
      have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
      split_ifs <;> omega
  rw [Finset.sum_add_distrib] at hle
  have hcard : (∑ k ∈ Finset.range M, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  dsimp only [M] at *
  omega

/-- **Tight two-sided `2 * carryStarts ↔ bad3 (x + y)` lock in `{0, 3, 6, 9}`-tails** (upper bound on `2 * carryStarts`):
since carry starts and carry ends are disjoint columns,
`2 * carryStarts x y ≤ bad3 (x + y) + 2 * (L + 1)`. -/
theorem two_mul_carryStarts_le_bad3_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    2 * carryStarts x y ≤ bad3 (x + y) + 2 * (L + 1) := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have heq_end : carryStarts x y = carryEndM x y M := by
    unfold carryStarts
    have h := carryStartM_eq_carryEndM_add_carryAt x y M
    rw [carryAt_eq_zero_of_lt hxy_lt, Nat.add_zero] at h
    exact h
  have h2 : 2 * carryStarts x y = carryStartM x y M + carryEndM x y M := by
    change 2 * carryStartM x y M = carryStartM x y M + carryEndM x y M
    change carryStartM x y M = carryEndM x y M at heq_end
    omega
  rw [h2, bad3_eq_sum_digit]
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryStartM carryEndM
  have hle : ∑ k ∈ Finset.range M,
      ((if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) +
       (if carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0 then 1 else 0)) ≤
      ∑ k ∈ Finset.range M,
      ((if digit (x + y) k % 3 ≠ 0 then 1 else 0) + (if k ∈ Bad then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      obtain ⟨qx, hqx⟩ := tail_div3_digit_dvd hx (fun h => hk (Finset.mem_union_left _ h))
      obtain ⟨qy, hqy⟩ := tail_div3_digit_dvd hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
  have hcard : (∑ k ∈ Finset.range M, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  dsimp only [M] at *
  omega

/-- **Reverse direction of the `2 * carryStarts ↔ bad3 (x + y)` lock in `{0, 3, 6, 9}`-tails**:
`bad3 (x + y) ≤ 2 * carryStarts x y + 2 * (L + 1)`. -/
theorem bad3_le_two_mul_carryStarts_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    bad3 (x + y) ≤ 2 * carryStarts x y + 2 * (L + 1) := by
  let M := (D (x + y)).length
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  have heq_end : carryStarts x y = carryEndM x y M := by
    unfold carryStarts
    have h := carryStartM_eq_carryEndM_add_carryAt x y M
    rw [carryAt_eq_zero_of_lt hxy_lt, Nat.add_zero] at h
    exact h
  have h2 : 2 * carryStarts x y = carryStartM x y M + carryEndM x y M := by
    change 2 * carryStartM x y M = carryStartM x y M + carryEndM x y M
    change carryStartM x y M = carryEndM x y M at heq_end
    omega
  rw [h2, bad3_eq_sum_digit]
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  unfold carryStartM carryEndM
  have hle : ∑ k ∈ Finset.range M,
      (if digit (x + y) k % 3 ≠ 0 then 1 else 0) ≤
      ∑ k ∈ Finset.range M,
      (((if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 then 1 else 0) +
        (if carryAt x y k = 1 ∧ carryAt x y (k + 1) = 0 then 1 else 0)) +
       (if k ∈ Bad then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      obtain ⟨qx, hqx⟩ := tail_div3_digit_dvd hx (fun h => hk (Finset.mem_union_left _ h))
      obtain ⟨qy, hqy⟩ := tail_div3_digit_dvd hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      have hc_le : carryAt x y k ≤ 1 := carryAt_le_one x y k
      have hc1_le : carryAt x y (k + 1) ≤ 1 := carryAt_le_one x y (k + 1)
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
  have hcard : (∑ k ∈ Finset.range M, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  dsimp only [M] at *
  omega

/-- **1-to-1 carry-to-`nzDeficit` + `bad3 / 2` lock in `{0, 3, 6, 9}`-tails**:
`2 * carries x y ≤ 2 * nzDeficit x y + bad3 (x + y) + 2 * (L + 1)`. -/
theorem two_mul_carries_le_two_nzDeficit_add_bad3_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    2 * carries x y ≤ 2 * nzDeficit x y + bad3 (x + y) + 2 * (L + 1) := by
  have h1 := carries_le_nzDeficit_add_carryStarts x y
  have h2 := two_mul_carryStarts_le_bad3_of_tail_div3 hx hy
  omega

/-- Zero-producing carry starts (`c_in = 0, c_out = 1, dz = 0`) are impossible in `{0, 3, 6, 9}`-tails. -/
theorem zeroCarryStart_le_of_tail_div3 {x y L : ℕ}
    (hx : ∀ p (hp : p < (D x).length), L < p → 3 ∣ (D x)[p]'hp)
    (hy : ∀ p (hp : p < (D y).length), L < p → 3 ∣ (D y)[p]'hp) :
    (∑ k ∈ Finset.range (D (x + y)).length,
      if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 ∧ digit (x + y) k = 0 then 1 else 0) ≤
      2 * (L + 1) := by
  let Bad := Finset.Ico ((D x).length - (L + 1)) (D x).length ∪
    Finset.Ico ((D y).length - (L + 1)) (D y).length
  have hle : ∑ k ∈ Finset.range (D (x + y)).length,
      (if carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 ∧ digit (x + y) k = 0 then 1 else 0) ≤
      ∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ Bad
    · rw [if_pos hk]; split_ifs <;> omega
    · rw [if_neg hk]
      obtain ⟨qx, hqx⟩ := tail_div3_digit_dvd hx (fun h => hk (Finset.mem_union_left _ h))
      obtain ⟨qy, hqy⟩ := tail_div3_digit_dvd hy (fun h => hk (Finset.mem_union_right _ h))
      have hstep := digit_add_carryAt x y k
      have hno : ¬ (carryAt x y k = 0 ∧ carryAt x y (k + 1) = 1 ∧ digit (x + y) k = 0) := by omega
      rw [if_neg hno]
  have hcard : (∑ k ∈ Finset.range (D (x + y)).length, if k ∈ Bad then 1 else 0) ≤ Bad.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  have hBad : Bad.card ≤ 2 * (L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  exact hle.trans (hcard.trans hBad)

/-! ### Part 3: Exact `bad3` queue conservation and two-sided lock on OEIS A301743 -/

/-- Exact `bad3` queue conservation on OEIS A301743:
`bad3 r + ∑ i ∈ Finset.range (n + 1), bad3 (a i) = ∑ i ∈ Finset.range n, bad3 (a i + a (i + 1))`. -/
theorem bad3_queue_conservation {a : ℕ → ℕ} {n r : ℕ} (lag : Lag a (n + 1) r) :
    bad3 r + ∑ i ∈ Finset.range (n + 1), bad3 (a i) =
      ∑ i ∈ Finset.range n, bad3 (a i + a (i + 1)) := by
  unfold Lag at lag
  have h1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [h1] at lag
  have hlen := congrArg bad3List lag
  rw [bad3List_append, bad3List_digitStr, bad3List_digitStr] at hlen
  change bad3List (D r) + ∑ i ∈ Finset.range (n + 1), bad3 (a i) = _
  unfold sums at hlen
  omega

/-- **Upper bound of the `div3` carry-start lock on A301743**:
under eventual `3 ∣ a i`, `2 * ∑_{i < n} carryStarts (a i) (a (i + 1)) ≤ bad3 r + A * n + B`. -/
theorem div3_two_mul_sum_carryStarts_le_queue_bad3 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 3 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      2 * ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) ≤ bad3 r + A * n + B := by
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  have htail := greedy_div3_7_9_tail_digits ha (q := 3) (Or.inl rfl) hdvd
  let C_head := 2 * ∑ i ∈ Finset.range S, carryStarts (a i) (a (i + 1))
  let B_head := ∑ i ∈ Finset.range S, bad3 (a i)
  refine ⟨3 * (L + 1), C_head + B_head + (L + 1), fun n _ r lag => ?_⟩
  have hcons := bad3_queue_conservation lag
  by_cases hnS : n ≤ S
  · have hsub : Finset.range n ⊆ Finset.range S := Finset.range_mono hnS
    have hle : 2 * ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) ≤ C_head :=
      Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hsub)
    omega
  · have hsplit : Finset.range n = Finset.range S ∪ Finset.Ico S n := by ext i; simp; omega
    have hdisj : Disjoint (Finset.range S) (Finset.Ico S n) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    have hcs_split : 2 * ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) =
        C_head + 2 * ∑ i ∈ Finset.Ico S n, carryStarts (a i) (a (i + 1)) := by
      rw [hsplit, Finset.sum_union hdisj, Nat.mul_add]
    have hcs_tail : 2 * ∑ i ∈ Finset.Ico S n, carryStarts (a i) (a (i + 1)) ≤
        (∑ i ∈ Finset.Ico S n, bad3 (a i + a (i + 1))) + (n - S) * (2 * (L + 1)) := by
      rw [Finset.mul_sum]
      calc
        ∑ i ∈ Finset.Ico S n, 2 * carryStarts (a i) (a (i + 1))
            ≤ ∑ i ∈ Finset.Ico S n, (bad3 (a i + a (i + 1)) + 2 * (L + 1)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiS : S ≤ i := (Finset.mem_Ico.mp hi).1
              exact two_mul_carryStarts_le_bad3_of_tail_div3 (htail i hiS) (htail (i + 1) (by omega))
        _ = (∑ i ∈ Finset.Ico S n, bad3 (a i + a (i + 1))) +
              ∑ _i ∈ Finset.Ico S n, (2 * (L + 1)) := Finset.sum_add_distrib
        _ = (∑ i ∈ Finset.Ico S n, bad3 (a i + a (i + 1))) + (n - S) * (2 * (L + 1)) := by
              rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hbad_sums_le : ∑ i ∈ Finset.Ico S n, bad3 (a i + a (i + 1)) ≤
        ∑ i ∈ Finset.range n, bad3 (a i + a (i + 1)) :=
      Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    have hbad_terms : ∑ i ∈ Finset.range (n + 1), bad3 (a i) ≤ B_head + (n + 1 - S) * (L + 1) := by
      have hsp : Finset.range (n + 1) = Finset.range S ∪ Finset.Ico S (n + 1) := by
        ext i; simp; omega
      have hdj : Disjoint (Finset.range S) (Finset.Ico S (n + 1)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      apply Nat.add_le_add_left
      calc
        ∑ i ∈ Finset.Ico S (n + 1), bad3 (a i)
            ≤ ∑ _i ∈ Finset.Ico S (n + 1), (L + 1) :=
              Finset.sum_le_sum (fun i hi => tail_div3_bad3_le (htail i (Finset.mem_Ico.mp hi).1))
        _ = (n + 1 - S) * (L + 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hlin : (n - S) * (2 * (L + 1)) + (n + 1 - S) * (L + 1) ≤ 3 * (L + 1) * n + (L + 1) := by
      have h1 : (n - S) * (2 * (L + 1)) ≤ n * (2 * (L + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (n + 1 - S) * (L + 1) ≤ (n + 1) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 : n * (2 * (L + 1)) + (n + 1) * (L + 1) = 3 * (L + 1) * n + (L + 1) := by ring
      omega
    omega

/-- **Lower bound of the `div3` carry-start lock on A301743**:
under eventual `3 ∣ a i`, `bad3 r ≤ 2 * ∑_{i < n} carryStarts (a i) (a (i + 1)) + A * n + B`. -/
theorem div3_queue_bad3_le_two_mul_sum_carryStarts {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 3 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      bad3 r ≤ 2 * ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) + A * n + B := by
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  have htail := greedy_div3_7_9_tail_digits ha (q := 3) (Or.inl rfl) hdvd
  let B_head := ∑ i ∈ Finset.range S, bad3 (a i + a (i + 1))
  refine ⟨2 * (L + 1), B_head, fun n _ r lag => ?_⟩
  have hcons := bad3_queue_conservation lag
  by_cases hnS : n ≤ S
  · have hsub : Finset.range n ⊆ Finset.range S := Finset.range_mono hnS
    have hle : ∑ i ∈ Finset.range n, bad3 (a i + a (i + 1)) ≤ B_head :=
      Finset.sum_le_sum_of_subset hsub
    omega
  · have hsplit : Finset.range n = Finset.range S ∪ Finset.Ico S n := by ext i; simp; omega
    have hdisj : Disjoint (Finset.range S) (Finset.Ico S n) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    have hb_split : ∑ i ∈ Finset.range n, bad3 (a i + a (i + 1)) =
        B_head + ∑ i ∈ Finset.Ico S n, bad3 (a i + a (i + 1)) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hb_tail : ∑ i ∈ Finset.Ico S n, bad3 (a i + a (i + 1)) ≤
        (2 * ∑ i ∈ Finset.Ico S n, carryStarts (a i) (a (i + 1))) + (n - S) * (2 * (L + 1)) := by
      calc
        ∑ i ∈ Finset.Ico S n, bad3 (a i + a (i + 1))
            ≤ ∑ i ∈ Finset.Ico S n, (2 * carryStarts (a i) (a (i + 1)) + 2 * (L + 1)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiS : S ≤ i := (Finset.mem_Ico.mp hi).1
              exact bad3_le_two_mul_carryStarts_of_tail_div3 (htail i hiS) (htail (i + 1) (by omega))
        _ = (∑ i ∈ Finset.Ico S n, 2 * carryStarts (a i) (a (i + 1))) +
              ∑ _i ∈ Finset.Ico S n, (2 * (L + 1)) := Finset.sum_add_distrib
        _ = (2 * ∑ i ∈ Finset.Ico S n, carryStarts (a i) (a (i + 1))) + (n - S) * (2 * (L + 1)) := by
              rw [← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hcs_le : ∑ i ∈ Finset.Ico S n, carryStarts (a i) (a (i + 1)) ≤
        ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) :=
      Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    have hlin : (n - S) * (2 * (L + 1)) ≤ 2 * (L + 1) * n := by
      calc
        (n - S) * (2 * (L + 1)) ≤ n * (2 * (L + 1)) := Nat.mul_le_mul_right _ (Nat.sub_le n S)
        _ = 2 * (L + 1) * n := Nat.mul_comm _ _
    omega

/-- Under eventual `3 ∣ a i`, cumulative `freeCarryDeaths + carryAbsorbs` is capped by `(bad3 r + O(n)) / 2`. -/
theorem div3_two_mul_sum_freeDeaths_add_absorbs_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 3 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      2 * ∑ i ∈ Finset.range n, (freeCarryDeaths (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) ≤
        bad3 r + A * n + B := by
  obtain ⟨A, B, hcs⟩ := div3_two_mul_sum_carryStarts_le_queue_bad3 ha hdvd
  refine ⟨A, B, fun n hn r lag => ?_⟩
  have heq : ∑ i ∈ Finset.range n,
      (freeCarryDeaths (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) =
      ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) :=
    Finset.sum_congr rfl (fun i _ => (carryStarts_eq_freeDeaths_add_absorbs (a i) (a (i + 1))).symm)
  rw [heq]
  exact hcs n hn r lag

/-- Under eventual `3 ∣ a i`, cumulative carries are locked 1-to-1 to `∑ nzDeficit + (bad3 r) / 2 + O(n)`. -/
theorem div3_two_mul_sum_carries_le {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (hdvd : ∀ i ≥ N, 3 ∣ a i) :
    ∃ A B : ℕ, ∀ n ≥ 11, ∀ r, Lag a (n + 1) r →
      2 * ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤
        2 * (∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1))) + bad3 r + A * n + B := by
  obtain ⟨A, B, hcs⟩ := div3_two_mul_sum_carryStarts_le_queue_bad3 ha hdvd
  refine ⟨A, B, fun n hn r lag => ?_⟩
  have h1 : ∑ i ∈ Finset.range n, carries (a i) (a (i + 1)) ≤
      (∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1))) +
      ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => carries_le_nzDeficit_add_carryStarts (a i) (a (i + 1)))
  have h2 := hcs n hn r lag
  omega

/-- Under eventual `3 ∣ a i` and linear queue length `(D r).length ≤ C * n + D`,
cumulative `carryStarts`, `freeCarryDeaths`, and `carryAbsorbs` are all linear `O(n)`. -/
theorem div3_linear_queue_implies_linear_carryStarts_and_ends {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N C Dq : ℕ} (hdvd : ∀ i ≥ N, 3 ∣ a i)
    (hlin : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (D r).length ≤ C * n + Dq) :
    ∃ A B : ℕ, ∀ n ≥ 11,
      2 * ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) ≤ A * n + B ∧
      2 * ∑ i ∈ Finset.range n, (freeCarryDeaths (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) ≤
        A * n + B := by
  obtain ⟨A0, B0, hcs⟩ := div3_two_mul_sum_carryStarts_le_queue_bad3 ha hdvd
  refine ⟨A0 + C, B0 + Dq, fun n hn => ?_⟩
  obtain ⟨r, hlag, _, _, _⟩ := (actual_queue ha).1.2 n hn
  have hlag' : Lag a (n + 1) r := hlag
  have hbad_le : bad3 r ≤ (D r).length := by
    unfold bad3 bad3List
    exact List.length_filter_le _ _
  have hq := hlin n hn r hlag'
  have h1 := hcs n hn r hlag'
  have heq : ∑ i ∈ Finset.range n,
      (freeCarryDeaths (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) =
      ∑ i ∈ Finset.range n, carryStarts (a i) (a (i + 1)) :=
    Finset.sum_congr rfl (fun i _ => (carryStarts_eq_freeDeaths_add_absorbs (a i) (a (i + 1))).symm)
  have hcomb : bad3 r + A0 * n + B0 ≤ (A0 + C) * n + (B0 + Dq) := by
    have : (A0 + C) * n = A0 * n + C * n := by ring
    omega
  rw [heq]
  exact ⟨h1.trans hcomb, h1.trans hcomb⟩

end Sum301.Div3Collapse
