import MissingForest
import ZeroRunCorridors

/-!
# Opposite-Parity Missing-Ancestor Annihilation, `10 * m` Gateway Lock, and Zeroless Prefix Closure

Extends `PrefixCone` and `MissingForest` with sharp parity-locking obstructions on missing decimal
prefixes and exact unconditional lower bounds on small attained integers (zero computation):

* `missing_proper_prefix_locks_parity_and_half_zero`: if `word m` is a proper prefix of `W k` and
  `m` has not appeared before step `k`, then `(cut k + |word m|) % 2 = 0`, `(W k).getD |word m| 0 = 0`,
  and `D ((cut k + |word m|) / 2) = 0`.
* `attained_missing_prefixes_same_parity`: ALL proper decimal prefixes of `a (k + 1)` that did not
  appear before step `k` MUST share the exact same length parity (`|word m| % 2 = cut k % 2`).
* `missing_prefix_forces_opposite_parity_prefixes_earlier`: if a proper prefix `m` of `a (k + 1)`
  did not appear before step `k`, then EVERY proper prefix `p` of `a (k + 1)` whose digit length has
  opposite parity (`(|word p| + |word m|) % 2 = 1`) MUST have appeared strictly before step `k`.
* `missing_prefix_ten_mul_gateway`: if `m ≥ 1` is missing from A303462 and `a (k + 1)` has decimal
  prefix `word m`, then either `a (k + 1) = 10 * m` or `10 * m` already appeared strictly before `k`
  (`10 * m` is the unique first-arrival gateway of `m`'s entire Benford cone).
* `missing_opposite_parity_ancestors_kill_cone`: if `m₁, m₂ ≥ 1` are BOTH missing with
  `word m₁ <+: word m₂` and `(|word m₁| + |word m₂|) % 2 = 1` (any odd relative depth `1, 3, 5, ...`),
  then the ENTIRE Benford cone `[m₂ * 10^t, (m₂ + 1) * 10^t)` (`t ≥ 0`) is 100% missing from A303462.
* `zeroless_attained_all_prefixes_earlier` & `zeroless_attained_prefix_closed`: if `a (k + 1)`
  contains no digit `0`, then EVERY proper decimal prefix `a (k + 1) / 10^t` appeared strictly
  before `k`; hence the set of attained zeroless positive integers is completely prefix-closed.
* `missing_prefix_count_le_parity_zeros`: the number of proper prefix lengths `j ∈ [1, |W k|)`
  whose prefix did not appear before `k` is bounded above by the number of `0` digits of `W k` at
  positions `j ≡ cut k (mod 2)`.
* `small_le_eleven_attained` & `least_missing_ge_twelve`: every `1 ≤ m ≤ 11` appears unconditionally
  in OEIS A303462 (zero computation), so every missing positive integer satisfies `m ≥ 12`.
* `two_digit_attained_card_ge_54`: unconditionally (zero computation), at least `54` of the `90`
  two-digit integers in `[10, 100)` appear in OEIS A303462 (`|shellAttained 2| ≥ 54`).
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Sharp proper-prefix lock: if `word m` is a proper prefix of `W k` and `m` did not appear before
step `k`, then `(cut k + |word m|) % 2 = 0`, the next digit of `W k` is `0`, AND the half-index
stream digit `D ((cut k + |word m|) / 2)` equals `0`. -/
theorem missing_proper_prefix_locks_parity_and_half_zero {m k : ℕ} (hm : 1 ≤ m)
    (hpre : word m <+: W k) (hproper : (word m).length < (W k).length)
    (hmiss : ∀ i < k, a (i + 1) ≠ m) :
    (cut k + (word m).length) % 2 = 0 ∧
    (W k).getD (word m).length 0 = 0 ∧
    D ((cut k + (word m).length) / 2) = 0 := by
  obtain ⟨hev, hdig0⟩ := prefix_proper_forces_even_zero hm hpre hproper hmiss
  refine ⟨hev, hdig0, ?_⟩
  have h2 : 2 * ((cut k + (word m).length) / 2) = cut k + (word m).length := by omega
  rw [← copied, h2, digit k (word m).length hproper]
  exact hdig0

/-- All proper decimal prefixes of `a (k + 1)` that did not appear before step `k` share the exact
same decimal-length parity, equal to `cut k % 2`. -/
theorem attained_missing_prefixes_same_parity {m₁ m₂ k : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hpre₁ : word m₁ <+: W k) (hprop₁ : (word m₁).length < (W k).length)
    (hpre₂ : word m₂ <+: W k) (hprop₂ : (word m₂).length < (W k).length)
    (hmiss₁ : ∀ i < k, a (i + 1) ≠ m₁) (hmiss₂ : ∀ i < k, a (i + 1) ≠ m₂) :
    (word m₁).length % 2 = cut k % 2 ∧ (word m₁).length % 2 = (word m₂).length % 2 := by
  have h1 := (prefix_proper_forces_even_zero hm₁ hpre₁ hprop₁ hmiss₁).1
  have h2 := (prefix_proper_forces_even_zero hm₂ hpre₂ hprop₂ hmiss₂).1
  omega

/-- If a proper prefix `m` of `a (k + 1)` did not appear before step `k`, then EVERY proper prefix
`p` of `a (k + 1)` of opposite decimal-length parity MUST have appeared strictly before step `k`. -/
theorem missing_prefix_forces_opposite_parity_prefixes_earlier {m p k : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hpre_m : word m <+: W k) (hprop_m : (word m).length < (W k).length)
    (hmiss_m : ∀ i < k, a (i + 1) ≠ m)
    (hpre_p : word p <+: W k) (hprop_p : (word p).length < (W k).length)
    (hopp : ((word p).length + (word m).length) % 2 = 1) :
    ∃ i < k, a (i + 1) = p := by
  by_contra hmiss_p
  push Not at hmiss_p
  have hsame := (attained_missing_prefixes_same_parity hm hp hpre_m hprop_m hpre_p hprop_p
    hmiss_m hmiss_p).2
  omega

private lemma word_ten_mul {m : ℕ} (hm : 1 ≤ m) : word (10 * m) = word m ++ [0] := by
  unfold word
  have hdef := Nat.digits_def' (b := 10) (n := 10 * m) (by decide) (by omega)
  have hmod : (10 * m) % 10 = 0 := by omega
  have hdiv : (10 * m) / 10 = m := by omega
  rw [hdef, hmod, hdiv, List.reverse_cons]

private lemma word_eq_implies_eq {x y : ℕ} (h : word x = word y) :
    x = y := by
  unfold word at h
  have hd : Nat.digits 10 x = Nat.digits 10 y := List.reverse_injective h
  rw [← Nat.ofDigits_digits 10 x, ← Nat.ofDigits_digits 10 y, hd]

/-- Unique first-arrival gateway theorem: if `m ≥ 1` is missing from OEIS A303462 and `a (k + 1)`
has decimal prefix `word m`, then either `a (k + 1) = 10 * m` or `10 * m` already appeared strictly
before step `k`. -/
theorem missing_prefix_ten_mul_gateway {m k : ℕ} (hm : 1 ≤ m)
    (hmiss : ∀ i ≥ 1, a i ≠ m) (hpre : word m <+: W k) :
    a (k + 1) = 10 * m ∨ ∃ i < k, a (i + 1) = 10 * m := by
  have hne : a (k + 1) ≠ m := hmiss (k + 1) (by omega)
  have hlen_le : (word m).length ≤ (W k).length := hpre.length_le
  have hproper : (word m).length < (W k).length := by
    by_contra hge
    have heq_len : (word m).length = (W k).length := by omega
    obtain ⟨t, ht⟩ := hpre
    have ht_len : t.length = 0 := by
      have := congrArg List.length ht; rw [List.length_append] at this; omega
    have ht_nil : t = [] := List.eq_nil_of_length_eq_zero ht_len
    rw [ht_nil, List.append_nil] at ht
    exact hne (word_eq_implies_eq ht.symm)
  have hmiss_k : ∀ i < k, a (i + 1) ≠ m := fun i _ => hmiss (i + 1) (by omega)
  obtain ⟨_, hdig0⟩ := prefix_proper_forces_even_zero hm hpre hproper hmiss_k
  have hpre10 : word (10 * m) <+: W k := by
    obtain ⟨t, ht⟩ := hpre
    cases t with
    | nil =>
      have := congrArg List.length ht; simp at this; omega
    | cons d rest =>
      have hd_eq : d = 0 := by
        have hget : (W k).getD (word m).length 0 = d := by
          rw [← ht, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
        omega
      subst hd_eq
      refine ⟨rest, ?_⟩
      rw [word_ten_mul hm, List.append_assoc, List.singleton_append]
      exact ht
  have hlen10 : (word (10 * m)).length = (word m).length + 1 := by
    rw [word_ten_mul hm, List.length_append, List.length_singleton]
  by_cases hlen_eq : (word (10 * m)).length = (W k).length
  · left
    obtain ⟨t, ht⟩ := hpre10
    have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length ht; rw [List.length_append] at this; omega)
    rw [ht_nil, List.append_nil] at ht
    exact word_eq_implies_eq ht.symm
  · right
    have hprop10 : (word (10 * m)).length < (W k).length := by
      have := hpre10.length_le; omega
    exact missing_prefix_forces_opposite_parity_prefixes_earlier hm (by omega)
      hpre hproper hmiss_k hpre10 hprop10 (by omega)

private lemma benford_full_cone_has_prefix : ∀ t m x : ℕ, 1 ≤ m →
    m * 10 ^ t ≤ x → x < (m + 1) * 10 ^ t → word m <+: word x
  | 0, m, x, _, hlo, hhi => by
    simp only [pow_zero, mul_one] at hlo hhi
    have : x = m := by omega
    subst this; exact List.prefix_rfl
  | t + 1, m, x, hm, hlo, hhi => by
    have hlo' : m * 10 ^ t ≤ x / 10 := by
      rw [pow_succ, ← mul_assoc] at hlo
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr hlo
    have hhi' : x / 10 < (m + 1) * 10 ^ t := by
      rw [pow_succ, ← mul_assoc] at hhi
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hhi
    have hih := benford_full_cone_has_prefix t m (x / 10) hm hlo' hhi'
    have hx_pos : 0 < x := by
      have h1 : 0 < 10 ^ (t + 1) := by positivity
      have h2 : 0 < m * 10 ^ (t + 1) := Nat.mul_pos (by omega) h1
      omega
    have hwx : word x = word (x / 10) ++ [x % 10] := by
      unfold word
      rw [Nat.digits_def' (by decide : 1 < 10) hx_pos, List.reverse_cons]
    rw [hwx]
    exact hih.trans (List.prefix_append _ _)

/-- Opposite-parity missing-ancestor annihilation theorem: if `m₁, m₂ ≥ 1` are BOTH missing with
`word m₁ <+: word m₂` and `(|word m₁| + |word m₂|) % 2 = 1` (any odd relative depth `1, 3, 5, ...`),
then the ENTIRE Benford cone `[m₂ * 10^t, (m₂ + 1) * 10^t)` (`t ≥ 0`) is 100% missing from A303462. -/
theorem missing_opposite_parity_ancestors_kill_cone {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hmiss₁ : ∀ i ≥ 1, a i ≠ m₁) (hmiss₂ : ∀ i ≥ 1, a i ≠ m₂)
    (hpre12 : word m₁ <+: word m₂) (hopp : ((word m₁).length + (word m₂).length) % 2 = 1) :
    ∀ t x : ℕ, m₂ * 10 ^ t ≤ x → x < (m₂ + 1) * 10 ^ t → ∀ i ≥ 1, a i ≠ x := by
  intro t x hlo hhi i hi hax
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hpre2x : word m₂ <+: W k := by
    change word m₂ <+: word (a (k + 1))
    rw [hax]
    exact benford_full_cone_has_prefix t m₂ x hm₂ hlo hhi
  have hpre1x : word m₁ <+: W k := hpre12.trans hpre2x
  have hne₂ : a (k + 1) ≠ m₂ := hmiss₂ (k + 1) (by omega)
  have hprop₂ : (word m₂).length < (W k).length := by
    have hle := hpre2x.length_le
    by_contra hge
    obtain ⟨u, hu⟩ := hpre2x
    have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hu; rw [List.length_append] at this; omega)
    rw [hu_nil, List.append_nil] at hu
    exact hne₂ (word_eq_implies_eq hu.symm)
  have hprop₁ : (word m₁).length < (W k).length := lt_of_le_of_lt hpre12.length_le hprop₂
  have hsame := (attained_missing_prefixes_same_parity hm₁ hm₂ hpre1x hprop₁ hpre2x hprop₂
    (fun j _ => hmiss₁ (j + 1) (by omega)) (fun j _ => hmiss₂ (j + 1) (by omega))).2
  omega

private lemma word_div_pow_ten_prefix {x t : ℕ} (hx : 1 ≤ x) (ht : t < (word x).length) :
    1 ≤ x / 10 ^ t ∧ word (x / 10 ^ t) <+: word x ∧
      (word (x / 10 ^ t)).length = (word x).length - t := by
  induction t with
  | zero =>
    exact ⟨by simpa using hx, by simp, by simp⟩
  | succ t ih =>
    have ht_lt : t < (word x).length := by omega
    obtain ⟨hq1, hpre, hlen⟩ := ih ht_lt
    have hdiv_eq : x / 10 ^ (t + 1) = (x / 10 ^ t) / 10 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hlen_gt1 : 1 < (word (x / 10 ^ t)).length := by omega
    have hq_ge10 : 10 ≤ x / 10 ^ t := by
      by_contra hlt
      have hdig : Nat.digits 10 (x / 10 ^ t) = [x / 10 ^ t] := by
        rw [Nat.digits_def' (by decide) (by omega)]
        simp [Nat.mod_eq_of_lt (by omega : x / 10 ^ t < 10),
              Nat.div_eq_of_lt (by omega : x / 10 ^ t < 10)]
      have : (word (x / 10 ^ t)).length = 1 := by unfold word; rw [hdig]; simp
      omega
    have hpos_next : 1 ≤ (x / 10 ^ t) / 10 := by omega
    have hw_step : word (x / 10 ^ t) = word ((x / 10 ^ t) / 10) ++ [(x / 10 ^ t) % 10] := by
      unfold word
      rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x / 10 ^ t), List.reverse_cons]
    refine ⟨by rwa [hdiv_eq], ?_, ?_⟩
    · rw [hdiv_eq]
      exact (show word ((x / 10 ^ t) / 10) <+: word (x / 10 ^ t) by
        rw [hw_step]; exact List.prefix_append _ _).trans hpre
    · rw [hdiv_eq]
      have hl := congrArg List.length hw_step
      rw [List.length_append, List.length_singleton] at hl
      omega

/-- Zeroless term prefix theorem: if `a (k + 1)` contains no digit `0`, then EVERY proper decimal
prefix `a (k + 1) / 10^t` (`1 ≤ t < (W k).length`) already appeared strictly before step `k`. -/
theorem zeroless_attained_all_prefixes_earlier {k t : ℕ}
    (hno0 : 0 ∉ Nat.digits 10 (a (k + 1))) (ht1 : 1 ≤ t) (ht : t < (W k).length) :
    ∃ i < k, a (i + 1) = a (k + 1) / 10 ^ t := by
  have hx : 1 ≤ a (k + 1) := (step k).1.1
  obtain ⟨hp1, hpre, hlen⟩ := word_div_pow_ten_prefix hx ht
  change word (a (k + 1) / 10 ^ t) <+: W k at hpre
  change (word (a (k + 1) / 10 ^ t)).length = (W k).length - t at hlen
  have hprop : (word (a (k + 1) / 10 ^ t)).length < (W k).length := by omega
  by_contra hmiss
  push Not at hmiss
  have hdig0 := (prefix_proper_forces_even_zero hp1 hpre hprop hmiss).2
  have hmem : 0 ∈ W k := by
    rw [← hdig0, List.getD_eq_getElem _ _ hprop]
    exact List.getElem_mem hprop
  exact hno0 (List.mem_reverse.mp hmem)

/-- Prefix closure of attained zeroless integers: if `x` is attained and has no `0` digits, then
every decimal prefix `x / 10^t` (`t < (word x).length`) is attained (and strictly earlier for
`t ≥ 1`). -/
theorem zeroless_attained_prefix_closed {x t : ℕ}
    (hatt : ∃ i ≥ 1, a i = x) (hno0 : 0 ∉ Nat.digits 10 x) (ht : t < (word x).length) :
    ∃ i ≥ 1, a i = x / 10 ^ t := by
  obtain ⟨i, hi, hax⟩ := hatt
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  by_cases ht0 : t = 0
  · subst ht0; exact ⟨k + 1, by omega, by simp [hax]⟩
  · have hno0' : 0 ∉ Nat.digits 10 (a (k + 1)) := by rwa [hax]
    have ht' : t < (W k).length := by change t < (word (a (k + 1))).length; rwa [hax]
    obtain ⟨j, _, haj⟩ := zeroless_attained_all_prefixes_earlier hno0' (by omega) ht'
    exact ⟨j + 1, by omega, by rw [haj, hax]⟩

/-- For every `k`, the number of proper prefix lengths `j ∈ [1, |W k|)` whose prefix
`a (k + 1) / 10^(|W k| - j)` did not appear before step `k` is bounded above by the number of
`0` digits of `W k` at positions `j ≡ cut k (mod 2)`. -/
theorem missing_prefix_count_le_parity_zeros (k : ℕ) :
    ((Finset.Ico 1 (W k).length).filter
      fun j => ∀ i < k, a (i + 1) ≠ a (k + 1) / 10 ^ ((W k).length - j)).card ≤
    ((Finset.Ico 1 (W k).length).filter
      fun j => j % 2 = cut k % 2 ∧ (W k).getD j 0 = 0).card := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have ht_lt : (W k).length - j < (W k).length := by omega
  obtain ⟨hp1, hpre, hlen⟩ := word_div_pow_ten_prefix (step k).1.1 ht_lt
  change word (a (k + 1) / 10 ^ ((W k).length - j)) <+: W k at hpre
  change (word (a (k + 1) / 10 ^ ((W k).length - j))).length = (W k).length - ((W k).length - j) at hlen
  have hlen_j : (word (a (k + 1) / 10 ^ ((W k).length - j))).length = j := by omega
  have hprop : (word (a (k + 1) / 10 ^ ((W k).length - j))).length < (W k).length := by omega
  obtain ⟨hev, hdig0⟩ := prefix_proper_forces_even_zero hp1 hpre hprop hj.2
  rw [hlen_j] at hev hdig0
  exact ⟨by omega, hdig0⟩

/-- Unconditional attainment of every `1 ≤ m ≤ 11` (zero computation: `1..9, 11` are repunits
and `10 = expandZero 1`). -/
theorem small_le_eleven_attained {m : ℕ} (hm1 : 1 ≤ m) (hm11 : m ≤ 11) :
    ∃ i ≥ 1, a i = m := by
  by_cases h10 : m = 10
  · subst h10; exact ten_mul_digit_attained (d := 1) (by decide) (by decide)
  · by_cases h11 : m = 11
    · subst h11
      have hrep := repunit_attained (c := 1) (d := 2) (by decide) (by decide) (by decide)
      have hval : 1 * (10 ^ 2 - 1) / 9 = 11 := by decide
      rwa [hval] at hrep
    · exact single_digit_attained hm1 (by omega)

/-- Every missing positive integer in OEIS A303462 satisfies `m ≥ 12` (zero computation). -/
theorem least_missing_ge_twelve {m : ℕ} (hm : 1 ≤ m) (hmiss : ∀ i ≥ 1, a i ≠ m) : 12 ≤ m := by
  by_contra hlt
  obtain ⟨i, hi, hai⟩ := small_le_eleven_attained hm (by omega)
  exact hmiss i hi hai

/-- Unconditional two-digit shell lower bound (zero computation): at least `54` out of the `90`
two-digit positive integers `[10, 100)` appear in OEIS A303462 (`9` multiples of `10` + `9`
two-digit repunits + `36` unordered off-diagonal pairs via `two_digit_pair_attained`). -/
theorem two_digit_attained_card_ge_54 : 54 ≤ (shellAttained 2).card := by
  let S0 : Finset ℕ := (Finset.Icc 1 9).image (fun d => 10 * d)
  let Sdiag : Finset ℕ := (Finset.Icc 1 9).image (fun d => 11 * d)
  let Pairs : Finset (ℕ × ℕ) := ((Finset.Icc 1 9) ×ˢ (Finset.Icc 1 9)).filter fun p => p.1 < p.2
  let choosePair : ℕ × ℕ → ℕ := fun p =>
    if ∃ i ≥ 1, a i = 10 * p.1 + p.2 then 10 * p.1 + p.2 else 10 * p.2 + p.1
  let Soff : Finset ℕ := Pairs.image choosePair
  have hS0_sub : S0 ⊆ shellAttained 2 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hd
    simp only [shellAttained, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ten_mul_digit_attained hd.1 (by omega)⟩
  have hSdiag_sub : Sdiag ⊆ shellAttained 2 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hd
    simp only [shellAttained, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hrep := repunit_attained (c := d) (d := 2) hd.1 (by omega) (by decide)
    have hval : d * (10 ^ 2 - 1) / 9 = 11 * d := by omega
    rwa [hval] at hrep
  have hSoff_sub : Soff ⊆ shellAttained 2 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [shellAttained, Finset.mem_filter, Finset.mem_Ico]
    have hpair := two_digit_pair_attained hp.1.1.1 (by omega) hp.1.2.1 (by omega)
    dsimp [choosePair]
    split_ifs with h
    · exact ⟨⟨by omega, by omega⟩, h⟩
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hpair with h1 | h2
      · exact absurd h1 h
      · exact h2
  have hdisj01 : Disjoint S0 Sdiag := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hx0
    obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hx1
    rw [Finset.mem_Icc] at hd₁ hd₂
    omega
  have hdisj02 : Disjoint S0 Soff := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx0
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx2
    simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc] at hd
    dsimp [choosePair] at heq
    split_ifs at heq <;> omega
  have hdisj12 : Disjoint Sdiag Soff := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx2
    simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc] at hd
    dsimp [choosePair] at heq
    split_ifs at heq <;> omega
  have hcard0 : S0.card = 9 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    decide
  have hcard1 : Sdiag.card = 9 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    decide
  have hPairs_card : Pairs.card = 36 := by decide
  have hinj_off : Set.InjOn choosePair (Pairs : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    dsimp [choosePair] at heq
    split_ifs at heq <;> exact Prod.ext (by omega) (by omega)
  have hcard2 : Soff.card = 36 := by
    rw [Finset.card_image_of_injOn hinj_off, hPairs_card]
  have hunion_sub : S0 ∪ Sdiag ∪ Soff ⊆ shellAttained 2 :=
    Finset.union_subset (Finset.union_subset hS0_sub hSdiag_sub) hSoff_sub
  have hunion_card : (S0 ∪ Sdiag ∪ Soff).card = 54 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
      Finset.card_union_of_disjoint hdisj01, hcard0, hcard1, hcard2]
  have hle := Finset.card_le_card hunion_sub
  omega

end
end Suffix303

#print axioms Suffix303.missing_proper_prefix_locks_parity_and_half_zero
#print axioms Suffix303.attained_missing_prefixes_same_parity
#print axioms Suffix303.missing_prefix_forces_opposite_parity_prefixes_earlier
#print axioms Suffix303.missing_prefix_ten_mul_gateway
#print axioms Suffix303.missing_opposite_parity_ancestors_kill_cone
#print axioms Suffix303.zeroless_attained_all_prefixes_earlier
#print axioms Suffix303.zeroless_attained_prefix_closed
#print axioms Suffix303.missing_prefix_count_le_parity_zeros
#print axioms Suffix303.small_le_eleven_attained
#print axioms Suffix303.least_missing_ge_twelve
#print axioms Suffix303.two_digit_attained_card_ge_54
