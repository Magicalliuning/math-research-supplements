import OMAReductions.R_oeis_a266191_R2_H2_R1
import Mathlib

/-!
# A266191. Parameter-free reduction of `R2.H2.R1.H1` (class-3 sparse shifted copies) to dyadic ray recurrence and class-3 one-step legal doors

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2_H2_R1.H1` (our merged PR #403794).
License: Apache 2.0.

This completely parameter-free two-hypothesis reduction proves `OMA.R_oeis_a266191_R2_H2_R1.H1`
without any exponential supply bases or bit-level collision bounds:
- Every odd `x ≡ 3 (mod 4)` unconditionally admits a positive Fibbinary multiplier `t`,
  automatically making `((2 ^ k + 1) * x) * t = (x * t) + 2 ^ k * (x * t)` Fibbinary for every
  sufficiently large `k ≥ max (B + 2) (Nat.log 2 (x * t) + 2)` (with `(2 ^ k + 1) * x ≡ 3 (mod 4)`).
- Hence an infinite dyadic ray for `x` (`H1`) unconditionally produces arbitrarily late legal
  one-step doors for `y = (2 ^ k + 1) * x`, and class-3 one-step legal-door ray-hit (`H2`) yields
  `∃ j n, 2 ^ j * ((2 ^ k + 1) * x) ∈ terms n`.
Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H2_R1_H1_R2

open OMA.S_oeis_a266191
open Classical

/-- Every seen class-3 ray `x ≡ 3 (mod 4)` has infinitely many dyadic multiples in A266191. -/
def H1 : Prop :=
  ∀ x : ℕ, x % 4 = 3 → (∃ j n : ℕ, 2 ^ j * x ∈ terms n) →
    ∀ B : ℕ, ∃ m e : ℕ, B ≤ m ∧ a m = 2 ^ e * x

/-- Class-3 one-step legal doors force a dyadic ray hit `∃ j n, 2 ^ j * y ∈ terms n`. -/
def H2 : Prop :=
  ∀ y : ℕ, y % 4 = 3 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∃ j n : ℕ, 2 ^ j * y ∈ terms n

section Helpers

private lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i + 1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

private lemma fib_double (x : ℕ) : IsFibbinary (2 * x) ↔ IsFibbinary x := by
  have h : (2 * x) &&& ((2 * x) >>> 1) = 2 * (x &&& (x >>> 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_shiftRight, Nat.testBit_succ, Nat.add_succ,
        Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.testBit_and, Nat.testBit_shiftRight]
  unfold IsFibbinary
  rw [h]
  simp

private lemma fib_scale (x r : ℕ) : IsFibbinary (x * 2 ^ r) ↔ IsFibbinary x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, mul_comm _ 2, fib_double, ih]

private lemma fib_join {x y r : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hg : 2 * x < 2 ^ r) : IsFibbinary (x + 2 ^ r * y) := by
  have hlt : x < 2 ^ r := by omega
  have low (i : ℕ) (hi : i < r) : (x + 2 ^ r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2 ^ r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2 ^ r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  apply (fib_bits _).mpr
  intro i
  rcases lt_trichotomy (i + 1) r with h | h | h
  · rw [low i (by omega), low (i + 1) h]
    exact (fib_bits x).mp hx i
  · have htop : x.testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (by
        have hp : 2 ^ r = 2 * 2 ^ i := by rw [← h, pow_succ, mul_comm]
        omega)
      simp [hdiv]
    rw [low i (by omega), htop]
    rfl
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [hj, show j + r + 1 = j + 1 + r by omega, high j, high (j + 1)]
    exact (fib_bits y).mp hy j

private lemma last_append (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getLastD 0 = x ∧ (L ++ [x]).dropLast.getLastD 0 = L.getLastD 0 := by
  constructor
  · cases L <;> simp [List.getLastD]
  · simp

private lemma stable {n m : ℕ} (hle : n ≤ m) : terms n <+: terms m := by
  induction hle with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma len (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma at_index {n i : ℕ} (hi : i < (terms n).length) : a (i + 1) = (terms n)[i] := by
  simp only [a, Nat.add_sub_cancel]
  have hi' : i < (terms i).length := by rw [len]; omega
  rw [List.getD_eq_getElem _ _ hi']
  rcases le_total n i with h | h
  · exact ((stable h).getElem hi).symm
  · exact (stable h).getElem hi'

private lemma a_next (n : ℕ) : a (n + 4) = next (terms n) := by
  have hi : n + 3 < (terms (n + 1)).length := by rw [len]; omega
  have h := at_index hi
  refine h.trans ?_
  simp [terms, len]

private lemma one : a 1 = 1 := rfl
private lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide)
private lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide)

private lemma tail_values (n : ℕ) :
    (terms n).getLastD 0 = a (n + 3) ∧ (terms n).dropLast.getLastD 0 = a (n + 2) := by
  induction n with
  | zero => rw [two, three]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [terms, (last_append _ _).1, (last_append _ _).2, ih.1]
    exact ⟨(a_next n).symm, rfl⟩

private lemma mem_index {i n : ℕ} (h : i < n + 3) : a (i + 1) ∈ terms n := by
  have hi : i < (terms n).length := by rwa [len]
  rw [at_index hi]
  exact List.getElem_mem hi

private lemma choice_spec (i : ℕ) :
    0 < a (i + 4) ∧ a (i + 4) ∉ terms i ∧
    IsFibbinary (a (i + 4) * a (i + 3) * a (i + 2)) := by
  have exists_base : ∃ b : ℕ, 0 < b ∧ IsFibbinary (b * a (i + 3) * a (i + 2)) := by
    cases i with
    | zero =>
      rw [two, three]
      exact ⟨6, by decide, by unfold IsFibbinary; decide⟩
    | succ j =>
      exact ⟨a (j + 2), by
        cases j with
        | zero => rw [two]; decide
        | succ j =>
          cases j with
          | zero => rw [three]; decide
          | succ j => exact (choice_spec j).1,
        by
          have h := (choice_spec j).2.2
          rwa [show a (j + 2) * a (j + 1 + 3) * a (j + 1 + 2) =
            a (j + 4) * a (j + 3) * a (j + 2) by ring]⟩
  obtain ⟨b, hb, hf⟩ := exists_base
  let e := (terms i).sum + 1
  have hbig : (terms i).sum < b * 2 ^ e := by
    have hp : e < 2 ^ e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans hp) (Nat.le_mul_of_pos_left (2 ^ e) hb)
  have hfree : b * 2 ^ e ∉ terms i := fun hm => hbig.not_ge (List.le_sum_of_mem hm)
  rw [a_next, ← (tail_values i).1, ← (tail_values i).2]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧
    IsFibbinary (m * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}) ?_
  refine ⟨b * 2 ^ e, by positivity, hfree, ?_⟩
  rw [(tail_values i).1, (tail_values i).2,
    show b * 2 ^ e * a (i + 3) * a (i + 2) = b * a (i + 3) * a (i + 2) * 2 ^ e by ring, fib_scale]
  exact hf
termination_by i
decreasing_by all_goals omega

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · rw [one]; decide
    · rw [two]; decide
    · rw [three]; decide
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hge
    exact (choice_spec i).1

private lemma order_ne {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
  by_cases hj : 4 ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    intro he
    have hh : a i ∈ terms k := by
      have hm := mem_index (i := i - 1) (n := k) (by omega)
      rwa [Nat.sub_add_cancel hi] at hm
    exact (choice_spec k).2.1 (he ▸ hh)
  · rcases (show (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [one, two, three]

private lemma injection : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro i j hi hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (order_ne hi h he).elim
  · exact h
  · exact (order_ne hj h he.symm).elim

private lemma unbounded_of_inf {P : ℕ → Prop} (hinf : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ P n) :
    ∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ B < a i ∧ P i := by
  intro B
  let M := 1 + ∑ v ∈ Finset.range (B + 1),
    (if h : ∃ j : ℕ, 1 ≤ j ∧ a j = v then Classical.choose h else 0)
  obtain ⟨i, hiM, hPi⟩ := hinf M
  have hi1 : 1 ≤ i := by omega
  refine ⟨i, hi1, ?_, hPi⟩
  by_contra! hle
  have hmem : a i ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  have hex : ∃ j : ℕ, 1 ≤ j ∧ a j = a i := ⟨i, hi1, rfl⟩
  let j₀ := Classical.choose hex
  have hj₀ : 1 ≤ j₀ ∧ a j₀ = a i := Classical.choose_spec hex
  have heq : j₀ = i := injection j₀ i hj₀.1 hi1 hj₀.2
  have hle_sum : (if h : ∃ j : ℕ, 1 ≤ j ∧ a j = a i then Classical.choose h else 0) ≤
      ∑ v ∈ Finset.range (B + 1),
        (if h : ∃ j : ℕ, 1 ≤ j ∧ a j = v then Classical.choose h else 0) :=
    Finset.single_le_sum (f := fun v =>
      if h : ∃ j : ℕ, 1 ≤ j ∧ a j = v then Classical.choose h else 0)
      (fun _ _ => Nat.zero_le _) hmem
  rw [dif_pos hex] at hle_sum
  change j₀ ≤ _ at hle_sum
  omega

private lemma geom_fib_and_bound {c M : ℕ} (hgap : 2 * c < 2 ^ M) (hfib : IsFibbinary c) :
    ∀ k : ℕ, 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) < 2 ^ (k * M) ∧
      IsFibbinary ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero, pow_zero]
    exact ⟨by decide, by unfold IsFibbinary; decide⟩
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    refine ⟨?_, ?_⟩
    · calc 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c + 2 ^ (k * M) * c)
          = 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) + 2 ^ (k * M) * (2 * c) := by ring
        _ < 2 ^ (k * M) + 2 ^ (k * M) * (2 * c) := by omega
        _ ≤ 2 ^ (k * M) * (2 * c + 1) := by linarith
        _ ≤ 2 ^ (k * M) * 2 ^ M := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ ((k + 1) * M) := by rw [← pow_add, show k * M + M = (k + 1) * M by ring]
    · exact fib_join ih.2 hfib ih.1

private lemma geom_dvd_of_odd {b M : ℕ} (hb : Odd b) :
    let d := Nat.totient b
    1 ≤ d ∧ b ∣ ∑ j ∈ Finset.range b, 2 ^ (j * (M * d)) := by
  intro d
  have hb_pos : 0 < b := hb.pos
  have hd_pos : 1 ≤ d := Nat.totient_pos.mpr hb_pos
  have hcop : Nat.Coprime (2 ^ M) b := Nat.Coprime.pow_left M (Nat.coprime_two_left.mpr hb)
  have hpow : (2 ^ M) ^ d ≡ 1 [MOD b] := Nat.ModEq.pow_totient hcop
  have hstep : ∀ j : ℕ, 2 ^ (j * (M * d)) ≡ 1 [MOD b] := by
    intro j
    rw [show j * (M * d) = (M * d) * j by ring, pow_mul, pow_mul]
    simpa only [one_pow] using hpow.pow j
  have hsum : (∑ j ∈ Finset.range b, 2 ^ (j * (M * d))) ≡ ∑ _j ∈ Finset.range b, 1 [MOD b] :=
    Nat.ModEq.sum fun j _ => hstep j
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hmod0 : (∑ j ∈ Finset.range b, 2 ^ (j * (M * d))) % b = 0 := by
    rw [Nat.ModEq] at hsum
    simpa only [Nat.mod_self] using hsum
  exact ⟨hd_pos, Nat.dvd_of_mod_eq_zero hmod0⟩

private lemma fibbinary_multiplier_exists {x : ℕ} (hx : Odd x) :
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (x * t) := by
  obtain ⟨hd_pos, hdvd⟩ := geom_dvd_of_odd hx (M := 2)
  let d := Nat.totient x
  let M := 2 * d
  let Q := ∑ j ∈ Finset.range x, 2 ^ (j * M)
  have hgap : 2 * 1 < 2 ^ M := by
    have h2M : 2 ≤ M := by dsimp [M]; omega
    have hpow : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) h2M
    omega
  have hQ_fib : IsFibbinary Q := by
    have h := (geom_fib_and_bound (c := 1) (M := M) hgap (by unfold IsFibbinary; decide) x).2
    simpa only [mul_one] using h
  have hQ_pos : 0 < Q := by
    have h0 : 0 ∈ Finset.range x := Finset.mem_range.mpr hx.pos
    have hle : 2 ^ (0 * M) ≤ Q :=
      Finset.single_le_sum (f := fun j => 2 ^ (j * M)) (fun _ _ => Nat.zero_le _) h0
    have h1 : 1 ≤ Q := by simpa using hle
    omega
  obtain ⟨t, ht⟩ := hdvd
  change Q = x * t at ht
  have ht_pos : 0 < t := by
    by_contra! h0
    have ht0 : t = 0 := by omega
    have hQ0 : Q = 0 := by rw [ht, ht0, mul_zero]
    omega
  exact ⟨t, ht_pos, ht ▸ hQ_fib⟩

private lemma door_of_unbounded_joint {t y : ℕ} (ht : 0 < t)
    (hunb : ∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ B < a i ∧ IsFibbinary (a i * t))
    (hfy : IsFibbinary (y * t)) :
    ∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w)) := by
  intro B
  obtain ⟨i, hi1, hgt, hfx⟩ := hunb (terms (B + 2)).sum
  have hi_ge : B + 2 ≤ i := by
    by_contra! hlt
    have hmem : a i ∈ terms (B + 2) := by
      have hm := mem_index (i := i - 1) (n := B + 2) (by omega)
      rwa [Nat.sub_add_cancel hi1] at hm
    exact hgt.not_ge (List.le_sum_of_mem hmem)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  have hmB : B ≤ m := by omega
  let x := a (m + 2)
  have ha3_pos : 0 < a (m + 3) := a_pos (by omega)
  let b := (a (m + 3)).divMaxPow 2
  let v := padicValNat 2 (a (m + 3))
  have hb_spec : 2 ^ v * b = a (m + 3) := Nat.pow_padicValNat_mul_divMaxPow 2 (a (m + 3))
  have hb_odd : Odd b := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) ha3_pos.ne'
    omega)
  let L := Nat.log 2 (max (x * t) (y * t)) + 2
  have hgap_max : 2 * max (x * t) (y * t) < 2 ^ L := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max (x * t) (y * t))
    rw [show L = (Nat.log 2 (max (x * t) (y * t)) + 1) + 1 by unfold L; omega, pow_succ]
    omega
  obtain ⟨hd_pos, hdvd⟩ := geom_dvd_of_odd hb_odd (M := L)
  let d := Nat.totient b
  let M := L * d
  have hLM : L ≤ M := Nat.le_mul_of_pos_right L hd_pos
  have hpowLM : 2 ^ L ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hLM
  have hgap_x : 2 * (x * t) < 2 ^ M := lt_of_le_of_lt (by omega) (lt_of_lt_of_le hgap_max hpowLM)
  have hgap_y : 2 * (y * t) < 2 ^ M := lt_of_le_of_lt (by omega) (lt_of_lt_of_le hgap_max hpowLM)
  let Q := ∑ j ∈ Finset.range b, 2 ^ (j * M)
  have hQ_pos : 0 < Q := by
    have h0 : 0 ∈ Finset.range b := Finset.mem_range.mpr hb_odd.pos
    have hle : 2 ^ (0 * M) ≤ Q :=
      Finset.single_le_sum (f := fun j => 2 ^ (j * M)) (fun _ _ => Nat.zero_le _) h0
    have h1 : 1 ≤ Q := by simpa using hle
    omega
  obtain ⟨q, hq⟩ := hdvd
  change Q = b * q at hq
  have hq_pos : 0 < q := by
    by_contra! h0
    have hq0 : q = 0 := by omega
    have hQ0 : Q = 0 := by rw [hq, hq0, mul_zero]
    omega
  have hQx : IsFibbinary (Q * (x * t)) := (geom_fib_and_bound hgap_x hfx b).2
  have hQy : IsFibbinary (Q * (y * t)) := (geom_fib_and_bound hgap_y hfy b).2
  let w₀ := q * t
  have hw₀_pos : 0 < w₀ := Nat.mul_pos hq_pos ht
  let e' := (terms m).sum + 1
  let w := 2 ^ e' * w₀
  have hw_pos : 0 < w := by positivity
  have hw_not : w ∉ terms m := by
    intro hmem
    have hbig : (terms m).sum < w := by
      have hp : e' < 2 ^ e' := Nat.lt_two_pow_self
      have hle : 2 ^ e' ≤ 2 ^ e' * w₀ := Nat.le_mul_of_pos_right _ hw₀_pos
      unfold w e' at *
      omega
    exact hbig.not_ge (List.le_sum_of_mem hmem)
  have hw_x : IsFibbinary (w * (a (m + 2) * a (m + 3))) := by
    have heq : w * (a (m + 2) * a (m + 3)) = (Q * (x * t)) * 2 ^ (e' + v) := by
      rw [← hb_spec]
      unfold w w₀ x
      calc 2 ^ e' * (q * t) * (a (m + 2) * (2 ^ v * b))
          = ((b * q) * (a (m + 2) * t)) * (2 ^ e' * 2 ^ v) := by ring
        _ = (Q * (a (m + 2) * t)) * 2 ^ (e' + v) := by rw [← hq, ← pow_add]
    rw [heq, fib_scale]
    exact hQx
  have hw_y : IsFibbinary (y * (a (m + 3) * w)) := by
    have heq : y * (a (m + 3) * w) = (Q * (y * t)) * 2 ^ (e' + v) := by
      rw [← hb_spec]
      unfold w w₀
      calc y * (2 ^ v * b * (2 ^ e' * (q * t)))
          = ((b * q) * (y * t)) * (2 ^ e' * 2 ^ v) := by ring
        _ = (Q * (y * t)) * 2 ^ (e' + v) := by rw [← hq, ← pow_add]
    rw [heq, fib_scale]
    exact hQy
  exact ⟨m, w, hmB, hw_pos, hw_not, hw_x, hw_y⟩

end Helpers

/-- `H1` and `H2` imply `OMA.R_oeis_a266191_R2_H2_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R2_H2_R1.H1 := by
  intro h₁ h₂ x hx_mod hseen B
  have hx : Odd x := Nat.odd_iff.mpr (by omega)
  obtain ⟨t, ht, hxt⟩ := fibbinary_multiplier_exists hx
  let k := max (B + 2) (Nat.log 2 (x * t) + 2)
  have hk_ge : B ≤ k := by dsimp [k]; omega
  have hgap : 2 * (x * t) < 2 ^ k := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x * t)
    have hle : 2 ^ (Nat.log 2 (x * t) + 2) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    rw [pow_succ] at hle
    omega
  let y := (2 ^ k + 1) * x
  have hy_mod : y % 4 = 3 := by
    have h4dvd : 4 ∣ 2 ^ k := by
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
        Nat.pow_dvd_pow 2 (show 2 ≤ k by dsimp [k]; omega)
    obtain ⟨s, hs⟩ := h4dvd
    dsimp [y]; rw [hs, Nat.mul_mod, hx_mod]
    have h4s : (4 * s + 1) % 4 = 1 := by omega
    rw [h4s]
  have hyt : IsFibbinary (y * t) := by
    have heq : y * t = x * t + 2 ^ k * (x * t) := by dsimp [y]; ring
    rw [heq]
    exact fib_join hxt hxt hgap
  have hinf := h₁ x hx_mod hseen
  have hunb : ∀ B' : ℕ, ∃ i : ℕ, 1 ≤ i ∧ B' < a i ∧ IsFibbinary (a i * t) := by
    intro B'
    obtain ⟨i, hi1, hgt, ⟨e, he⟩⟩ :=
      unbounded_of_inf (P := fun n => ∃ e : ℕ, a n = 2 ^ e * x)
        (fun C => let ⟨n, e, hCn, han⟩ := hinf C; ⟨n, hCn, e, han⟩) B'
    refine ⟨i, hi1, hgt, ?_⟩
    rw [he, show 2 ^ e * x * t = (x * t) * 2 ^ e by ring, fib_scale]
    exact hxt
  obtain ⟨j, n, hmem⟩ := h₂ y hy_mod (door_of_unbounded_joint ht hunb hyt)
  exact ⟨k, j, n, hk_ge, hmem⟩

end OMA.R_oeis_a266191_R2_H2_R1_H1_R2
