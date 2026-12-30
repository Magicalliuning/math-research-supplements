import OMAReductions.R_oeis_a266191_R4
import Mathlib

/-!
# A266191. Odd and even cases for the reduction of `R4.H2` (radius-8 late-compatibility transfer) to 1-variable one-step legal doors

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R4.H2` (our merged PR #403770).
License: Apache 2.0.

This reduction proves `OMA.R_oeis_a266191_R4.H2` directly from **only** the
1-variable one-step legal-door occurrence principle (odd `H1` and even `H2` cases), eliminating the second recurrence
hypothesis of `R4.H2.R1`:
- Arbitrarily late compatibility for `x` unconditionally forces every dyadic multiple `2 ^ e * x`
  to appear in A266191 (via greedy minimality).
- Across any shared positive Fibbinary multiplier `t` (`IsFibbinary (x * t)` and
  `IsFibbinary (y * t)`), the infinite dyadic ray of `x` unconditionally supplies arbitrarily
  late legal one-step doors `(m, w)` for every dyadic multiple `2 ^ e * y`.
- Applying `H1` yields the complete dyadic ray `∀ e, ∃ n ≥ 1, a n = 2 ^ e * y`, and the defining
  triple-Fibbinary recurrence at arbitrarily large `n = m + 4` with `a (m + 4) = 2 ^ e * y`
  unconditionally yields `IsFibbinary (y * (a (m + 2) * a (m + 3)))` for arbitrarily large `m`.
Both cases of this occurrence principle remain open. The split separates the odd seed from its positive dyadic multiples.
-/

namespace OMA.R_oeis_a266191_R4_H2_R2

open OMA.S_oeis_a266191
open Classical

/-- One-step legal-door occurrence principle: any odd positive integer `k` with arbitrarily late
legal one-step doors `(m, w)` (`w` unused, compatible with `a (m + 2) * a (m + 3)`, and
rendering `k` compatible with `a (m + 3) * w`) occurs in A266191. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k % 2 = 1 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (k * (a (m + 3) * w))) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- The corresponding one-step occurrence principle for even positive integers. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k % 2 = 0 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (k * (a (m + 3) * w))) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = k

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

private lemma occurs {x n : ℕ} (h : x ∈ terms n) : ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp h
  exact ⟨i + 1, by omega, (at_index hi).trans hx⟩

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

private lemma winner {i k : ℕ} (hk : 0 < k) (hm : k ∉ terms i)
    (hf : IsFibbinary (k * (a (i + 2) * a (i + 3)))) :
    a (i + 4) ∉ terms i ∧ a (i + 4) ≤ k := by
  let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧
    IsFibbinary (v * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}
  have hv : k ∈ S := by
    refine ⟨hk, hm, ?_⟩
    rwa [(tail_values i).1, (tail_values i).2, mul_assoc, mul_comm (a (i + 3))]
  rw [a_next]
  exact ⟨(Nat.sInf_mem (show S.Nonempty from ⟨k, hv⟩)).2.1, Nat.sInf_le hv⟩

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

private lemma force_hit {k N : ℕ} (hk : 0 < k)
    (hm : k + 1 ≤ ((Finset.range N).filter (fun i => IsFibbinary (k * (a (i + 2) * a (i + 3))))).card) :
    k ∈ terms N := by
  by_contra hnot
  let G := (Finset.range N).filter (fun i => IsFibbinary (k * (a (i + 2) * a (i + 3))))
  have hinj : Set.InjOn (fun i => a (i + 4)) (G : Set ℕ) := by
    intro i _ j _ h
    have := injection (i + 4) (j + 4) (by omega) (by omega) h
    omega
  have hsub : G.image (fun i => a (i + 4)) ⊆ Finset.range (k + 1) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hir, hfib⟩ := Finset.mem_filter.mp hi
    have hnot_i : k ∉ terms i := fun hmem =>
      hnot ((stable (by have := Finset.mem_range.mp hir; omega)).subset hmem)
    have hw := (winner hk hnot_i hfib).2
    exact Finset.mem_range.mpr (by omega)
  have hcard : G.card ≤ (Finset.range (k + 1)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h0not : 0 ∉ G.image (fun i => a (i + 4)) := by
    intro h0
    obtain ⟨i, _, hi0⟩ := Finset.mem_image.mp h0
    have := a_pos (n := i + 4) (by omega)
    omega
  have hsub' : G.image (fun i => a (i + 4)) ⊆ (Finset.range (k + 1)).erase 0 :=
    Finset.subset_erase.mpr ⟨hsub, h0not⟩
  have hcard' : G.card ≤ ((Finset.range (k + 1)).erase 0).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub'
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hcard'
  change k + 1 ≤ G.card at hm
  omega

private lemma ray_of_late {x : ℕ} (hx : Odd x)
    (hl : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (x * (a (m + 2) * a (m + 3)))) :
    ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ e * x := by
  intro e
  let k := 2 ^ e * x
  have hk : 0 < k := Nat.mul_pos (by positivity) hx.pos
  let ok : ℕ → Prop := fun i => IsFibbinary (k * (a (i + 2) * a (i + 3)))
  have hmany : ∀ t : ℕ, ∃ N : ℕ, t ≤ ((Finset.range N).filter ok).card := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨i, hi, hf⟩ := hl N
      have hv : ok i := by
        unfold ok k
        rw [show 2 ^ e * x * (a (i + 2) * a (i + 3)) =
          x * (a (i + 2) * a (i + 3)) * 2 ^ e by ring, fib_scale]
        exact hf
      have hsub : insert i ((Finset.range N).filter ok) ⊆ (Finset.range (i + 1)).filter ok := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩
        · obtain ⟨hj, hg⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (by omega)), hg⟩
      have hh := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by
        intro hm
        have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        omega)] at hh
      exact ⟨i + 1, by omega⟩
  obtain ⟨N, hN⟩ := hmany (k + 1)
  exact occurs (force_hit hk (N := N) hN)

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

private lemma late_of_ray {y : ℕ} (hy : 1 ≤ y)
    (hray : ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ e * y) :
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (y * (a (m + 2) * a (m + 3))) := by
  intro B
  let e := (terms (B + 2)).sum + 1
  obtain ⟨n, hn1, han⟩ := hray e
  have hgt : (terms (B + 2)).sum < a n := by
    have hp : e < 2 ^ e := Nat.lt_two_pow_self
    have hle : 2 ^ e ≤ 2 ^ e * y := Nat.le_mul_of_pos_right _ hy
    omega
  have hn_ge : B + 4 ≤ n := by
    by_contra! hlt
    have hmem : a n ∈ terms (B + 2) := by
      have hm := mem_index (i := n - 1) (n := B + 2) (by omega)
      rwa [Nat.sub_add_cancel hn1] at hm
    exact hgt.not_ge (List.le_sum_of_mem hmem)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
  refine ⟨m, by omega, ?_⟩
  have hfib := (choice_spec m).2.2
  rw [han] at hfib
  have heq : 2 ^ e * y * a (m + 3) * a (m + 2) = (y * (a (m + 2) * a (m + 3))) * 2 ^ e := by ring
  rw [heq, fib_scale] at hfib
  exact hfib

end Helpers

/-- The two cases together imply `OMA.R_oeis_a266191_R4.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R4.H2 := by
  intro hodd heven x y hx hy _ _ _ _ hjoint hlate_x
  obtain ⟨t, ht, hxt, hyt⟩ := hjoint
  have hray_x := ray_of_late hx hlate_x
  have hunb : ∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ B < a i ∧ IsFibbinary (a i * t) := by
    intro B
    obtain ⟨i, hi1, hai⟩ := hray_x (B + 1)
    refine ⟨i, hi1, ?_, ?_⟩
    · have hp : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
      have hle : 2 ^ (B + 1) ≤ 2 ^ (B + 1) * x := Nat.le_mul_of_pos_right _ hx.pos
      omega
    · rw [hai, show 2 ^ (B + 1) * x * t = (x * t) * 2 ^ (B + 1) by ring, fib_scale]
      exact hxt
  have hdoor := door_of_unbounded_joint ht hunb hyt
  have hray_y : ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ e * y := by
    intro e
    have hk : 1 ≤ 2 ^ e * y := Nat.mul_pos (by positivity) hy.pos
    have h₁ : ∀ k : ℕ, 1 ≤ k →
      (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (k * (a (m + 3) * w))) →
      ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
      intro k hpos
      by_cases h : k % 2 = 1
      · exact hodd k hpos h
      · exact heven k hpos (by omega)
    apply h₁ (2 ^ e * y) hk
    intro B
    obtain ⟨m, w, hmB, hw_pos, hw_not, hwx, hwy⟩ := hdoor B
    refine ⟨m, w, hmB, hw_pos, hw_not, hwx, ?_⟩
    rw [show 2 ^ e * y * (a (m + 3) * w) = y * (a (m + 3) * w) * 2 ^ e by ring, fib_scale]
    exact hwy
  exact late_of_ray hy.pos hray_y

end OMA.R_oeis_a266191_R4_H2_R2
