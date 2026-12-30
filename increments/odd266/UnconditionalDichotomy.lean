import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# OEIS A266191: Unconditional Mod-3 Track Bounds and Class-1 Odd-Part / Exponential-Growth Dichotomy

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Background credit: @JensFred (#138224), @AtTheGallows (#240814), and our merged R2 (#344571).
License: Apache 2.0.

All theorems in this module are **100% unconditional** (zero open hypotheses, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

While merged `R2` (#344571) proved unconditionally that infinitely many actual odd terms
congruent to `3 (mod 4)` appear in A266191, the analogous question for residue class `1 (mod 4)`
remains open because consecutive positions `3k, 3k+1` both lie in class `3 (mod 4)`.

Here we prove:
1. `oddPart_a_mod_four`: exact period-3 residue law modulo 4 for all `n ≥ 2`.
2. `track_two_pow_bound`: `a (3 * k + 2) ≤ 2 ^ (k + 1)` for all `k` (via `a (n + 3) ≤ 2 * a n`
   whenever `n % 3 = 2`).
3. `track_three_pow_bounds`: `a (3 * k + 3) ≤ 3 * 4 ^ k` and `a (3 * k + 4) ≤ 6 * 4 ^ k`
   for all `k` (via `a (n + 3) ≤ 4 * a n` for all `n ≥ 2`).
4. `v2_pow_bound`: unconditional elementary two-adic valuation upper bound
   `padicValNat 2 (a (i + 4)) < (Nat.log 2 (i + 4) + 1) * (Nat.log 2 (c_{i+4} * c_{i+3} * c_{i+2}) + 2)`.
5. `class1_distinct_vs_max_odd_tradeoff`: for every `N ≥ 5`,
   `(N - 2) / 3 ≤ (U1 N).card * ((Nat.log 2 N + 1) * (Nat.log 2 (B1 N * M3 N ^ 2) + 2))`,
   where `U1 N` is the set of distinct actual odd values `≡ 1 (mod 4)` appearing in `terms N`.
6. `class1_infinite_of_subexponential_oddPart` & `finite_class1_forces_exponential_class3`:
   any sub-exponential bound `maxOdd N = 2^(o(N / log N))` unconditionally forces infinitely many
   distinct actual odd values `≡ 1 (mod 4)` to appear in A266191; conversely, if class `1 (mod 4)`
   had only finitely many odd parts `≤ B`, then class-3 odd parts `M3 N` would have to blow up
   exponentially (`2^(Ω(N / (B * log N)))`).
-/

namespace Odd266.UnconditionalDichotomy

open OMA.S_oeis_a266191
open Classical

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
  · rw [low _ (by omega), low _ h]
    exact (fib_bits _).mp hx i
  · rw [← h, pow_succ] at hg
    rw [low _ (by omega), Nat.testBit_lt_two_pow (show x < 2 ^ i by omega)]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [high, show j + r + 1 = j + 1 + r by omega, high]
    exact (fib_bits _).mp hy j

private lemma odd_fib_mod_four {x : ℕ} (ho : Odd x) (hf : IsFibbinary x) : x % 4 = 1 := by
  have h0 := (fib_bits x).mp hf 0
  have hmod : x % 4 = 1 ∨ x % 4 = 3 := by
    have := Nat.odd_iff.mp ho
    omega
  rcases hmod with h1 | h3
  · exact h1
  · exfalso
    have hb0 : x.testBit 0 = true := by
      rw [Nat.testBit_zero]
      have : x % 2 = 1 := by omega
      simp [this]
    have hb1 : x.testBit 1 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one]
      have : (x / 2) % 2 = 1 := by omega
      simp [this]
    rw [hb0, hb1] at h0
    exact Bool.noConfusion h0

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

private lemma four : a 4 = 6 := by
  have hspec := choice_spec 0
  have h6 : 6 ∈ {m : ℕ | 0 < m ∧ m ∉ terms 0 ∧
      IsFibbinary (m * (terms 0).getLastD 0 * (terms 0).dropLast.getLastD 0)} := by
    refine ⟨by decide, by simp [terms], ?_⟩
    rw [(tail_values 0).1, (tail_values 0).2, two, three]
    unfold IsFibbinary; decide
  have hle : a 4 ≤ 6 := by rw [a_next]; exact Nat.sInf_le h6
  have hpos : 0 < a 4 := hspec.1
  have hnot : a 4 ∉ terms 0 := hspec.2.1
  have hfib : IsFibbinary (a 4 * a 3 * a 2) := hspec.2.2
  rw [two, three] at hfib
  have h123 : a 4 ≠ 1 ∧ a 4 ≠ 2 ∧ a 4 ≠ 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro he <;> apply hnot <;> simp [terms, he]
  have h4 : a 4 ≠ 4 := by
    intro he; rw [he] at hfib; exact absurd hfib (by unfold IsFibbinary; decide)
  have h5 : a 4 ≠ 5 := by
    intro he; rw [he] at hfib; exact absurd hfib (by unfold IsFibbinary; decide)
  omega

private lemma half_mem (n x : ℕ) (hx : 0 < x) (h : 2 * x ∈ terms n) : x ∈ terms n := by
  induction n with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton] at h
    rcases h with hpre | heq
    · exact (stable (Nat.le_succ n)).subset (ih hpre)
    · have hnext : a (n + 4) = 2 * x := by rw [a_next]; exact heq.symm
      by_contra hnot
      have hnot_prev : x ∉ terms n := fun hm => hnot ((stable (Nat.le_succ n)).subset hm)
      have hspec := choice_spec n
      have hfib2 : IsFibbinary (2 * x * (a (n + 2) * a (n + 3))) := by
        rw [← hnext,
          show a (n + 4) * (a (n + 2) * a (n + 3)) = a (n + 4) * a (n + 3) * a (n + 2) by ring]
        exact hspec.2.2
      have hfib1 : IsFibbinary (x * (a (n + 2) * a (n + 3))) := by
        rw [show 2 * x * (a (n + 2) * a (n + 3)) = 2 * (x * (a (n + 2) * a (n + 3))) by ring] at hfib2
        exact (fib_double _).mp hfib2
      have hw := winner hx hnot_prev hfib1
      omega

private lemma drop_twos (n x e : ℕ) (hx : 0 < x) (h : 2 ^ e * x ∈ terms n) : x ∈ terms n := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    apply ih
    apply half_mem n (2 ^ e * x) (by positivity)
    rwa [show 2 * (2 ^ e * x) = 2 ^ (e + 1) * x by rw [pow_succ']; ring]

private lemma divMaxPow_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x * y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  have hv : padicValNat 2 (x * y) = padicValNat 2 x + padicValNat 2 y :=
    padicValNat.mul hx.ne' hy.ne'
  have h1 := Nat.pow_padicValNat_mul_divMaxPow 2 (x * y)
  have h2 := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have h3 := Nat.pow_padicValNat_mul_divMaxPow 2 y
  have hmul : 2 ^ padicValNat 2 (x * y) * (x * y).divMaxPow 2 =
      2 ^ padicValNat 2 (x * y) * (x.divMaxPow 2 * y.divMaxPow 2) := by
    rw [h1, hv, pow_add]
    calc x * y = (2 ^ padicValNat 2 x * x.divMaxPow 2) * (2 ^ padicValNat 2 y * y.divMaxPow 2) := by
            rw [h2, h3]
      _ = 2 ^ padicValNat 2 x * 2 ^ padicValNat 2 y * (x.divMaxPow 2 * y.divMaxPow 2) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma oddPart_odd {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

private lemma double_not_mem_before {n : ℕ} (hn : 4 ≤ n) :
    2 * a n ∉ terms (n - 4) := by
  intro hm
  have hmem := half_mem (n - 4) (a n) (a_pos (by omega)) hm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (choice_spec i).2.1 (by simpa using hmem)

private lemma two_mul_lt_two_pow_log_add_two (c : ℕ) :
    2 * c < 2 ^ (Nat.log 2 c + 2) := by
  have hlt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  rw [show Nat.log 2 c + 2 = (Nat.log 2 c + 1) + 1 by omega, pow_succ]
  omega

private def blockSum (L : ℕ) (s : Finset ℕ) : ℕ :=
  ∑ i ∈ s, 2 ^ (i * L)

private lemma blockSum_step {L k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range (k + 1)) :
    s.erase k ⊆ Finset.range k ∧
    blockSum L s = blockSum L (s.erase k) + if k ∈ s then 2 ^ (k * L) else 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [Finset.mem_erase] at hi
    have hlt := Finset.mem_range.mp (hs hi.2)
    exact Finset.mem_range.mpr (by omega)
  · unfold blockSum
    by_cases hmem : k ∈ s
    · rw [if_pos hmem, add_comm, Finset.add_sum_erase s (fun i => 2 ^ (i * L)) hmem]
    · rw [if_neg hmem, add_zero, Finset.erase_eq_of_notMem hmem]

private lemma blockSum_fib_and_bound {c L : ℕ} (hgap : 2 * c < 2 ^ L)
    (hfib : IsFibbinary c) :
    ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k →
      2 * (blockSum L s * c) < 2 ^ (k * L) ∧ IsFibbinary (blockSum L s * c) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hse : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
    subst hse
    simp only [blockSum, Finset.sum_empty, zero_mul, mul_zero, pow_zero]
    exact ⟨by decide, by unfold IsFibbinary; decide⟩
  | succ k ih =>
    intro s hs
    obtain ⟨hs', hsp⟩ := blockSum_step (L := L) hs
    obtain ⟨ihb, ihf⟩ := ih (s.erase k) hs'
    rw [hsp, add_mul]
    by_cases hmem : k ∈ s
    · rw [if_pos hmem]
      refine ⟨?_, ?_⟩
      · calc 2 * (blockSum L (s.erase k) * c + 2 ^ (k * L) * c)
            = 2 * (blockSum L (s.erase k) * c) + 2 ^ (k * L) * (2 * c) := by ring
          _ < 2 ^ (k * L) + 2 ^ (k * L) * (2 ^ L - 1) := by
              have h1 : 2 * c ≤ 2 ^ L - 1 := by omega
              have h2 := Nat.mul_le_mul_left (2 ^ (k * L)) h1
              omega
          _ = 2 ^ ((k + 1) * L) := by
              have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
              rw [add_mul, one_mul, pow_add]
              zify [hpow]
              ring
      · exact fib_join ihf hfib ihb
    · rw [if_neg hmem, zero_mul, add_zero]
      refine ⟨?_, ihf⟩
      exact lt_of_lt_of_le ihb
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by omega)))

end Helpers

/-- Unconditional exact period-3 residue law modulo 4 for odd parts of A266191. -/
theorem oddPart_a_mod_four : ∀ n : ℕ, 2 ≤ n →
    (a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | h5
    · have h2 : (2 : ℕ).divMaxPow 2 = 1 := odd_divMaxPow_pow 1 1 (by decide)
      rw [two, h2]; decide
    · have h3 : (3 : ℕ).divMaxPow 2 = 3 := odd_divMaxPow_pow 0 3 (by decide)
      rw [three, h3]; decide
    · have h6 : (6 : ℕ).divMaxPow 2 = 3 := odd_divMaxPow_pow 1 3 (by decide)
      rw [four, h6]; decide
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
      have hspec := (choice_spec i).2.2
      have hpos4 : 0 < a (i + 4) := a_pos (by omega)
      have hpos3 : 0 < a (i + 3) := a_pos (by omega)
      have hpos2 : 0 < a (i + 2) := a_pos (by omega)
      have hprod_pos : 0 < a (i + 4) * a (i + 3) * a (i + 2) := by positivity
      have hodd_prod : Odd ((a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2) :=
        oddPart_odd hprod_pos
      have hfib_odd : IsFibbinary ((a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2) := by
        have hp := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4) * a (i + 3) * a (i + 2))
        rw [← hp, mul_comm] at hspec
        exact (fib_scale _ _).mp hspec
      have hmod1 : (a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2 % 4 = 1 :=
        odd_fib_mod_four hodd_prod hfib_odd
      rw [divMaxPow_mul (Nat.mul_pos hpos4 hpos3) hpos2, divMaxPow_mul hpos4 hpos3] at hmod1
      have h3 := ih (i + 3) (by omega) (by omega)
      have h2 := ih (i + 2) (by omega) (by omega)
      have h4_odd : (a (i + 4)).divMaxPow 2 % 4 = 1 ∨ (a (i + 4)).divMaxPow 2 % 4 = 3 := by
        have := Nat.odd_iff.mp (oddPart_odd hpos4)
        omega
      have hmul_mod :
          (((a (i + 4)).divMaxPow 2 % 4) * ((a (i + 3)).divMaxPow 2 % 4) *
            ((a (i + 2)).divMaxPow 2 % 4)) % 4 = 1 := by
        simpa only [Nat.mul_mod, Nat.mod_mod] using hmod1
      rw [h3, h2] at hmul_mod
      have hrem : (i + 4) % 3 = 0 ∨ (i + 4) % 3 = 1 ∨ (i + 4) % 3 = 2 := by omega
      rcases hrem with hr | hr | hr
      · have h3m : (i + 3) % 3 = 2 := by omega
        have h2m : (i + 2) % 3 = 1 := by omega
        simp only [hr, h3m, h2m] at hmul_mod ⊢
        rcases h4_odd with h | h <;> rw [h] at hmul_mod ⊢ <;>
          first | exact absurd hmul_mod (by decide) | decide
      · have h3m : (i + 3) % 3 = 0 := by omega
        have h2m : (i + 2) % 3 = 2 := by omega
        simp only [hr, h3m, h2m] at hmul_mod ⊢
        rcases h4_odd with h | h <;> rw [h] at hmul_mod ⊢ <;>
          first | exact absurd hmul_mod (by decide) | decide
      · have h3m : (i + 3) % 3 = 1 := by omega
        have h2m : (i + 2) % 3 = 0 := by omega
        simp only [hr, h3m, h2m] at hmul_mod ⊢
        rcases h4_odd with h | h <;> rw [h] at hmul_mod ⊢ <;>
          first | exact absurd hmul_mod (by decide) | decide

/-- Unconditional sharp doubling bound on the class `1 mod 4` track (`n % 3 = 2`). -/
theorem track_two_step {n : ℕ} (hn : 2 ≤ n) (hm : n % 3 = 2) :
    a (n + 3) ≤ 2 * a n := by
  have hpos : 0 < a n := a_pos (by omega)
  have hfib : IsFibbinary (2 * a n * (a (n + 1) * a (n + 2))) := by
    have hprev : IsFibbinary (a n * (a (n + 1) * a (n + 2))) := by
      have hspec := (choice_spec (n - 2)).2.2
      have heq : a (n - 2 + 4) * a (n - 2 + 3) * a (n - 2 + 2) = a n * (a (n + 1) * a (n + 2)) := by
        have h1 : n - 2 + 4 = n + 2 := by omega
        have h2 : n - 2 + 3 = n + 1 := by omega
        have h3 : n - 2 + 2 = n := by omega
        rw [h1, h2, h3]; ring
      rwa [heq] at hspec
    rw [show 2 * a n * (a (n + 1) * a (n + 2)) = 2 * (a n * (a (n + 1) * a (n + 2))) by ring]
    exact (fib_double _).mpr hprev
  have hnot : 2 * a n ∉ terms (n - 1) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
    have hlen : j < n + 2 := by rw [len] at hj; omega
    have haj : a (j + 1) = 2 * a n := (at_index hj).trans hje
    have h1 : 2 ≤ j + 1 := by
      by_contra hlt
      have : j = 0 := by omega
      subst this; rw [one] at haj; omega
    have hne_n : j + 1 ≠ n := by intro he; rw [he] at haj; omega
    have hlt_n : ¬ (j + 1 < n) := by
      intro hlt
      have ha_early : a n ∈ terms (n - 4) := by
        by_cases hn4 : 4 ≤ n
        · have hm2 : 2 * a n ∈ terms (n - 4) := by
            rw [← haj]
            exact mem_index (by omega)
          exact half_mem (n - 4) (a n) hpos hm2
        · have : n = 2 := by omega
          subst this; rw [two] at haj
          have : j = 0 := by omega
          subst this; rw [one] at haj; omega
      by_cases hn4 : 4 ≤ n
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn4
        exact (choice_spec i).2.1 (by simpa using ha_early)
      · omega
    have hj_hi : j + 1 = n + 1 ∨ j + 1 = n + 2 := by omega
    have hmod_lhs : (a (j + 1)).divMaxPow 2 % 4 = 3 := by
      rw [oddPart_a_mod_four (j + 1) h1]
      have hne2 : (j + 1) % 3 ≠ 2 := by omega
      simp [hne2]
    have hmod_rhs : (2 * a n).divMaxPow 2 % 4 = 1 := by
      have hdiv : (2 * a n).divMaxPow 2 = (a n).divMaxPow 2 := by
        rw [divMaxPow_mul (by decide) hpos]
        have h2 : (2 : ℕ).divMaxPow 2 = 1 := odd_divMaxPow_pow 1 1 (by decide)
        rw [h2, one_mul]
      rw [hdiv, oddPart_a_mod_four n hn, if_pos hm]
    rw [haj] at hmod_lhs
    omega
  have hw := winner (i := n - 1) (k := 2 * a n) (by omega) hnot (by
    have h1 : n - 1 + 2 = n + 1 := by omega
    have h2 : n - 1 + 3 = n + 2 := by omega
    rwa [h1, h2])
  have h3 : n - 1 + 4 = n + 3 := by omega
  rw [h3] at hw
  exact hw.2

/-- Unconditional sharp exponential upper bound on the class `1 mod 4` track. -/
theorem track_two_pow_bound (k : ℕ) : a (3 * k + 2) ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => rw [two]; decide
  | succ k ih =>
    have hstep := track_two_step (n := 3 * k + 2) (by omega) (by omega)
    rw [show 3 * (k + 1) + 2 = 3 * k + 2 + 3 by omega, pow_succ]
    omega

/-- Unconditional four-fold step bound across all mod-3 tracks for `n ≥ 2`. -/
theorem track_step_four {n : ℕ} (hn : 2 ≤ n) : a (n + 3) ≤ 4 * a n := by
  have hpos : 0 < a n := a_pos (by omega)
  have hfib : IsFibbinary (4 * a n * (a (n + 1) * a (n + 2))) := by
    have hprev : IsFibbinary (a n * (a (n + 1) * a (n + 2))) := by
      have hspec := (choice_spec (n - 2)).2.2
      have heq : a (n - 2 + 4) * a (n - 2 + 3) * a (n - 2 + 2) = a n * (a (n + 1) * a (n + 2)) := by
        have h1 : n - 2 + 4 = n + 2 := by omega
        have h2 : n - 2 + 3 = n + 1 := by omega
        have h3 : n - 2 + 2 = n := by omega
        rw [h1, h2, h3]; ring
      rwa [heq] at hspec
    rw [show 4 * a n * (a (n + 1) * a (n + 2)) = (a n * (a (n + 1) * a (n + 2))) * 2 ^ 2 by ring,
      fib_scale]
    exact hprev
  have hnot : 4 * a n ∉ terms (n - 1) := by
    intro hmem
    have h2mem : 2 * a n ∈ terms (n - 1) :=
      half_mem (n - 1) (2 * a n) (by omega) (by rwa [show 2 * (2 * a n) = 4 * a n by ring])
    obtain ⟨j1, hj1, hje1⟩ := List.mem_iff_getElem.mp h2mem
    obtain ⟨j2, hj2, hje2⟩ := List.mem_iff_getElem.mp hmem
    have hlen1 : j1 < n + 2 := by rw [len] at hj1; omega
    have hlen2 : j2 < n + 2 := by rw [len] at hj2; omega
    have ha1 : a (j1 + 1) = 2 * a n := (at_index hj1).trans hje1
    have ha2 : a (j2 + 1) = 4 * a n := (at_index hj2).trans hje2
    have hge1 : n + 1 ≤ j1 + 1 := by
      by_contra hlt
      by_cases hlt' : j1 + 1 < n
      · by_cases hn4 : 4 ≤ n
        · have hm2 : 2 * a n ∈ terms (n - 4) := by rw [← ha1]; exact mem_index (by omega)
          exact double_not_mem_before hn4 hm2
        · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
          · have : j1 = 0 := by omega
            subst this; rw [one, two] at ha1; omega
          · rcases (show j1 = 0 ∨ j1 = 1 by omega) with rfl | rfl
            · rw [one, three] at ha1; omega
            · rw [two, three] at ha1; omega
      · have : j1 + 1 = n := by omega
        rw [this] at ha1; omega
    have hlt12 : j1 < j2 := by
      by_contra hle
      have hne : j1 ≠ j2 := by intro he; rw [he] at ha1; omega
      have hgt : j2 < j1 := by omega
      have hj1_ne3 : j1 + 1 ≠ 3 := by intro he; rw [he, three] at ha1; omega
      have hj1_4 : 4 ≤ j1 + 1 := by omega
      have h2in : 2 * a n ∈ terms (j1 - 3) := by
        have hj2_3 : j2 < j1 - 3 + 3 := by omega
        have hm4 : 4 * a n ∈ terms (j1 - 3) := by rw [← ha2]; exact mem_index hj2_3
        exact half_mem (j1 - 3) (2 * a n) (by omega) (by rwa [show 2 * (2 * a n) = 4 * a n by ring])
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj1_4
      have hk' : j1 - 3 = k := by omega
      rw [hk', ← ha1, hk] at h2in
      exact (choice_spec k).2.1 h2in
    have hj1_eq : j1 + 1 = n + 1 := by omega
    have hj2_eq : j2 + 1 = n + 2 := by omega
    have hmod_n : (a n).divMaxPow 2 % 4 = (2 * a n).divMaxPow 2 % 4 := by
      rw [divMaxPow_mul (by decide) hpos]
      have h2 : (2 : ℕ).divMaxPow 2 = 1 := odd_divMaxPow_pow 1 1 (by decide)
      rw [h2, one_mul]
    have hmod_4n : (a n).divMaxPow 2 % 4 = (4 * a n).divMaxPow 2 % 4 := by
      rw [divMaxPow_mul (by decide) hpos]
      have h4 : (4 : ℕ).divMaxPow 2 = 1 := odd_divMaxPow_pow 2 1 (by decide)
      rw [h4, one_mul]
    rw [← ha1, hj1_eq, oddPart_a_mod_four n hn, oddPart_a_mod_four (n + 1) (by omega)] at hmod_n
    rw [← ha2, hj2_eq, oddPart_a_mod_four n hn, oddPart_a_mod_four (n + 2) (by omega)] at hmod_4n
    have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hrem with h | h | h
    · have h2 : (n + 2) % 3 = 2 := by omega
      simp [h, h2] at hmod_4n
    · have h1 : (n + 1) % 3 = 2 := by omega
      simp [h, h1] at hmod_n
    · have h1 : (n + 1) % 3 = 0 := by omega
      simp [h, h1] at hmod_n
  have hw := winner (i := n - 1) (k := 4 * a n) (by omega) hnot (by
    have h1 : n - 1 + 2 = n + 1 := by omega
    have h2 : n - 1 + 3 = n + 2 := by omega
    rwa [h1, h2])
  have h3 : n - 1 + 4 = n + 3 := by omega
  rw [h3] at hw
  exact hw.2

/-- Unconditional explicit exponential upper bounds on both class `3 mod 4` tracks. -/
theorem track_three_pow_bounds (k : ℕ) :
    a (3 * k + 3) ≤ 3 * 4 ^ k ∧ a (3 * k + 4) ≤ 6 * 4 ^ k := by
  induction k with
  | zero => rw [three, four]; decide
  | succ k ih =>
    have h1 := track_step_four (n := 3 * k + 3) (by omega)
    have h2 := track_step_four (n := 3 * k + 4) (by omega)
    rw [show 3 * (k + 1) + 3 = 3 * k + 3 + 3 by omega,
      show 3 * (k + 1) + 4 = 3 * k + 4 + 3 by omega, pow_succ]
    omega

/-- Unconditional elementary two-adic valuation upper bound for every `i : ℕ`. -/
theorem v2_pow_bound (i : ℕ) :
    padicValNat 2 (a (i + 4)) <
      (Nat.log 2 (i + 4) + 1) *
        (Nat.log 2 ((a (i + 4)).divMaxPow 2 * (a (i + 3)).divMaxPow 2 *
          (a (i + 2)).divMaxPow 2) + 2) := by
  let u := (a (i + 4)).divMaxPow 2
  let P := (a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2
  let L := Nat.log 2 (u * P) + 2
  change padicValNat 2 (a (i + 4)) < (Nat.log 2 (i + 4) + 1) * (Nat.log 2 (u * (a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2) + 2)
  rw [mul_assoc]
  by_contra! hle
  set m := Nat.log 2 (i + 4) + 1
  have hu_pos : 0 < u := (oddPart_odd (a_pos (by omega))).pos
  have hc_pos : 0 < u * P :=
    Nat.mul_pos hu_pos (Nat.mul_pos (oddPart_odd (a_pos (by omega))).pos
      (oddPart_odd (a_pos (by omega))).pos)
  have hgap : 2 * (u * P) < 2 ^ L := two_mul_lt_two_pow_log_add_two (u * P)
  have hfib_base : IsFibbinary (u * P) := by
    have hspec := (choice_spec i).2.2
    have hprod_pos : 0 < a (i + 4) * a (i + 3) * a (i + 2) := by
      have := a_pos (n := i + 4) (by omega)
      have := a_pos (n := i + 3) (by omega)
      have := a_pos (n := i + 2) (by omega)
      positivity
    have hp := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4) * a (i + 3) * a (i + 2))
    rw [← hp, mul_comm] at hspec
    have hfo := (fib_scale _ _).mp hspec
    rw [divMaxPow_mul (Nat.mul_pos (a_pos (by omega)) (a_pos (by omega))) (a_pos (by omega)),
      divMaxPow_mul (a_pos (by omega)) (a_pos (by omega)), mul_assoc] at hfo
    exact hfo
  have hlt_pow : ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k → blockSum L s < 2 ^ (k * L) := by
    intro k s hs
    have h := (blockSum_fib_and_bound hgap hfib_base k s hs).1
    have h1 : 1 ≤ u * P := hc_pos
    have h2 : blockSum L s ≤ blockSum L s * (u * P) := Nat.le_mul_of_pos_right _ h1
    omega
  have hinj_bs : ∀ k : ℕ, Set.InjOn (blockSum L) ((Finset.range k).powerset : Set (Finset ℕ)) := by
    intro k
    induction k with
    | zero =>
      intro s1 h1 s2 h2 _
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      ext x
      constructor
      · intro hx; exact (Finset.notMem_empty x (by simpa using hs1 hx)).elim
      · intro hx; exact (Finset.notMem_empty x (by simpa using hs2 hx)).elim
    | succ k ih =>
      intro s1 h1 s2 h2 heq
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      obtain ⟨hs1', hsp1⟩ := blockSum_step (L := L) hs1
      obtain ⟨hs2', hsp2⟩ := blockSum_step (L := L) hs2
      have hb1 := hlt_pow k (s1.erase k) hs1'
      have hb2 := hlt_pow k (s2.erase k) hs2'
      rw [hsp1, hsp2] at heq
      have hiff : k ∈ s1 ↔ k ∈ s2 := by
        constructor
        · intro hm1; by_contra hm2; rw [if_pos hm1, if_neg hm2] at heq; omega
        · intro hm2; by_contra hm1; rw [if_neg hm1, if_pos hm2] at heq; omega
      have herase_eq : blockSum L (s1.erase k) = blockSum L (s2.erase k) := by
        by_cases hm1 : k ∈ s1
        · have hm2 := hiff.mp hm1
          rw [if_pos hm1, if_pos hm2] at heq; omega
        · have hm2 : k ∉ s2 := fun h => hm1 (hiff.mpr h)
          rw [if_neg hm1, if_neg hm2] at heq; omega
      have hs_eq : s1.erase k = s2.erase k :=
        ih (Finset.mem_powerset.mpr hs1') (Finset.mem_powerset.mpr hs2') herase_eq
      ext x
      by_cases hxk : x = k
      · subst hxk; exact hiff
      · have := congrArg (fun t : Finset ℕ => x ∈ t) hs_eq
        simpa [Finset.mem_erase, hxk] using this
  let F : Finset (Finset ℕ) := (Finset.range m).powerset.erase ∅
  let g : Finset ℕ → ℕ := fun s => blockSum L s * u
  have hmaps : ∀ s ∈ F, g s ∈ (terms i).toFinset := by
    intro s hs
    have hs_mem := Finset.mem_erase.mp hs
    have hs_sub : s ⊆ Finset.range m := Finset.mem_powerset.mp hs_mem.2
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_mem.1
    obtain ⟨j0, hj0⟩ := hs_ne
    have hbs_pos : 0 < blockSum L s := by
      have h1 : 2 ^ (j0 * L) ≤ blockSum L s :=
        Finset.single_le_sum (f := fun j => 2 ^ (j * L)) (fun _ _ => Nat.zero_le _) hj0
      exact lt_of_lt_of_le (by positivity) h1
    have hg_pos : 0 < g s := Nat.mul_pos hbs_pos hu_pos
    have hg_lt : g s < a (i + 4) := by
      have hbs_lt : blockSum L s < 2 ^ (m * L) := hlt_pow m s hs_sub
      have hpow_le : 2 ^ (m * L) ≤ 2 ^ padicValNat 2 (a (i + 4)) :=
        Nat.pow_le_pow_right (by decide) hle
      have hspec : 2 ^ padicValNat 2 (a (i + 4)) * u = a (i + 4) :=
        Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4))
      calc g s = blockSum L s * u := rfl
        _ < 2 ^ (m * L) * u := Nat.mul_lt_mul_of_pos_right hbs_lt hu_pos
        _ ≤ 2 ^ padicValNat 2 (a (i + 4)) * u := Nat.mul_le_mul_right u hpow_le
        _ = a (i + 4) := hspec
    have hg_fib : IsFibbinary (g s * (a (i + 2) * a (i + 3))) := by
      have hfib_s := (blockSum_fib_and_bound hgap hfib_base m s hs_sub).2
      have hprod : g s * (a (i + 2) * a (i + 3)) =
          (blockSum L s * (u * P)) *
            2 ^ (padicValNat 2 (a (i + 2)) + padicValNat 2 (a (i + 3))) := by
        have h2 := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2))
        have h3 := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 3))
        calc g s * (a (i + 2) * a (i + 3))
            = (blockSum L s * u) *
              ((2 ^ padicValNat 2 (a (i + 2)) * (a (i + 2)).divMaxPow 2) *
               (2 ^ padicValNat 2 (a (i + 3)) * (a (i + 3)).divMaxPow 2)) := by
                rw [h2, h3]
          _ = (blockSum L s * (u * ((a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2))) *
              (2 ^ padicValNat 2 (a (i + 2)) * 2 ^ padicValNat 2 (a (i + 3))) := by ring
          _ = (blockSum L s * (u * P)) *
              2 ^ (padicValNat 2 (a (i + 2)) + padicValNat 2 (a (i + 3))) := by
                rw [pow_add]
      rw [hprod, fib_scale]
      exact hfib_s
    refine List.mem_toFinset.mpr ?_
    by_contra hnot
    have hle_a := (winner hg_pos hnot hg_fib).2
    omega
  have hinj_g : Set.InjOn g F := by
    intro s1 h1 s2 h2 heq
    have hbs_eq : blockSum L s1 = blockSum L s2 := Nat.mul_right_cancel hu_pos heq
    exact hinj_bs m (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2 hbs_eq
  have hF_card : F.card = 2 ^ m - 1 := by
    have hemp : (∅ : Finset ℕ) ∈ (Finset.range m).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.card_erase_of_mem hemp, Finset.card_powerset, Finset.card_range]
  have hpow_gt : i + 4 < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) (i + 4)
  have hcard_le : F.card ≤ i + 3 := by
    calc F.card = (F.image g).card := (Finset.card_image_of_injOn hinj_g).symm
      _ ≤ (terms i).toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ ≤ (terms i).length := List.toFinset_card_le _
      _ = i + 3 := len i
  omega

/-- Distinct odd parts on the class `1 mod 4` track up to index `N` (from `5` to `N`). -/
noncomputable def U1 (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 5 N).filter (fun n => n % 3 = 2)).image (fun n => (a n).divMaxPow 2)

/-- Maximum odd part on the class `1 mod 4` track up to index `N`. -/
noncomputable def B1 (N : ℕ) : ℕ :=
  ((Finset.Icc 2 N).filter (fun n => n % 3 = 2)).sup (fun n => (a n).divMaxPow 2)

/-- Maximum odd part on the class `3 mod 4` tracks up to index `N`. -/
noncomputable def M3 (N : ℕ) : ℕ :=
  ((Finset.Icc 2 N).filter (fun n => n % 3 ≠ 2)).sup (fun n => (a n).divMaxPow 2)

/-- Maximum odd part across all indices `2 ≤ n ≤ N`. -/
noncomputable def maxOdd (N : ℕ) : ℕ :=
  (Finset.Icc 2 N).sup (fun n => (a n).divMaxPow 2)

/-- Every odd part in `U1 N` appears as an actual odd term `≡ 1 (mod 4)` in `terms N`. -/
theorem U1_subset_actual_odd_terms (N : ℕ) :
    U1 N ⊆ (terms N).toFinset.filter (fun x => x % 4 = 1) := by
  intro u hu
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hnI, hnm⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn5, hnN⟩ := Finset.mem_Icc.mp hnI
  have ha_mem : a n ∈ terms N := by
    have hm := mem_index (i := n - 1) (n := N) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at hm
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
  rw [← hspec] at ha_mem
  have hu_mem : (a n).divMaxPow 2 ∈ terms N :=
    drop_twos N ((a n).divMaxPow 2) (padicValNat 2 (a n))
      (oddPart_odd (a_pos (by omega))).pos ha_mem
  have hmod : (a n).divMaxPow 2 % 4 = 1 := by
    rw [oddPart_a_mod_four n (by omega), if_pos hnm]
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_mem, hmod⟩

/-- Unconditional trade-off between the number of distinct class `1 mod 4` odd values in
`terms N` and the logarithmic size of `B1 N * M3 N ^ 2`. -/
theorem class1_distinct_vs_max_odd_tradeoff {N : ℕ} (hN : 5 ≤ N) :
    (N - 2) / 3 ≤
      (U1 N).card * ((Nat.log 2 N + 1) * (Nat.log 2 (B1 N * M3 N ^ 2) + 2)) := by
  let I := (Finset.Icc 5 N).filter (fun n => n % 3 = 2)
  have hI_card : (N - 2) / 3 ≤ I.card := by
    let img := (Finset.range ((N - 2) / 3)).image (fun k => 3 * (k + 1) + 2)
    have hsub : img ⊆ I := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hk' := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hinj : Set.InjOn (fun k => 3 * (k + 1) + 2) (Finset.range ((N - 2) / 3) : Set ℕ) :=
      fun x _ y _ h => by dsimp only at h; omega
    calc (N - 2) / 3 = (Finset.range ((N - 2) / 3)).card := (Finset.card_range _).symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ I.card := Finset.card_le_card hsub
  let E := (Nat.log 2 N + 1) * (Nat.log 2 (B1 N * M3 N ^ 2) + 2)
  let target := U1 N ×ˢ Finset.range E
  let phi : ℕ → ℕ × ℕ := fun n => ((a n).divMaxPow 2, padicValNat 2 (a n))
  have hmaps : ∀ n ∈ I, phi n ∈ target := by
    intro n hn
    obtain ⟨hnI, hnm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn5, hnN⟩ := Finset.mem_Icc.mp hnI
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨n, hn, rfl⟩, Finset.mem_range.mpr ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    have hv := v2_pow_bound i
    have hlog_n : Nat.log 2 (i + 4) ≤ Nat.log 2 N := Nat.log_mono_right hnN
    have hc4 : (a (i + 4)).divMaxPow 2 ≤ B1 N :=
      Finset.le_sup (f := fun m => (a m).divMaxPow 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩, hnm⟩)
    have hc3 : (a (i + 3)).divMaxPow 2 ≤ M3 N :=
      Finset.le_sup (f := fun m => (a m).divMaxPow 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    have hc2 : (a (i + 2)).divMaxPow 2 ≤ M3 N :=
      Finset.le_sup (f := fun m => (a m).divMaxPow 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    have hprod_le : (a (i + 4)).divMaxPow 2 * (a (i + 3)).divMaxPow 2 *
        (a (i + 2)).divMaxPow 2 ≤ B1 N * M3 N ^ 2 := by
      calc (a (i + 4)).divMaxPow 2 * (a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2
          ≤ B1 N * M3 N * M3 N :=
            Nat.mul_le_mul (Nat.mul_le_mul hc4 hc3) hc2
        _ = B1 N * M3 N ^ 2 := by ring
    have hlog_p : Nat.log 2 ((a (i + 4)).divMaxPow 2 * (a (i + 3)).divMaxPow 2 *
        (a (i + 2)).divMaxPow 2) ≤ Nat.log 2 (B1 N * M3 N ^ 2) :=
      Nat.log_mono_right hprod_le
    exact lt_of_lt_of_le hv (Nat.mul_le_mul (by omega) (by omega))
  have hinj : Set.InjOn phi (I : Set ℕ) := by
    intro x hx y hy heq
    have hx5 : 5 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hy5 : 5 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have h1 : (a x).divMaxPow 2 = (a y).divMaxPow 2 := congrArg Prod.fst heq
    have h2 : padicValNat 2 (a x) = padicValNat 2 (a y) := congrArg Prod.snd heq
    have hax : a x = a y := by
      rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a x),
        ← Nat.pow_padicValNat_mul_divMaxPow 2 (a y), h1, h2]
    exact injection x y (by omega) (by omega) hax
  calc (N - 2) / 3 ≤ I.card := hI_card
    _ = (I.image phi).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ target.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = (U1 N).card * E := by rw [Finset.card_product, Finset.card_range]

/-- Unconditional corollary: any sub-exponential odd-part bound `maxOdd N = 2^(o(N / log N))`
forces infinitely many distinct actual odd integers congruent to `1 (mod 4)` to appear in A266191. -/
theorem class1_infinite_of_subexponential_oddPart
    (hsub : ∀ C : ℕ, ∃ N : ℕ, 5 ≤ N ∧
      C * ((Nat.log 2 N + 1) * (3 * Nat.log 2 (maxOdd N) + 5)) < (N - 2) / 3) :
    ∀ K : ℕ, ∃ N : ℕ, K < ((terms N).toFinset.filter (fun x => x % 4 = 1)).card := by
  intro K
  obtain ⟨N, hN, hlt⟩ := hsub K
  refine ⟨N, ?_⟩
  have htr := class1_distinct_vs_max_odd_tradeoff hN
  have hB1 : B1 N ≤ maxOdd N := Finset.sup_mono (Finset.filter_subset _ _)
  have hM3 : M3 N ≤ maxOdd N := Finset.sup_mono (Finset.filter_subset _ _)
  have hprod : B1 N * M3 N ^ 2 ≤ maxOdd N ^ 3 := by
    calc B1 N * M3 N ^ 2 ≤ maxOdd N * maxOdd N ^ 2 :=
          Nat.mul_le_mul hB1 (Nat.pow_le_pow_left hM3 2)
      _ = maxOdd N ^ 3 := by ring
  have hlog3 : Nat.log 2 (B1 N * M3 N ^ 2) ≤ 3 * Nat.log 2 (maxOdd N) + 3 := by
    have hlt1 : maxOdd N < 2 ^ (Nat.log 2 (maxOdd N) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (maxOdd N)
    have hlt3 : maxOdd N ^ 3 < 2 ^ (3 * Nat.log 2 (maxOdd N) + 3) := by
      calc maxOdd N ^ 3 < (2 ^ (Nat.log 2 (maxOdd N) + 1)) ^ 3 :=
            Nat.pow_lt_pow_left hlt1 (by decide)
        _ = 2 ^ (3 * Nat.log 2 (maxOdd N) + 3) := by rw [← pow_mul]; congr 1; ring
    have hlt' : B1 N * M3 N ^ 2 < 2 ^ (3 * Nat.log 2 (maxOdd N) + 3) :=
      lt_of_le_of_lt hprod hlt3
    by_cases hz : B1 N * M3 N ^ 2 = 0
    · rw [hz]; simp
    · exact le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hz).mpr hlt')
  have hfac : (Nat.log 2 N + 1) * (Nat.log 2 (B1 N * M3 N ^ 2) + 2) ≤
      (Nat.log 2 N + 1) * (3 * Nat.log 2 (maxOdd N) + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have hU_lt : K < (U1 N).card := by
    by_contra! hle
    have h1 : (U1 N).card * ((Nat.log 2 N + 1) * (Nat.log 2 (B1 N * M3 N ^ 2) + 2)) ≤
        K * ((Nat.log 2 N + 1) * (3 * Nat.log 2 (maxOdd N) + 5)) :=
      Nat.mul_le_mul hle hfac
    omega
  exact lt_of_lt_of_le hU_lt (Finset.card_le_card (U1_subset_actual_odd_terms N))

/-- Unconditional converse of the dichotomy: if all odd parts congruent to `1 (mod 4)` were
bounded by a constant `B`, then the class `3 mod 4` odd parts `M3 N` would have to satisfy
an explicit exponential lower bound `2^(Ω(N / (B * log N)))`. -/
theorem finite_class1_forces_exponential_class3 {B : ℕ}
    (hB : ∀ n : ℕ, 2 ≤ n → n % 3 = 2 → (a n).divMaxPow 2 ≤ B) :
    ∀ N : ℕ, 5 ≤ N →
      (N - 2) / 3 ≤ (B + 1) * ((Nat.log 2 N + 1) * (Nat.log 2 (B * M3 N ^ 2) + 2)) := by
  intro N hN
  have htr := class1_distinct_vs_max_odd_tradeoff hN
  have hB1 : B1 N ≤ B := by
    apply Finset.sup_le
    intro n hn
    obtain ⟨hnI, hnm⟩ := Finset.mem_filter.mp hn
    exact hB n (Finset.mem_Icc.mp hnI).1 hnm
  have hU_sub : U1 N ⊆ Finset.range (B + 1) := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hnI, hnm⟩ := Finset.mem_filter.mp hn
    have hle := hB n (by have := (Finset.mem_Icc.mp hnI).1; omega) hnm
    exact Finset.mem_range.mpr (by omega)
  have hU_card : (U1 N).card ≤ B + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card hU_sub
  have hlog_le : Nat.log 2 (B1 N * M3 N ^ 2) ≤ Nat.log 2 (B * M3 N ^ 2) :=
    Nat.log_mono_right (Nat.mul_le_mul_right _ hB1)
  exact htr.trans (Nat.mul_le_mul hU_card (Nat.mul_le_mul_left _ (by omega)))

end Odd266.UnconditionalDichotomy
