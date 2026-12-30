import Radius
import Bridges

/-!
# Greedy structure around the two-seed condition of A266191 R1.H1.R2

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191 . Builds on R2 (#344571) and R1.H1.R2 (#401195)
in lefttosolve2/open-math-agents.

For each residue class r in {1, 3} mod 4, R1.H1.R2.H1 asks for a single odd x
congruent to r mod 4 whose positive even levels all appear. We relate this to
recurrence, bounded liminf of odd parts, adjacent fibbinary products, and the
exact greedy cases where a term beats or exceeds twice its predecessor three
positions earlier.
-/

namespace Odd266.ClassRecurrence
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2
open OMA.R_oeis_a266191_R1_H1_R2
open Classical

abbrev oddP (x : ℕ) : ℕ := x.divMaxPow 2

abbrev High (x : ℕ) : Prop :=
  ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2 ^ (e + 1) * x

private lemma oddP_spec (x : ℕ) : 2 ^ padicValNat 2 x * oddP x = x :=
  Nat.pow_padicValNat_mul_divMaxPow 2 x

private lemma oddP_odd {x : ℕ} (hx : 0 < x) : Odd (oddP x) :=
  Nat.odd_iff.mpr (by unfold oddP; have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'; omega)

private lemma oddP_pos {x : ℕ} (hx : 0 < x) : 0 < oddP x := (oddP_odd hx).pos

private lemma oddP_le (x : ℕ) : oddP x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [oddP]
  · exact Nat.le_of_dvd hx ⟨2 ^ padicValNat 2 x, by rw [mul_comm]; exact (oddP_spec x).symm⟩

private lemma oddP_unique {x u e : ℕ} (h : x = 2 ^ e * u) (ho : Odd u) : oddP x = u := by
  have hp : 0 < x := by rw [h]; have := ho.pos; positivity
  have hc := oddP_odd hp
  have hpow : 2 ^ padicValNat 2 x * oddP x = 2 ^ e * u := (oddP_spec x).trans h
  rcases lt_trichotomy (padicValNat 2 x) e with hlt | heq | hgt
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hj, add_assoc, pow_add, mul_assoc] at hpow
    have h1 := Nat.mul_left_cancel (show 0 < 2 ^ padicValNat 2 x by positivity) hpow
    rw [h1, pow_succ', mul_assoc] at hc
    have := Nat.odd_iff.mp hc; omega
  · rw [heq] at hpow
    exact Nat.mul_left_cancel (by positivity) hpow
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hgt
    rw [hj, add_assoc, pow_add, mul_assoc] at hpow
    have h1 := Nat.mul_left_cancel (show 0 < 2 ^ e by positivity) hpow
    rw [← h1, pow_succ', mul_assoc] at ho
    have := Nat.odd_iff.mp ho; omega

private lemma oddP_of_odd {x : ℕ} (hx : Odd x) : oddP x = x :=
  oddP_unique (e := 0) (by simp) hx

private lemma oddP_two_mul {x : ℕ} (hx : 0 < x) : oddP (2 * x) = oddP x :=
  oddP_unique (e := padicValNat 2 x + 1)
    (by rw [pow_succ', mul_assoc, oddP_spec]) (oddP_odd hx)

private lemma oddP_pow_two_mul {x : ℕ} (e : ℕ) (hx : 0 < x) : oddP (2 ^ e * x) = oddP x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, oddP_two_mul (by positivity), ih]

private lemma oddP_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    oddP (x * y) = oddP x * oddP y :=
  oddP_unique (e := padicValNat 2 x + padicValNat 2 y)
    (by rw [pow_add, mul_mul_mul_comm (2 ^ _), oddP_spec, oddP_spec])
    ((oddP_odd hx).mul (oddP_odd hy))

private lemma oddP_mod_four {n : ℕ} (hn : 2 ≤ n) :
    oddP (a n) % 4 = if n % 3 = 2 then 1 else 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst h2
      rw [a_two, oddP_unique (x := 2) (e := 1) (u := 1) rfl (by decide)]; decide
    by_cases h3 : n = 3
    · subst h3
      rw [a_three, oddP_of_odd (by decide : Odd 3)]; decide
    have ht : IsFibbinary (a n * a (n - 1) * a (n - 2)) := by
      have := triple_fibbinary (n := n - 3) (by omega)
      simpa only [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
        show n - 3 + 1 = n - 2 by omega] using this
    have hp0 := a_pos (n := n) (by omega)
    have hp1 := a_pos (n := n - 1) (by omega)
    have hp2 := a_pos (n := n - 2) (by omega)
    have hprod_fib : IsFibbinary (oddP (a n) * oddP (a (n - 1)) * oddP (a (n - 2))) := by
      have hmul := oddP_mul (Nat.mul_pos hp0 hp1) hp2
      rw [oddP_mul hp0 hp1] at hmul
      apply (fibbinary_pow_two_mul_iff (padicValNat 2 (a n * a (n - 1) * a (n - 2))) _).mp
      rw [← hmul, oddP_spec]
      exact ht
    have hprod_odd : Odd (oddP (a n) * oddP (a (n - 1)) * oddP (a (n - 2))) :=
      ((oddP_odd hp0).mul (oddP_odd hp1)).mul (oddP_odd hp2)
    have hprod1 : (oddP (a n) * oddP (a (n - 1)) * oddP (a (n - 2))) % 4 = 1 :=
      odd_fibbinary_mod_four hprod_odd hprod_fib
    have hpm : (oddP (a n) % 4 * (oddP (a (n - 1)) % 4) *
        (oddP (a (n - 2)) % 4)) % 4 = 1 := by
      calc (oddP (a n) % 4 * (oddP (a (n - 1)) % 4) *
              (oddP (a (n - 2)) % 4)) % 4
          = ((oddP (a n) * oddP (a (n - 1))) % 4 * (oddP (a (n - 2)) % 4)) % 4 := by
              rw [Nat.mul_mod (oddP (a n)) (oddP (a (n - 1))) 4, Nat.mod_mul_mod]
        _ = (oddP (a n) * oddP (a (n - 1)) * oddP (a (n - 2))) % 4 := by
              rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
        _ = 1 := hprod1
    have h1 := ih (n - 1) (by omega) (by omega)
    have h2' := ih (n - 2) (by omega) (by omega)
    rw [h1, h2'] at hpm
    have ho0 := oddP_odd hp0
    obtain ⟨r, hr⟩ := ho0
    split_ifs at * <;> omega

private lemma ray_eq_oddP {i x : ℕ} (hx : Odd x) :
    Ray i x ↔ oddP (a i) = x := by
  constructor
  · rintro ⟨e, he⟩
    exact oddP_unique he hx
  · intro h
    exact ⟨padicValNat 2 (a i), by rw [← h, oddP_spec]⟩

/-- Full positive even levels on an odd ray are equivalent to infinitely
many visits to that ray, by injectivity and dyadic downward closure. -/
theorem high_iff_returns {x : ℕ} (hx : Odd x) : High x ↔ Returns x := by
  constructor
  · intro h B
    let f : ℕ → ℕ := fun e => Classical.choose (h e)
    have he : ∀ e, a (f e) = 2 ^ (e + 1) * x := fun e => (Classical.choose_spec (h e)).2
    have hinj : Function.Injective f := by
      intro i j hij
      have eq : 2 ^ (i + 1) * x = 2 ^ (j + 1) * x := by rw [← he i, ← he j, hij]
      have hp := Nat.eq_of_mul_eq_mul_right hx.pos eq
      have := Nat.pow_right_injective (by decide : 1 < 2) hp
      omega
    obtain ⟨_, ⟨e, rfl⟩, hgt⟩ :=
      Set.infinite_iff_exists_gt.mp (Set.infinite_range_of_injective hinj) B
    exact ⟨f e, hgt.le, e + 1, he e⟩
  · intro hr e
    have collect : ∀ m : ℕ, ∃ S : Finset ℕ, S.card = m ∧ ∀ i ∈ S, 1 ≤ i ∧ Ray i x := by
      intro m
      induction m with
      | zero => exact ⟨∅, rfl, by simp⟩
      | succ m ih =>
        obtain ⟨S, hcard, hS⟩ := ih
        obtain ⟨i, hi, hri⟩ := hr (S.sup id + 1)
        have hni : i ∉ S := fun hm => by
          have hs : i ≤ S.sup id := Finset.le_sup (f := id) hm
          omega
        refine ⟨insert i S, by rw [Finset.card_insert_of_notMem hni, hcard], ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact ⟨by omega, hri⟩
        · exact hS j hj'
    obtain ⟨S, hcard, hS⟩ := collect (e + 2)
    have hbig : ∃ i ∈ S, ∃ f : ℕ, e + 1 ≤ f ∧ a i = 2 ^ f * x := by
      by_contra! hall
      let g : ℕ → ℕ := fun i => padicValNat 2 (a i)
      have hval : ∀ {i fi : ℕ}, a i = 2 ^ fi * x → g i = fi := by
        intro i fi hfi
        have hnd : ¬ 2 ∣ x := by obtain ⟨k, hk⟩ := hx; omega
        change padicValNat 2 (a i) = fi
        rw [hfi, padicValNat.mul (by positivity) hx.pos.ne',
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd, add_zero]
      have hmap : ∀ i ∈ S, g i ∈ Finset.range (e + 1) := by
        intro i hi
        obtain ⟨_, f, hf⟩ := hS i hi
        have hf_lt : f < e + 1 := by
          by_contra! hge
          exact hall i hi f hge hf
        exact Finset.mem_range.mpr (hval hf ▸ hf_lt)
      have hinj : Set.InjOn g S := by
        intro i hi j hj hge
        obtain ⟨hi1, fi, hfi⟩ := hS i hi
        obtain ⟨hj1, fj, hfj⟩ := hS j hj
        have hfeq : fi = fj := by rw [← hval hfi, ← hval hfj, hge]
        exact injection i j hi1 hj1 (by rw [hfi, hfj, hfeq])
      have hle := Finset.card_le_card_of_injOn g hmap hinj
      rw [hcard, Finset.card_range] at hle
      omega
    obtain ⟨i, hi, f, hfe, hf⟩ := hbig
    have hi1 : 1 ≤ i := (hS i hi).1
    have hmem : a i ∈ terms (i - 1) :=
      mem_terms_iff_exists_a.mpr ⟨i, hi1, by omega, rfl⟩
    have hpow : 2 ^ (e + 1) * x ∈ terms (i - 1) := by
      have hsub : f = (f - (e + 1)) + (e + 1) := by omega
      rw [hf, hsub, pow_add, mul_assoc] at hmem
      exact drop_twos (i - 1) (2 ^ (e + 1) * x) (f - (e + 1)) (by have := hx.pos; positivity) hmem
    obtain ⟨j, hj, _, hja⟩ := mem_terms_iff_exists_a.mp hpow
    exact ⟨j, hj, hja⟩

/-- In either residue class r ∈ {1, 3}, a finite liminf of odd parts is
equivalent to the existence of a seed ray with all positive even levels. -/
theorem bounded_liminf_iff_high {r : ℕ} (hr : r = 1 ∨ r = 3) :
    (∃ M : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧
      oddP (a n) % 4 = r ∧ oddP (a n) ≤ M) ↔
    ∃ x : ℕ, x % 4 = r ∧ High x := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra hnone
    push Not at hnone
    have hfin : ∀ x : Fin (M + 1), ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 1 ≤ n →
        x.val % 4 = r → oddP (a n) ≠ x.val := by
      intro x
      by_cases hxr : x.val % 4 = r
      · have hxodd : Odd x.val := Nat.odd_iff.mpr (by omega)
        have hnr : ¬ Returns x.val := fun h => hnone x.val hxr ((high_iff_returns hxodd).mpr h)
        unfold Returns at hnr
        push Not at hnr
        obtain ⟨B, hB⟩ := hnr
        exact ⟨B, fun n hn _ _ he => hB n hn ((ray_eq_oddP hxodd).mpr he)⟩
      · exact ⟨0, fun _ _ _ hc => (hxr hc).elim⟩
    choose f hf using hfin
    let B := Finset.univ.sup f + 1
    obtain ⟨n, hnB, hn1, hnr, hle⟩ := hM B
    let idx : Fin (M + 1) := ⟨oddP (a n), Nat.lt_succ_of_le hle⟩
    have hfb : f idx ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ idx)
    exact hf idx n (by omega) hn1 hnr rfl
  · rintro ⟨x, hxr, hx⟩
    have hxodd : Odd x := Nat.odd_iff.mpr (by omega)
    refine ⟨x, fun B => ?_⟩
    obtain ⟨n, hn, hray⟩ := (high_iff_returns hxodd).mp hx (B + 1)
    exact ⟨n, by omega, by omega, by rwa [(ray_eq_oddP hxodd).mp hray],
      ((ray_eq_oddP hxodd).mp hray).le⟩

/-- Without a seed ray in class r, odd parts in class r tend to infinity. -/
theorem core_diverges_of_no_seed {r : ℕ} (hr : r = 1 ∨ r = 3)
    (hno : ¬ ∃ x : ℕ, x % 4 = r ∧ High x) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
      oddP (a n) % 4 = r → M < oddP (a n) := by
  intro M
  by_contra h
  push Not at h
  apply hno
  exact (bounded_liminf_iff_high hr).mp ⟨M, h⟩

/-- In each residue class r ∈ {1, 3}, either arbitrarily large actual odd
values in class r occur, or R1.H1.R2.H1 holds for class r. -/
theorem class_dichotomy {r : ℕ} (hr : r = 1 ∨ r = 3) :
    (∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ Odd (a n) ∧ a n % 4 = r ∧ B < a n) ∨
    (∃ x : ℕ, x % 4 = r ∧ High x) := by
  by_cases h : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ Odd (a n) ∧ a n % 4 = r ∧ B < a n
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨M, hM⟩ := h
  apply (bounded_liminf_iff_high hr).mp
  refine ⟨M, fun B => ?_⟩
  let n := 3 * B + (if r = 1 then 2 else 3)
  have hn2 : 2 ≤ n := by unfold n; split_ifs <;> omega
  have hmod : oddP (a n) % 4 = r := by
    rw [oddP_mod_four hn2]
    unfold n
    split_ifs at * <;> omega
  have hmem : a n ∈ terms (n - 1) :=
    mem_terms_iff_exists_a.mpr ⟨n, by omega, by omega, rfl⟩
  rw [← oddP_spec (a n)] at hmem
  have hodd_mem := drop_twos (n - 1) (oddP (a n)) (padicValNat 2 (a n))
    (oddP_pos (a_pos (by omega))) hmem
  obtain ⟨j, hj, _, hja⟩ := mem_terms_iff_exists_a.mp hodd_mem
  have hle : oddP (a n) ≤ M := by
    rw [← hja]
    exact hM j hj (by rw [hja]; exact oddP_odd (a_pos (by omega))) (by rw [hja]; exact hmod)
  exact ⟨n, by unfold n; split_ifs <;> omega, by omega, hmod, hle⟩

/-- Directly supplies R1.H1.R2.H1 if each odd residue class has finite
liminf of odd parts. -/
theorem radius_H1_of_bounded_liminf
    (h1 : ∃ M : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧
      oddP (a n) % 4 = 1 ∧ oddP (a n) ≤ M)
    (h3 : ∃ M : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧
      oddP (a n) % 4 = 3 ∧ oddP (a n) ≤ M) :
    OMA.R_oeis_a266191_R1_H1_R2.H1 := by
  intro r hr
  rcases hr with rfl | rfl
  · exact (bounded_liminf_iff_high (Or.inl rfl)).mp h1
  · exact (bounded_liminf_iff_high (Or.inr rfl)).mp h3

/-- If infinitely many terms in class r stay within a fixed multiple of
their power-of-two factor, class r has a recurrent seed ray. -/
theorem seed_of_bounded_factor {r M : ℕ} (hr : r = 1 ∨ r = 3)
    (h : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧
      oddP (a n) % 4 = r ∧ a n ≤ M * 2 ^ padicValNat 2 (a n)) :
    ∃ x : ℕ, x % 4 = r ∧ High x := by
  apply (bounded_liminf_iff_high hr).mp
  refine ⟨M, fun B => ?_⟩
  obtain ⟨n, hnB, hn1, hnr, hle⟩ := h B
  have hcore : oddP (a n) ≤ M := by
    have : oddP (a n) * 2 ^ padicValNat 2 (a n) ≤ M * 2 ^ padicValNat 2 (a n) := by
      rwa [mul_comm, oddP_spec]
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  exact ⟨n, hnB, hn1, hnr, hcore⟩

/-- Full positive even levels on ray 1 occur iff infinitely many adjacent
pairs in A266191 have a fibbinary product. -/
theorem high_one_iff_fib_pair :
    High 1 ↔ ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ IsFibbinary (a n * a (n + 1)) := by
  constructor
  · intro h B
    obtain ⟨m, hm, hf⟩ := (necessary_late_of_high (by decide : Odd 1) h) (B + 2)
    refine ⟨m + 2, by omega, ?_⟩
    rwa [terms_getLastD, terms_dropLast_getLastD, one_mul, mul_comm] at hf
  · intro h
    have hl : Late 1 := by
      intro B
      obtain ⟨n, hn, hf⟩ := h (B + 2)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      refine ⟨m, by omega, ?_⟩
      rw [terms_getLastD, terms_dropLast_getLastD, one_mul, mul_comm]
      exact hf
    exact fun e => by
      obtain ⟨m, hm⟩ := all_powers_of_cofinally_fibbinary (by decide) hl (e + 1)
      obtain ⟨i, hi, _, hi'⟩ := mem_terms_iff_exists_a.mp hm
      exact ⟨i, hi, hi'⟩
where
  necessary_late_of_high {x : ℕ} (hx : Odd x) (h : High x) : Late x := by
    intro B
    let e := (terms B).sum + 1
    obtain ⟨i, hi, he⟩ := h e
    have hb : (terms B).sum < a i := by
      rw [he]
      exact lt_of_lt_of_le ((show (terms B).sum < e + 1 by unfold e; omega).trans
        Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ hx.pos)
    have hlarge : B + 3 < i := by
      by_contra! hle
      have hm : a i ∈ terms B :=
        mem_terms_iff_exists_a.mpr ⟨i, hi, by omega, rfl⟩
      exact hb.not_ge (List.le_sum_of_mem hm)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
    refine ⟨m, by omega, ?_⟩
    have hf := triple_fibbinary (n := m + 1) (by omega)
    rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, he,
      show 2 ^ (e + 1) * x * a (m + 3) * a (m + 2) =
        2 ^ (e + 1) * (x * a (m + 3) * a (m + 2)) by ring,
      fibbinary_pow_two_mul_iff] at hf
    rwa [terms_getLastD, terms_dropLast_getLastD]

/-- If class 1 has no recurrent seed ray, no sufficiently late adjacent
pair in A266191 has a fibbinary product. -/
theorem no_fibbinary_pair_of_no_class_one_seed
    (hno : ¬ ∃ x : ℕ, x % 4 = 1 ∧ High x) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ¬ IsFibbinary (a n * a (n + 1)) := by
  have h1 : ¬ High 1 := fun hh => hno ⟨1, by decide, hh⟩
  have h := mt high_one_iff_fib_pair.mpr h1
  push Not at h
  exact h

/-- If a greedy choice equals twice the term three steps earlier, it stays
on the exact same odd ray. -/
theorem core_eq_of_eq_double {n : ℕ} (hn : 1 ≤ n) (h : a (n + 3) = 2 * a n) :
    oddP (a (n + 3)) = oddP (a n) := by
  rw [h, oddP_two_mul (a_pos hn)]

/-- Sharpening `sharp_step_bound_four` using the true greedy choice:
exceeding `2 * a n` at step `n + 3` can happen only in class 3, forces the
intervening term in the same residue class to equal `2 * a n`, and forces
a squared odd core in the preceding fibbinary triple. -/
theorem square_core_of_gt_double {n : ℕ} (hn : 2 ≤ n) (hgt : 2 * a n < a (n + 3)) :
    n % 3 ≠ 2 ∧
    (n % 3 = 0 → a (n + 1) = 2 * a n ∧
      IsFibbinary (oddP (a n) ^ 2 * oddP (a (n + 2)))) ∧
    (n % 3 = 1 → a (n + 2) = 2 * a n ∧
      IsFibbinary (oddP (a n) ^ 2 * oddP (a (n + 1)))) := by
  have hmod : n % 3 ≠ 2 := fun hm => (sharp_step_bound_two hn hm).not_gt hgt
  have hnext : a (n + 3) = next (terms (n - 1)) := by
    rw [a_eq_next (by omega), show n + 3 - 4 = n - 1 by omega]
  have hfib : IsFibbinary ((2 * a n) * (terms (n - 1)).getLastD 0 *
      (terms (n - 1)).dropLast.getLastD 0) := by
    rw [terms_getLastD, terms_dropLast_getLastD,
      show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega]
    have ht' := triple_fibbinary (n := n - 1) (by omega)
    rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega,
      show n - 1 + 1 = n by omega] at ht'
    rw [show 2 * a n * a (n + 2) * a (n + 1) = 2 * (a (n + 2) * a (n + 1) * a n) by ring]
    exact fibbinary_double ht'
  have hmem : 2 * a n ∈ terms (n - 1) := by
    by_contra hnm
    have hle : a (n + 3) ≤ 2 * a n := by
      rw [hnext]
      exact Nat.sInf_le ⟨by have := a_pos (n := n) (by omega); omega, hnm, hfib⟩
    exact hgt.not_ge hle
  obtain ⟨j, hj1, hjl, hjv⟩ := mem_terms_iff_exists_a.mp hmem
  have hgtj : n < j := by
    by_contra! hle
    exact pow_two_mul_a_not_mem_prev hn (e := 1) (by decide) j hj1 hle (by simpa using hjv)
  have hpair : j = n + 1 ∨ j = n + 2 := by omega
  have hmn := oddP_mod_four hn
  rw [if_neg hmod] at hmn
  have hmj : oddP (a j) % 4 = 3 := by rw [hjv, oddP_two_mul (a_pos (by omega)), hmn]
  have hmj' := oddP_mod_four (n := j) (by omega)
  have htri : IsFibbinary (oddP (a (n + 2)) * oddP (a (n + 1)) * oddP (a n)) := by
    have ht := triple_fibbinary (n := n - 1) (by omega)
    rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega,
      show n - 1 + 1 = n by omega] at ht
    have hmul := oddP_mul (Nat.mul_pos (a_pos (by omega : 1 ≤ n + 2)) (a_pos (by omega : 1 ≤ n + 1)))
      (a_pos (by omega : 1 ≤ n))
    rw [oddP_mul (a_pos (by omega : 1 ≤ n + 2)) (a_pos (by omega : 1 ≤ n + 1))] at hmul
    apply (fibbinary_pow_two_mul_iff (padicValNat 2 (a (n + 2) * a (n + 1) * a n)) _).mp
    rw [← hmul, oddP_spec]
    exact ht
  refine ⟨hmod, ?_, ?_⟩
  · intro h0
    rcases hpair with rfl | rfl
    · refine ⟨hjv, ?_⟩
      rw [hjv, oddP_two_mul (a_pos (by omega))] at htri
      rwa [show oddP (a n) ^ 2 * oddP (a (n + 2)) =
        oddP (a (n + 2)) * oddP (a n) * oddP (a n) by ring]
    · rw [if_pos (by omega)] at hmj'; omega
  · intro h1
    rcases hpair with rfl | rfl
    · rw [if_pos (by omega)] at hmj'; omega
    · refine ⟨hjv, ?_⟩
      rw [hjv, oddP_two_mul (a_pos (by omega))] at htri
      rwa [show oddP (a n) ^ 2 * oddP (a (n + 1)) =
        oddP (a n) * oddP (a (n + 1)) * oddP (a n) by ring]

/-- Without a recurrent seed ray in class 1, the greedy choice strictly
beats `2 * a (3k+2)` at arbitrarily late stages. -/
theorem class_one_drop_of_no_seed (hno : ¬ ∃ x : ℕ, x % 4 = 1 ∧ High x) :
    ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧ a (3 * k + 5) < 2 * a (3 * k + 2) := by
  intro B
  by_contra! hall
  have hconst : ∀ k : ℕ, B ≤ k → oddP (a (3 * k + 2)) = oddP (a (3 * B + 2)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hle := sharp_step_bound_two (n := 3 * k + 2) (by omega) (by omega)
      rw [show 3 * k + 2 + 3 = 3 * k + 5 by omega] at hle
      have hge := hall k hk
      have heq : a (3 * (k + 1) + 2) = 2 * a (3 * k + 2) := by
        rw [show 3 * (k + 1) + 2 = 3 * k + 5 by omega]; omega
      rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega,
        core_eq_of_eq_double (by omega)
          (by rwa [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega] at heq),
        ih]
  apply hno
  apply (bounded_liminf_iff_high (Or.inl rfl)).mp
  refine ⟨oddP (a (3 * B + 2)), fun M => ?_⟩
  let k := B + M
  refine ⟨3 * k + 2, by unfold k; omega, by omega, ?_, (hconst k (by omega)).le⟩
  rw [oddP_mod_four (by omega), if_pos (by omega)]

/-- Without a recurrent seed ray in class 3, the greedy choice fails to
reach `4 * a n` (and switches odd core) at arbitrarily late class-3 indices. -/
theorem class_three_drop_of_no_seed (hno : ¬ ∃ x : ℕ, x % 4 = 3 ∧ High x) :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ n % 3 ≠ 2 ∧ a (n + 3) < 4 * a n ∧
      oddP (a (n + 3)) ≠ oddP (a n) := by
  intro B
  by_contra! hall
  have hstay : ∀ k : ℕ, oddP (a (3 * (B + 1) + 3 * k)) =
      oddP (a (3 * (B + 1))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let n := 3 * (B + 1) + 3 * k
      have hle := sharp_step_bound_four (n := n) (by omega)
      by_cases hlt : a (n + 3) < 4 * a n
      · have hsame := hall n (by unfold n; omega) (by unfold n; omega) hlt
        rw [show 3 * (B + 1) + 3 * (k + 1) = n + 3 by unfold n; omega, hsame, ih]
      · have heq : a (n + 3) = 4 * a n := by omega
        have hcore : oddP (a (n + 3)) = oddP (a n) := by
          rw [heq, show 4 * a n = 2 ^ 2 * a n by ring, oddP_pow_two_mul 2 (a_pos (by omega))]
        rw [show 3 * (B + 1) + 3 * (k + 1) = n + 3 by unfold n; omega, hcore, ih]
  apply hno
  apply (bounded_liminf_iff_high (Or.inr rfl)).mp
  refine ⟨oddP (a (3 * (B + 1))), fun M => ?_⟩
  let n := 3 * (B + 1) + 3 * M
  refine ⟨n, by unfold n; omega, by omega, ?_, (hstay M).le⟩
  rw [oddP_mod_four (by omega), if_neg (by unfold n; omega)]

end Odd266.ClassRecurrence
