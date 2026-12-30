import ClassRecurrence

/-!
# Unconditional greedy growth and residue-class structure for A266191

Built on `ClassRecurrence`, `Radius` (`OMA.R_oeis_a266191_R1_H1_R2`), and
`OMAReductions/R_oeis_a266191_R2`.

We prove five unconditional structural results for A266191:
1. `v2_triangle_bound`: quadratic upper bound on `v_2(a n) - L_n`.
2. `v2_pow_bound`: logarithmic-factor upper bound `v_2(a n) < (⌊log₂ n⌋ + 1) * L_n`.
3. `class_one_finite_exp_growth`: if odd parts in class 1 (`a (3k+2)`) are bounded
   by `M`, then class-3 odd-part products grow at least exponentially at a rate `2^(K/M)`.
4. `class_one_eq_one_matches_A269363`: if every class-1 term is a power of 2, the
   class-3 subsequence satisfies the exact A269363 greedy recurrence.
5. `no_long_four_run`: runs of consecutive `a (3k+3m) = 4 * a (3k+3(m-1))` are
   bounded by the same quadratic triangle inequality.
-/

namespace Odd266.ClassGrowth

open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2
open OMA.R_oeis_a266191_R1_H1_R2
open Odd266.ClassRecurrence
open Classical

private lemma oddP_spec (x : ℕ) : 2 ^ padicValNat 2 x * oddP x = x :=
  Nat.pow_padicValNat_mul_divMaxPow 2 x

private lemma oddP_odd {x : ℕ} (hx : 0 < x) : Odd (oddP x) :=
  Nat.odd_iff.mpr (by
    unfold oddP
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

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

private lemma padicValNat_two_eq_of_eq {x u e : ℕ} (h : x = 2 ^ e * u) (ho : Odd u) :
    padicValNat 2 x = e := by
  have hnd : ¬ 2 ∣ u := by obtain ⟨k, hk⟩ := ho; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [h, padicValNat.mul (by positivity) ho.pos.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

private lemma oddP_of_odd {x : ℕ} (hx : Odd x) : oddP x = x :=
  oddP_unique (e := 0) (by simp) hx

private lemma oddP_two_mul {x : ℕ} (hx : 0 < x) : oddP (2 * x) = oddP x :=
  oddP_unique (e := padicValNat 2 x + 1)
    (by rw [pow_succ', mul_assoc, oddP_spec]) (oddP_odd hx)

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

private lemma isFib_triple_iff_oddP {w x y : ℕ} :
    IsFibbinary (w * x * y) ↔ IsFibbinary (w * (oddP x * oddP y)) := by
  have h1 : w * x * y =
      2 ^ (padicValNat 2 x + padicValNat 2 y) * (w * (oddP x * oddP y)) := by
    calc w * x * y
        = w * (2 ^ padicValNat 2 x * oddP x) * (2 ^ padicValNat 2 y * oddP y) := by
            rw [oddP_spec x, oddP_spec y]
      _ = 2 ^ (padicValNat 2 x + padicValNat 2 y) * (w * (oddP x * oddP y)) := by
            rw [pow_add]; ring
  rw [h1, fibbinary_pow_two_mul_iff]

private lemma isFib_mul_iff_oddP_right {x y : ℕ} :
    IsFibbinary (x * y) ↔ IsFibbinary (x * oddP y) := by
  have h1 : x * y = 2 ^ padicValNat 2 y * (x * oddP y) := by
    calc x * y = x * (2 ^ padicValNat 2 y * oddP y) := by rw [oddP_spec y]
      _ = 2 ^ padicValNat 2 y * (x * oddP y) := by ring
  rw [h1, fibbinary_pow_two_mul_iff]

private lemma isFib_self_triple {n : ℕ} (hn : 4 ≤ n) :
    IsFibbinary (oddP (a n) * (oddP (a (n - 1)) * oddP (a (n - 2)))) := by
  have ht : IsFibbinary (a n * a (n - 1) * a (n - 2)) := by
    have := triple_fibbinary (n := n - 3) (by omega)
    simpa only [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
      show n - 3 + 1 = n - 2 by omega] using this
  have h := isFib_triple_iff_oddP.mp ht
  have heq : a n * (oddP (a (n - 1)) * oddP (a (n - 2))) =
      2 ^ padicValNat 2 (a n) * (oddP (a n) * (oddP (a (n - 1)) * oddP (a (n - 2)))) := by
    calc a n * (oddP (a (n - 1)) * oddP (a (n - 2)))
        = (2 ^ padicValNat 2 (a n) * oddP (a n)) * (oddP (a (n - 1)) * oddP (a (n - 2))) := by
            rw [oddP_spec (a n)]
      _ = 2 ^ padicValNat 2 (a n) * (oddP (a n) * (oddP (a (n - 1)) * oddP (a (n - 2)))) := by
            ring
  rw [heq, fibbinary_pow_two_mul_iff] at h
  exact h

private lemma mem_terms_of_lt_a {n w : ℕ} (hn : 4 ≤ n) (hw : 0 < w) (hlt : w < a n)
    (hf : IsFibbinary (w * (oddP (a (n - 1)) * oddP (a (n - 2))))) :
    w ∈ terms (n - 4) := by
  by_contra hnm
  have hf' : IsFibbinary (w * (terms (n - 4)).getLastD 0 *
      (terms (n - 4)).dropLast.getLastD 0) := by
    rw [terms_getLastD, terms_dropLast_getLastD,
      show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega]
    exact isFib_triple_iff_oddP.mpr hf
  have hle : a n ≤ w := by
    rw [a_eq_next hn]
    exact Nat.sInf_le ⟨hw, hnm, hf'⟩
  exact hlt.not_ge hle

private lemma two_mul_lt_two_pow_log_add_two (m : ℕ) :
    2 * m < 2 ^ (Nat.log 2 m + 2) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [show Nat.log 2 m + 2 = (Nat.log 2 m + 1) + 1 by omega, pow_succ']
  omega

private lemma triangle_sigma_card (k : ℕ) :
    2 * ((Finset.range k).sigma (fun p => Finset.range (k - p))).card = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.card_sigma, Finset.card_range] at ih ⊢
    rw [Finset.sum_range_succ']
    have hsum : ∑ i ∈ Finset.range k, (k + 1 - (i + 1)) =
        ∑ i ∈ Finset.range k, (k - i) := by
      refine Finset.sum_congr rfl fun i _ => by omega
    rw [hsum]
    calc 2 * (∑ i ∈ Finset.range k, (k - i) + (k + 1 - 0))
        = 2 * (∑ i ∈ Finset.range k, (k - i)) + 2 * (k + 1) := by omega
      _ = k * (k + 1) + 2 * (k + 1) := by rw [ih]
      _ = (k + 1) * (k + 1 + 1) := by ring

/-- Quadratic upper bound on the excess 2-adic valuation of `a n` over `L_n`. -/
theorem v2_triangle_bound {n : ℕ} (hn : 4 ≤ n) :
    let u := oddP (a n)
    let P := oddP (a (n - 1)) * oddP (a (n - 2))
    let L := Nat.log 2 (u * P) + 2
    let e := padicValNat 2 (a n)
    (e - L) * (e - L + 1) ≤ 2 * (n - 1) := by
  intro u P L e
  set k := e - L
  by_cases hk : k = 0
  · simp [hk]
  have hLk : L + k = e := by omega
  have hu_pos : 0 < u := oddP_pos (a_pos (n := n) (by omega))
  have hu_odd : Odd u := oddP_odd (a_pos (n := n) (by omega))
  have hL_ge : 2 ≤ L := by change 2 ≤ Nat.log 2 (u * P) + 2; omega
  have hgap : 2 * (u * P) < 2 ^ L := two_mul_lt_two_pow_log_add_two (u * P)
  have hfib_base : IsFibbinary (u * P) := isFib_self_triple hn
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range k).sigma (fun p => Finset.range (k - p))
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun pq => 2 ^ pq.2 * (2 ^ (L + pq.1) + 1) * u
  have hmaps : ∀ pq ∈ S, f pq ∈ (terms (n - 4)).toFinset := by
    intro pq hpq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hpq
    obtain ⟨hp, hq⟩ := hpq
    have hsum_le : L + pq.1 + pq.2 + 1 ≤ e := by omega
    have hw_pos : 0 < f pq := by unfold f; positivity
    have h1lt : 1 < 2 ^ (L + pq.1) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (L + pq.1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hw_lt : f pq < a n := by
      calc f pq = 2 ^ pq.2 * (2 ^ (L + pq.1) + 1) * u := rfl
        _ < 2 ^ pq.2 * 2 ^ (L + pq.1 + 1) * u := by
            refine Nat.mul_lt_mul_of_pos_right ?_ hu_pos
            refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [pow_succ']
            omega
        _ = 2 ^ (L + pq.1 + pq.2 + 1) * u := by
            rw [← pow_add, show pq.2 + (L + pq.1 + 1) = L + pq.1 + pq.2 + 1 by omega]
        _ ≤ 2 ^ e * u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) hsum_le)
        _ = a n := oddP_spec (a n)
    have hw_fib : IsFibbinary (f pq * P) := by
      have heq : f pq * P = 2 ^ pq.2 * (u * P + 2 ^ (L + pq.1) * (u * P)) := by
        unfold f; ring
      rw [heq, fibbinary_pow_two_mul_iff]
      apply fib_join hfib_base hfib_base
      exact lt_of_lt_of_le hgap (Nat.pow_le_pow_right (by decide) (by omega))
    exact List.mem_toFinset.mpr (mem_terms_of_lt_a hn hw_pos hw_lt hw_fib)
  have hinj : Set.InjOn f S := by
    rintro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
    have hodd1 : Odd ((2 ^ (L + p1) + 1) * u) := by
      refine Odd.mul ?_ hu_odd
      have hdiv : 2 ∣ 2 ^ (L + p1) := dvd_pow_self 2 (by omega)
      exact Nat.odd_iff.mpr (by omega)
    have hodd2 : Odd ((2 ^ (L + p2) + 1) * u) := by
      refine Odd.mul ?_ hu_odd
      have hdiv : 2 ∣ 2 ^ (L + p2) := dvd_pow_self 2 (by omega)
      exact Nat.odd_iff.mpr (by omega)
    have heq' : 2 ^ q1 * ((2 ^ (L + p1) + 1) * u) = 2 ^ q2 * ((2 ^ (L + p2) + 1) * u) := by
      simpa only [f, mul_assoc] using heq
    have hqeq : q1 = q2 := by
      have hv1 := padicValNat_two_eq_of_eq (x := 2 ^ q1 * ((2 ^ (L + p1) + 1) * u)) rfl hodd1
      have hv2 := padicValNat_two_eq_of_eq (x := 2 ^ q2 * ((2 ^ (L + p2) + 1) * u)) rfl hodd2
      rw [← hv1, heq', hv2]
    subst hqeq
    have hmid : 2 ^ (L + p1) + 1 = 2 ^ (L + p2) + 1 := by
      have := Nat.mul_left_cancel (show 0 < 2 ^ q1 by positivity) heq'
      exact Nat.mul_right_cancel hu_pos this
    have hp_eq : L + p1 = L + p2 := by
      have hpow_eq : 2 ^ (L + p1) = 2 ^ (L + p2) := Nat.add_right_cancel hmid
      exact Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
    have : p1 = p2 := by omega
    subst this
    rfl
  have hcard_le : S.card ≤ n - 1 := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (terms (n - 4)).toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ ≤ (terms (n - 4)).length := List.toFinset_card_le _
      _ = n - 1 := by rw [length_terms]; omega
  calc k * (k + 1) = 2 * S.card := (triangle_sigma_card k).symm
    _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 hcard_le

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
    · rw [if_pos hmem, ← Finset.sum_erase_add s _ hmem]
    · rw [if_neg hmem, add_zero, Finset.erase_eq_of_notMem hmem]

private lemma blockSum_fib_and_bound {L c : ℕ} (hgap : 2 * c < 2 ^ L) (hfib : IsFibbinary c) :
    ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k →
      2 * (blockSum L s * c) < 2 ^ (k * L) ∧ IsFibbinary (blockSum L s * c) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hempty : s = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      exact (Finset.notMem_empty i (by simpa using hs hi))
    subst hempty
    refine ⟨by simp [blockSum], ?_⟩
    simpa [blockSum] using (show IsFibbinary 0 by unfold IsFibbinary; rfl)
  | succ k ih =>
    intro s hs
    obtain ⟨hs', hsplit⟩ := blockSum_step (L := L) hs
    obtain ⟨ihb, ihf⟩ := ih (s.erase k) hs'
    rw [hsplit]
    by_cases hmem : k ∈ s
    · rw [if_pos hmem, add_mul]
      refine ⟨?_, ?_⟩
      · have hle : 2 * c + 1 ≤ 2 ^ L := by omega
        calc 2 * (blockSum L (s.erase k) * c + 2 ^ (k * L) * c)
            = 2 * (blockSum L (s.erase k) * c) + 2 ^ (k * L) * (2 * c) := by ring
          _ < 2 ^ (k * L) + 2 ^ (k * L) * (2 * c) := by omega
          _ = 2 ^ (k * L) * (2 * c + 1) := by ring
          _ ≤ 2 ^ (k * L) * 2 ^ L := Nat.mul_le_mul_left _ hle
          _ = 2 ^ ((k + 1) * L) := by rw [← pow_add]; congr 1; ring
      · exact fib_join ihf hfib ihb
    · rw [if_neg hmem, add_zero]
      refine ⟨?_, ihf⟩
      exact lt_of_lt_of_le ihb (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by omega)))

/-- Subset-sum upper bound on `v_2(a n)`: `v_2(a n) < (⌊log₂ n⌋ + 1) * L_n`. -/
theorem v2_pow_bound {n : ℕ} (hn : 4 ≤ n) :
    let u := oddP (a n)
    let P := oddP (a (n - 1)) * oddP (a (n - 2))
    let L := Nat.log 2 (u * P) + 2
    let e := padicValNat 2 (a n)
    e < (Nat.log 2 n + 1) * L := by
  intro u P L e
  by_contra! hle
  set m := Nat.log 2 n + 1
  have hu_pos : 0 < u := oddP_pos (a_pos (n := n) (by omega))
  have hc_pos : 0 < u * P :=
    Nat.mul_pos hu_pos (Nat.mul_pos (oddP_pos (a_pos (n := n - 1) (by omega)))
      (oddP_pos (a_pos (n := n - 2) (by omega))))
  have hgap : 2 * (u * P) < 2 ^ L := two_mul_lt_two_pow_log_add_two (u * P)
  have hfib_base : IsFibbinary (u * P) := isFib_self_triple hn
  have hlt_pow : ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k → blockSum L s < 2 ^ (k * L) := by
    intro k s hs
    have h := (blockSum_fib_and_bound hgap hfib_base k s hs).1
    have h1 : blockSum L s ≤ 2 * (blockSum L s * (u * P)) := by nlinarith
    exact lt_of_le_of_lt h1 h
  have hinj_bs : ∀ k : ℕ, Set.InjOn (blockSum L) (Finset.range k).powerset := by
    intro k
    induction k with
    | zero =>
      intro s1 h1 s2 h2 _
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      ext i
      constructor
      · intro hi; exact (Finset.notMem_empty i (by simpa using hs1 hi)).elim
      · intro hi; exact (Finset.notMem_empty i (by simpa using hs2 hi)).elim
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
        · have hm2 := mt hiff.mpr hm1
          rw [if_neg hm1, if_neg hm2] at heq; omega
      have hset_eq : s1.erase k = s2.erase k :=
        ih (Finset.mem_powerset.mpr hs1') (Finset.mem_powerset.mpr hs2') herase_eq
      ext i
      by_cases hi : i = k
      · subst hi; exact hiff
      · have := congrArg (fun t : Finset ℕ => i ∈ t) hset_eq
        exact iff_of_eq (by simpa only [Finset.mem_erase, hi, ne_eq, not_false_eq_true, true_and] using this)
  let T := (Finset.range m).powerset.erase ∅
  let g : Finset ℕ → ℕ := fun s => u * blockSum L s
  have hmaps : ∀ s ∈ T, g s ∈ (terms (n - 4)).toFinset := by
    intro s hs
    rw [Finset.mem_erase, Finset.mem_powerset] at hs
    obtain ⟨hne, hsub⟩ := hs
    obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hbs_pos : 0 < blockSum L s := by
      have : 2 ^ (i0 * L) ≤ blockSum L s := by
        unfold blockSum
        exact Finset.single_le_sum (f := fun i => 2 ^ (i * L)) (fun _ _ => Nat.zero_le _) hi0
      exact lt_of_lt_of_le (by positivity) this
    have hw_pos : 0 < g s := Nat.mul_pos hu_pos hbs_pos
    have hw_lt : g s < a n := by
      calc g s = u * blockSum L s := rfl
        _ < u * 2 ^ (m * L) := Nat.mul_lt_mul_of_pos_left (hlt_pow m s hsub) hu_pos
        _ = 2 ^ (m * L) * u := mul_comm _ _
        _ ≤ 2 ^ e * u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) hle)
        _ = a n := oddP_spec (a n)
    have hw_fib : IsFibbinary (g s * P) := by
      have : g s * P = blockSum L s * (u * P) := by unfold g; ring
      rw [this]
      exact (blockSum_fib_and_bound hgap hfib_base m s hsub).2
    exact List.mem_toFinset.mpr (mem_terms_of_lt_a hn hw_pos hw_lt hw_fib)
  have hinj : Set.InjOn g T := by
    intro s1 h1 s2 h2 heq
    have h1' : s1 ∈ (Finset.range m).powerset := (Finset.mem_erase.mp h1).2
    have h2' : s2 ∈ (Finset.range m).powerset := (Finset.mem_erase.mp h2).2
    exact hinj_bs m h1' h2' (Nat.mul_left_cancel hu_pos heq)
  have hT_card : T.card = 2 ^ m - 1 := by
    have hem : ∅ ∈ (Finset.range m).powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.card_erase_of_mem hem, Finset.card_powerset, Finset.card_range]
  have hcard_le : 2 ^ m - 1 ≤ n - 1 := by
    calc 2 ^ m - 1 = T.card := hT_card.symm
      _ = (T.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (terms (n - 4)).toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ ≤ (terms (n - 4)).length := List.toFinset_card_le _
      _ = n - 1 := by rw [length_terms]; omega
  have hpow_gt : n < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  omega

/-- If all class-1 odd parts `oddP (a (3*k+2))` are bounded by `M ≥ 1`, then
the adjacent class-3 odd-part products experience exponential growth at rate `2^(K/M)`. -/
theorem class_one_finite_exp_growth {M : ℕ} (hM : 1 ≤ M)
    (hb : ∀ k : ℕ, oddP (a (3 * k + 2)) ≤ M) :
    ∀ K : ℕ, 1 ≤ K → ∃ j : ℕ, j ≤ K ∧
      2 ^ (K / M) ≤ 16 * M * oddP (a (3 * j)) * oddP (a (3 * j + 1)) := by
  intro K hK
  by_cases hsmall : K < 2 * M
  · refine ⟨1, hK, ?_⟩
    have hq : K / M ≤ 1 := by
      have := Nat.div_lt_of_lt_mul (show K < M * 2 by omega)
      omega
    have h0 : 1 ≤ oddP (a 3) := oddP_pos (a_pos (by decide))
    have h1 : 1 ≤ oddP (a 4) := oddP_pos (a_pos (by decide))
    calc 2 ^ (K / M) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hq
      _ = 2 := by decide
      _ ≤ 16 * M * 1 * 1 := by omega
      _ ≤ 16 * M * oddP (a 3) * oddP (a 4) := by
          gcongr
  set q := K / M
  have hq_ge : 2 ≤ q := Nat.le_div_iff_mul_le hM |>.mpr (by omega)
  let S := Finset.range (K + 1)
  have hfiber : ∃ u ∈ Finset.Icc 1 M, q + 1 ≤ (S.filter (fun k => oddP (a (3 * k + 2)) = u)).card := by
    by_contra! hall
    have hpart : ∑ u ∈ Finset.Icc 1 M, (S.filter (fun k => oddP (a (3 * k + 2)) = u)).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, S, Finset.mem_range]
        constructor
        · rintro ⟨_, _, hk, _⟩; exact hk
        · intro hk
          exact ⟨oddP (a (3 * k + 2)),
            ⟨oddP_pos (a_pos (by omega)), hb k⟩, hk, rfl⟩
      · intro u1 _ u2 _ hne
        refine Finset.disjoint_left.mpr fun k h1 h2 => hne ?_
        rw [Finset.mem_filter] at h1 h2
        rw [← h1.2, h2.2]
    have hle : S.card ≤ M * q := by
      calc S.card = ∑ u ∈ Finset.Icc 1 M,
            (S.filter (fun k => oddP (a (3 * k + 2)) = u)).card := hpart.symm
        _ ≤ ∑ _u ∈ Finset.Icc 1 M, q := Finset.sum_le_sum fun u hu => by have := hall u hu; omega
        _ = (Finset.Icc 1 M).card * q := by rw [Finset.sum_const, smul_eq_mul]
        _ = M * q := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.card_range] at hle
    have hmq : M * q ≤ K := Nat.mul_div_le K M
    omega
  obtain ⟨u, hu_mem, hF_card⟩ := hfiber
  obtain ⟨hu_ge, hu_le⟩ := Finset.mem_Icc.mp hu_mem
  have hu_pos : 0 < u := hu_ge
  let F := S.filter (fun k => oddP (a (3 * k + 2)) = u)
  change q + 1 ≤ F.card at hF_card
  have hj_ex : ∃ j ∈ F, q ≤ padicValNat 2 (a (3 * j + 2)) := by
    by_contra! hall
    have hmaps : ∀ k ∈ F, padicValNat 2 (a (3 * k + 2)) ∈ Finset.range q := fun k hk =>
      Finset.mem_range.mpr (hall k hk)
    have hinj : Set.InjOn (fun k => padicValNat 2 (a (3 * k + 2))) F := by
      intro k1 h1 k2 h2 hveq
      dsimp only at hveq
      have hu1 := (Finset.mem_filter.mp h1).2
      have hu2 := (Finset.mem_filter.mp h2).2
      have haeq : a (3 * k1 + 2) = a (3 * k2 + 2) := by
        rw [← oddP_spec (a (3 * k1 + 2)), ← oddP_spec (a (3 * k2 + 2)), hveq, hu1, hu2]
      have := injection (3 * k1 + 2) (3 * k2 + 2) (by omega) (by omega) haeq
      omega
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_range] at hle
    omega
  obtain ⟨j, hjF, hve_ge⟩ := hj_ex
  have hj_range : j < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hjF).1
  have hu_eq : oddP (a (3 * j + 2)) = u := (Finset.mem_filter.mp hjF).2
  have hu_odd : Odd u := hu_eq ▸ oddP_odd (a_pos (by omega))
  have hj_ge : 1 ≤ j := by
    by_contra hj0
    have : j = 0 := by omega
    subst this
    have hv : padicValNat 2 (a 2) = 1 := by
      rw [a_two]
      exact padicValNat_two_eq_of_eq (x := 2) (u := 1) (e := 1) rfl (by decide)
    change q ≤ padicValNat 2 (a 2) at hve_ge
    omega
  refine ⟨j, by omega, ?_⟩
  by_contra! hlt_pow
  set n := 3 * j + 2
  set e := padicValNat 2 (a n)
  set P := oddP (a (3 * j)) * oddP (a (3 * j + 1))
  have hP_pos : 0 < P :=
    Nat.mul_pos (oddP_pos (a_pos (by omega))) (oddP_pos (a_pos (by omega)))
  have he_lt : 16 * M * P < 2 ^ e := by
    calc 16 * M * P < 2 ^ q := by simpa only [P, mul_assoc] using hlt_pow
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hve_ge
  have he_ge : 5 ≤ e := by
    have h16 : 16 ≤ 16 * M * P := by nlinarith
    have : 2 ^ 4 < 2 ^ e := by omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
    omega
  set t := e - 1
  have ht_ge : 4 ≤ t := by omega
  have he_eq : e = t + 1 := by omega
  set w := (2 ^ t + 1) * u
  have hw_pos : 0 < w := by positivity
  have hw_lt : w < a n := by
    have h1lt : 1 < 2 ^ t := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    calc w = (2 ^ t + 1) * u := rfl
      _ < 2 ^ (t + 1) * u := by
          refine Nat.mul_lt_mul_of_pos_right ?_ hu_pos
          rw [pow_succ']; omega
      _ = 2 ^ e * u := by rw [he_eq]
      _ = a n := by rw [← hu_eq, oddP_spec]
  have hP_eq : oddP (a (n - 1)) * oddP (a (n - 2)) = P := by
    rw [show n - 1 = 3 * j + 1 by omega, show n - 2 = 3 * j by omega, mul_comm]
  have hfib_base : IsFibbinary (u * P) := by
    have := isFib_self_triple (n := n) (by omega)
    rwa [hu_eq, hP_eq] at this
  have hgap : 2 * (u * P) < 2 ^ t := by
    have hpow : 16 * M * P < 2 * 2 ^ t := by
      simpa only [he_eq, pow_succ'] using he_lt
    nlinarith
  have hw_fib : IsFibbinary (w * (oddP (a (n - 1)) * oddP (a (n - 2)))) := by
    rw [hP_eq, show w * P = u * P + 2 ^ t * (u * P) by unfold w; ring]
    exact fib_join hfib_base hfib_base hgap
  have hmem : w ∈ terms (n - 4) := mem_terms_of_lt_a (by omega) hw_pos hw_lt hw_fib
  obtain ⟨i, hi1, _, hia⟩ := mem_terms_iff_exists_a.mp hmem
  have hw_odd : Odd w := by
    refine Odd.mul ?_ hu_odd
    have hdiv : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hoddP_i : oddP (a i) = w := by rw [hia, oddP_of_odd hw_odd]
  have hw_gt_M : M < w := by
    have hpow : 16 * M * P < 2 * 2 ^ t := by
      simpa only [he_eq, pow_succ'] using he_lt
    have h1 : 16 * M ≤ 16 * M * P := Nat.le_mul_of_pos_right _ hP_pos
    have h2 : 2 ^ t + 1 ≤ (2 ^ t + 1) * u := Nat.le_mul_of_pos_right _ hu_pos
    change M < (2 ^ t + 1) * u
    omega
  have hi2 : 2 ≤ i := by
    by_contra hlt2
    have : i = 1 := by omega
    subst this
    rw [a_one] at hia
    omega
  have hu_mod4 : u % 4 = 1 := by
    have := oddP_mod_four (n := n) (by omega)
    rw [if_pos (by omega), hu_eq] at this
    exact this
  have hw_mod4 : w % 4 = 1 := by
    have h4 : 4 ∣ 2 ^ t := by
      calc 4 = 2 ^ 2 := by decide
        _ ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
    have h1 : (2 ^ t + 1) % 4 = 1 := by omega
    unfold w
    rw [Nat.mul_mod, h1, hu_mod4]
  have hi_mod3 : i % 3 = 2 := by
    have := oddP_mod_four hi2
    rw [hoddP_i, hw_mod4] at this
    split_ifs at this with h
    · exact h
    · omega
  have hi_eq : i = 3 * (i / 3) + 2 := by omega
  have hle_M : oddP (a i) ≤ M := by
    rw [hi_eq]; exact hb (i / 3)
  omega

/-- Enumeration of class-3 positions `3, 4, 6, 7, 9, 10, ...` in A266191. -/
noncomputable def classThree (m : ℕ) : ℕ := a (3 * (m / 2) + 3 + m % 2)

/-- If every class-1 term `a (3*k+2)` is a power of 2, then the class-3 subsequence
satisfies the exact greedy recurrence of OEIS A269363. -/
theorem class_one_eq_one_matches_A269363 (h : ∀ k : ℕ, oddP (a (3 * k + 2)) = 1) :
    classThree 0 = 3 ∧
    ∀ m : ℕ, classThree (m + 1) =
      sInf {x : ℕ | 0 < x ∧ (∀ i ≤ m, x ≠ classThree i) ∧ IsFibbinary (x * classThree m)} := by
  refine ⟨by simp [classThree, a_three], fun m => ?_⟩
  let idx : ℕ → ℕ := fun i => 3 * (i / 2) + 3 + i % 2
  set n := idx (m + 1)
  have hn4 : 4 ≤ n := by unfold n idx; omega
  have hfib_iff : ∀ x : ℕ,
      IsFibbinary (x * (terms (n - 4)).getLastD 0 * (terms (n - 4)).dropLast.getLastD 0) ↔
      IsFibbinary (x * classThree m) := by
    intro x
    rw [terms_getLastD, terms_dropLast_getLastD,
      show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega,
      isFib_triple_iff_oddP]
    have hm_par : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm_par with hr | hr
    · have h1 : n - 1 = idx m := by unfold n idx; omega
      have h2 : n - 2 = 3 * (m / 2) + 2 := by unfold n idx; omega
      rw [h1, h2, h (m / 2), mul_one]
      exact isFib_mul_iff_oddP_right.symm
    · have h1 : n - 1 = 3 * (m / 2 + 1) + 2 := by unfold n idx; omega
      have h2 : n - 2 = idx m := by unfold n idx; omega
      rw [h1, h2, h (m / 2 + 1), one_mul]
      exact isFib_mul_iff_oddP_right.symm
  have hset :
      {x : ℕ | 0 < x ∧ x ∉ terms (n - 4) ∧
        IsFibbinary (x * (terms (n - 4)).getLastD 0 * (terms (n - 4)).dropLast.getLastD 0)} =
      {x : ℕ | 0 < x ∧ (∀ i ≤ m, x ≠ classThree i) ∧ IsFibbinary (x * classThree m)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hfib_iff]
    refine and_congr_right fun hx => ?_
    constructor
    · rintro ⟨hnot, hf⟩
      refine ⟨?_, hf⟩
      intro i hi heq
      apply hnot
      rw [mem_terms_iff_exists_a]
      exact ⟨idx i, by unfold idx; omega, by unfold n idx at *; omega, heq.symm⟩
    · rintro ⟨hnot, hf⟩
      refine ⟨?_, hf⟩
      intro hmem
      obtain ⟨j, hj1, hjl, hja⟩ := mem_terms_iff_exists_a.mp hmem
      have hcm_mod : oddP (classThree m) % 4 = 3 := by
        unfold classThree
        have := oddP_mod_four (n := idx m) (by unfold idx; omega)
        rw [if_neg (by unfold idx; omega)] at this
        exact this
      have hprod_fib : IsFibbinary (oddP x * oddP (classThree m)) := by
        have h1 := isFib_mul_iff_oddP_right.mp hf
        rw [mul_comm] at h1
        have h2 := isFib_mul_iff_oddP_right.mp h1
        rwa [mul_comm] at h2
      have hprod_odd : Odd (oddP x * oddP (classThree m)) :=
        (oddP_odd hx).mul (oddP_odd (a_pos (by omega)))
      have hprod_mod : (oddP x * oddP (classThree m)) % 4 = 1 :=
        odd_fibbinary_mod_four hprod_odd hprod_fib
      have hx_mod : oddP x % 4 = 3 := by
        rw [Nat.mul_mod, hcm_mod] at hprod_mod
        obtain ⟨r, hr⟩ := oddP_odd hx
        omega
      by_cases hj_one : j = 1
      · subst hj_one
        rw [a_one] at hja
        rw [← hja, oddP_of_odd (by decide : Odd 1)] at hx_mod
        omega
      by_cases hj_two : j % 3 = 2
      · have hj_eq : j = 3 * (j / 3) + 2 := by omega
        have := h (j / 3)
        rw [← hj_eq, hja] at this
        omega
      · let i := 2 * ((j - 3) / 3) + j % 3
        have hidx_i : idx i = j := by unfold idx i; omega
        have hi_le : i ≤ m := by unfold n idx i at *; omega
        exact hnot i hi_le (by rw [← hja]; unfold classThree; rw [← hidx_i])
  change a n = _
  rw [a_eq_next hn4]
  unfold next
  rw [hset]

/-- Consecutive four-fold jumps in class 3 (`a (3k+3m) = 4 * a (3k+3(m-1))`)
satisfy the same quadratic triangle bound as `v2_triangle_bound`. -/
theorem no_long_four_run {k T : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hrun : ∀ m : ℕ, 1 ≤ m → m ≤ T →
      a (3 * k + 3 * m) = 4 * a (3 * k + 3 * (m - 1))) :
    let u := oddP (a (3 * k))
    let e := padicValNat 2 (a (3 * k))
    let L0 := Nat.log 2 (u * u * a (3 * k + 2)) + 2
    (e + T - L0) * (e + T - L0 + 1) ≤ 2 * (3 * k + 3 * T - 1) := by
  intro u e L0
  have hu_odd : Odd u := oddP_odd (a_pos (by omega))
  have ha_run : ∀ m : ℕ, m ≤ T → a (3 * k + 3 * m) = 2 ^ (e + 2 * m) * u := by
    intro m hm
    induction m with
    | zero =>
      rw [mul_zero, add_zero]
      exact (oddP_spec (a (3 * k))).symm
    | succ m ih =>
      have hstep := hrun (m + 1) (by omega) hm
      rw [Nat.add_sub_cancel, ih (by omega)] at hstep
      rw [hstep]
      calc 4 * (2 ^ (e + 2 * m) * u) = 2 ^ 2 * 2 ^ (e + 2 * m) * u := by ring
        _ = 2 ^ (e + 2 * (m + 1)) * u := by rw [← pow_add]; congr 2; omega
  set n := 3 * k + 3 * T
  have hn4 : 4 ≤ n := by omega
  have han : a n = 2 ^ (e + 2 * T) * u := ha_run T le_rfl
  have hoddP_n : oddP (a n) = u := oddP_unique han hu_odd
  have hval_n : padicValNat 2 (a n) = e + 2 * T := padicValNat_two_eq_of_eq han hu_odd
  set n' := 3 * k + 3 * (T - 1)
  have han' : a n' = 2 ^ (e + 2 * (T - 1)) * u := ha_run (T - 1) (by omega)
  have hgt : 2 * a n' < a (n' + 3) := by
    have hstep := hrun T hT le_rfl
    rw [show 3 * k + 3 * T = n' + 3 by omega] at hstep
    rw [hstep]
    have hpos := a_pos (n := n') (by omega)
    change 2 * a n' < 4 * a n'
    omega
  have hsq := (square_core_of_gt_double (n := n') (by omega) hgt).2.1 (by omega)
  have hoddP_n2 : oddP (a (n - 2)) = u := by
    rw [show n - 2 = n' + 1 by omega, hsq.1, oddP_two_mul (a_pos (by omega))]
    exact oddP_unique han' hu_odd
  have h2_run : ∀ m : ℕ, a (3 * k + 2 + 3 * m) ≤ 2 ^ m * a (3 * k + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := sharp_step_bound_two (n := 3 * k + 2 + 3 * m) (by omega) (by omega)
      calc a (3 * k + 2 + 3 * (m + 1))
          = a (3 * k + 2 + 3 * m + 3) := by rw [Nat.mul_succ, ← add_assoc]
        _ ≤ 2 * a (3 * k + 2 + 3 * m) := hstep
        _ ≤ 2 * (2 ^ m * a (3 * k + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) * a (3 * k + 2) := by rw [pow_succ']; ring
  have hoddP_n1 : oddP (a (n - 1)) ≤ 2 ^ T * a (3 * k + 2) := by
    calc oddP (a (n - 1)) ≤ a (n - 1) := oddP_le _
      _ = a (3 * k + 2 + 3 * (T - 1)) := by congr 1; omega
      _ ≤ 2 ^ (T - 1) * a (3 * k + 2) := h2_run (T - 1)
      _ ≤ 2 ^ T * a (3 * k + 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  set P := oddP (a (n - 1)) * oddP (a (n - 2))
  set L := Nat.log 2 (oddP (a n) * P) + 2
  have hL_le : L ≤ T + L0 := by
    have hprod_le : oddP (a n) * P ≤ 2 ^ T * (u * u * a (3 * k + 2)) := by
      calc oddP (a n) * P = oddP (a (n - 1)) * (u * u) := by
            unfold P; rw [hoddP_n, hoddP_n2]; ring
        _ ≤ (2 ^ T * a (3 * k + 2)) * (u * u) := Nat.mul_le_mul_right _ hoddP_n1
        _ = 2 ^ T * (u * u * a (3 * k + 2)) := by ring
    have hlt_pow : oddP (a n) * P < 2 ^ (T + Nat.log 2 (u * u * a (3 * k + 2)) + 1) := by
      calc oddP (a n) * P ≤ 2 ^ T * (u * u * a (3 * k + 2)) := hprod_le
        _ < 2 ^ T * 2 ^ (Nat.log 2 (u * u * a (3 * k + 2)) + 1) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (by positivity)
        _ = 2 ^ (T + Nat.log 2 (u * u * a (3 * k + 2)) + 1) := by rw [← pow_add, add_assoc]
    have hlog_lt : Nat.log 2 (oddP (a n) * P) < T + Nat.log 2 (u * u * a (3 * k + 2)) + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by
        exact (Nat.mul_pos (oddP_pos (a_pos (by omega)))
          (Nat.mul_pos (oddP_pos (a_pos (by omega)))
            (oddP_pos (a_pos (by omega))))).ne')).mpr hlt_pow
    change Nat.log 2 (oddP (a n) * P) + 2 ≤ T + (Nat.log 2 (u * u * a (3 * k + 2)) + 2)
    omega
  have htri := v2_triangle_bound hn4
  dsimp only at htri
  rw [hval_n] at htri
  have hdiff : e + T - L0 ≤ e + 2 * T - L := by omega
  calc (e + T - L0) * (e + T - L0 + 1)
      ≤ (e + 2 * T - L) * (e + 2 * T - L + 1) :=
          Nat.mul_le_mul hdiff (by omega)
    _ ≤ 2 * (n - 1) := htri

end Odd266.ClassGrowth
