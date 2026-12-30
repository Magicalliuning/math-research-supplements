import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional 2-Adic Valuation Energy Identity, Exact Ray-Order Law, and Zero-Log Cauchy-Schwarz Odd-Part Bounds

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only):

1. **Exact Half-Precedence (`unconditional_even_term_has_unique_half_earlier`)**:
   Every even term `a n` (`n ≥ 1`, `2 ∣ a n`) has a unique strictly earlier index `1 ≤ m < n`
   with `2 * a m = a n`.

2. **Strict Valuation Monotonicity & Exact Ray-Order Law
   (`unconditional_ray_valuation_strictly_increasing`,
    `unconditional_exact_valuation_eq_earlier_ray_count`,
    `unconditional_ray_exact_doubling_law`)**:
   - Whenever `1 ≤ m < n` share the same odd part `(a m).divMaxPow 2 = (a n).divMaxPow 2`,
     `padicValNat 2 (a m) < padicValNat 2 (a n)` and `2 * a m ≤ a n`.
   - For EVERY `n ≥ 1`, `padicValNat 2 (a n)` equals **exactly** the number of strictly earlier
     indices `i ∈ [1, n)` having the same odd part as `a n`.
   - Consequently, for EVERY `1 ≤ m < n` with the same odd part,
     `a n = 2 ^ k * a m` where `k = |{i ∈ [m, n) : (a i).divMaxPow 2 = (a m).divMaxPow 2}|`.

3. **Exact Zero-Error 2-Adic Valuation Energy Identity (`unconditional_valuation_energy_identity`,
   `unconditional_class_valuation_energy_identities`)**:
   For EVERY `N : ℕ`:
   - `2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N = ∑ u ∈ OddParts N, (Ray N u).card ^ 2`,
   - and the exact same zero-error identity holds separately in each residue class `1 (mod 4)` and
     `3 (mod 4)`:
     `2 * (∑ n ∈ IdxClass N r, padicValNat 2 (a n)) + (IdxClass N r).card = ∑ u ∈ OddPartsClass N r, (Ray N u).card ^ 2`.

4. **Zero-Logarithm Cauchy-Schwarz Lower Bounds on Distinct Odd Parts
   (`unconditional_cauchy_schwarz_oddparts_from_valuation`,
    `unconditional_cauchy_schwarz_class_oddparts_from_valuation`,
    `unconditional_linear_oddparts_of_bounded_avg_valuation`)**:
   For EVERY `N : ℕ` (with zero error terms and zero logarithms):
   - `N ^ 2 ≤ (OddParts N).card * (2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N)`,
   - `(IdxClass N r).card ^ 2 ≤ (OddPartsClass N r).card * (2 * (∑ n ∈ IdxClass N r, padicValNat 2 (a n)) + (IdxClass N r).card)`.
   In particular, any linear bound `∑_{n=1}^N v_2(a n) ≤ C * N` forces `N ≤ (2 * C + 1) * (OddParts N).card`
   (linearly many distinct odd parts with zero logarithmic loss).

5. **Unconditional Product & Even-Count Valuation Bounds
   (`unconditional_product_ge_two_pow_valuation_sum`, `unconditional_even_count_le_valuation_sum`)**:
   For EVERY `N : ℕ`, `2 ^ (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) ≤ ∏ n ∈ Finset.Icc 1 N, a n`,
   and `((Finset.Icc 1 N).filter (fun n => 2 ∣ a n)).card ≤ ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)`.
-/

namespace OMA.Odd266.UnconditionalValuationEnergyIdentity

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Set of distinct odd parts occurring among `a 1, ..., a N`. -/
noncomputable def OddParts (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)

/-- Indices `n ∈ {1, ..., N}` whose term `a n` has odd part `u`. -/
noncomputable def Ray (N u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 = u)

/-- Indices `n ∈ {1, ..., N}` whose odd part is `≡ r (mod 4)`. -/
noncomputable def IdxClass (N r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = r)

/-- Distinct odd parts `u ≡ r (mod 4)` occurring among `a 1, ..., a N`. -/
noncomputable def OddPartsClass (N r : ℕ) : Finset ℕ :=
  (IdxClass N r).image (fun n => (a n).divMaxPow 2)

section Helpers

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma padicValNat_two_pow_mul_odd (e u : ℕ) (hu : Odd u) :
    padicValNat 2 (2 ^ e * u) = e := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h2, add_zero]

private lemma divMaxPow_odd {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

private lemma padicValNat_pos_of_two_dvd {x : ℕ} (hx : 0 < x) (h2 : 2 ∣ x) :
    1 ≤ padicValNat 2 x := by
  by_contra! h0
  have hv0 : padicValNat 2 x = 0 := by omega
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  rw [hv0, pow_zero, one_mul] at hspec
  have hodd : Odd x := hspec ▸ divMaxPow_odd hx
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := h2
  omega

private lemma drop_twos_before {n e k u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hke : k < e)
    (han : a n = 2 ^ e * u) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ a m = 2 ^ k * u := by
  by_cases hn4 : 4 ≤ n
  · have hmem : 2 ^ e * u ∈ terms (n - 3) :=
      mem_terms_iff_exists_a.mpr ⟨n, hn, by omega, han⟩
    have hrew : 2 ^ e * u = 2 ^ (e - k) * (2 ^ k * u) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hrew] at hmem
    have hdrop : 2 ^ k * u ∈ terms (n - 3) :=
      drop_twos (n - 3) (2 ^ k * u) (e - k) (Nat.mul_pos (by positivity) hu) hmem
    obtain ⟨m, hm1, hmn, ham⟩ := mem_terms_iff_exists_a.mp hdrop
    have hne : m ≠ n := by
      intro heq; subst heq
      have hpow : 2 ^ k < 2 ^ e := Nat.pow_lt_pow_right (by decide) hke
      have hmul : 2 ^ k * u < 2 ^ e * u := Nat.mul_lt_mul_of_pos_right hpow hu
      omega
    exact ⟨m, hm1, by omega, ham⟩
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [a_one] at han
      have h2 : 2 ≤ 2 ^ e := by
        have h1 : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using h1
      have hmul : 2 * 1 ≤ 2 ^ e * u := Nat.mul_le_mul h2 hu
      omega
    · rw [a_two] at han
      have he1 : e = 1 := by
        by_contra hne
        have hge2 : 2 ≤ e := by omega
        have h4 : 4 ≤ 2 ^ e := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge2
          simpa using this
        have hmul : 4 * 1 ≤ 2 ^ e * u := Nat.mul_le_mul h4 hu
        omega
      subst he1
      have hk0 : k = 0 := by omega
      have hu1 : u = 1 := by omega
      subst hk0; subst hu1
      exact ⟨1, le_rfl, by decide, by rw [a_one]; decide⟩
    · rw [a_three] at han
      have h2 : 2 ∣ 2 ^ e * u := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u
      rw [← han] at h2
      omega

private lemma downward_closed_eq_range (T : Finset ℕ) (hdown : ∀ x ∈ T, ∀ y : ℕ, y < x → y ∈ T) :
    T = Finset.range T.card := by
  by_contra hne
  have hsub : T ⊆ Finset.range T.card := by
    intro x hx
    rw [Finset.mem_range]
    have hrx : Finset.range (x + 1) ⊆ T := by
      intro y hy
      have hlt : y < x + 1 := Finset.mem_range.mp hy
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
      · exact hdown x hx y hlt'
      · exact hx
    have hcard := Finset.card_le_card hrx
    rw [Finset.card_range] at hcard
    omega
  have heq : T = Finset.range T.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])
  exact hne heq

private lemma two_mul_sum_range_add (m : ℕ) :
    2 * (∑ k ∈ Finset.range m, k) + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega

private lemma cauchy_schwarz_nat (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, (f x) ^ 2 := by
  have h : (∑ x ∈ S, (1 : ℕ) * f x) ^ 2 ≤ (∑ _x ∈ S, (1 : ℕ) ^ 2) * ∑ x ∈ S, (f x) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f
  simpa using h

end Helpers

/-- **Theorem 1 (Unique Earlier Half for Every Even Term)**:
For every `n ≥ 1`, if `2 ∣ a n`, then there exists a unique `m` with `1 ≤ m < n` and `2 * a m = a n`. -/
theorem unconditional_even_term_has_unique_half_earlier {n : ℕ} (hn : 1 ≤ n) (heven : 2 ∣ a n) :
    ∃! m : ℕ, 1 ≤ m ∧ m < n ∧ 2 * a m = a n := by
  have hpos : 0 < a n := a_pos hn
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
  let u := (a n).divMaxPow 2
  let e := padicValNat 2 (a n)
  have hu_odd : Odd u := divMaxPow_odd hpos
  have he_pos : 1 ≤ e := padicValNat_pos_of_two_dvd hpos heven
  obtain ⟨m, hm1, hmn, ham⟩ :=
    drop_twos_before (n := n) (e := e) (k := e - 1) (u := u) hn hu_odd.pos (by omega) hspec.symm
  have h2am : 2 * a m = a n := by
    rw [ham, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he_pos, hspec]
  refine ⟨m, ⟨hm1, hmn, h2am⟩, ?_⟩
  intro m' ⟨hm'1, _, h2am'⟩
  have heq : a m' = a m := by omega
  exact injection m' m hm'1 hm1 heq

/-- **Theorem 2a (Strict Monotonicity of 2-Adic Valuation Along Every Dyadic Ray)**:
If `1 ≤ m < n` and `(a m).divMaxPow 2 = (a n).divMaxPow 2`, then
`padicValNat 2 (a m) < padicValNat 2 (a n)` and `2 * a m ≤ a n`. -/
theorem unconditional_ray_valuation_strictly_increasing {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hsame : (a m).divMaxPow 2 = (a n).divMaxPow 2) :
    padicValNat 2 (a m) < padicValNat 2 (a n) ∧ 2 * a m ≤ a n := by
  have hm_pos : 0 < a m := a_pos hm
  have hn_pos : 0 < a n := a_pos (by omega)
  let u := (a m).divMaxPow 2
  have hu_odd : Odd u := divMaxPow_odd hm_pos
  have hsm : 2 ^ padicValNat 2 (a m) * u = a m := Nat.pow_padicValNat_mul_divMaxPow 2 (a m)
  have hsn : 2 ^ padicValNat 2 (a n) * u = a n := by
    have h := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    rwa [← hsame] at h
  have hlt : padicValNat 2 (a m) < padicValNat 2 (a n) := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have ha_eq : a m = a n := by rw [← hsm, ← hsn, heq]
      have := injection m n hm (by omega) ha_eq
      omega
    · obtain ⟨i, hi1, him, hai⟩ := drop_twos_before hm hu_odd.pos hgt hsm.symm
      rw [hsn] at hai
      have := injection i n hi1 (by omega) hai
      omega
  refine ⟨hlt, ?_⟩
  have hpow : 2 * 2 ^ padicValNat 2 (a m) ≤ 2 ^ padicValNat 2 (a n) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : 2 * 2 ^ padicValNat 2 (a m) * u ≤ 2 ^ padicValNat 2 (a n) * u :=
    Nat.mul_le_mul_right u hpow
  rw [mul_assoc, hsm, hsn] at hmul
  exact hmul

/-- **Theorem 2b (Exact Ray-Order Identity)**:
For every `n ≥ 1`, `padicValNat 2 (a n)` equals **exactly** the number of strictly earlier
indices `i ∈ [1, n)` having the same odd part as `a n`. -/
theorem unconditional_exact_valuation_eq_earlier_ray_count {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 2 (a n) =
      ((Finset.Ico 1 n).filter (fun i => (a i).divMaxPow 2 = (a n).divMaxPow 2)).card := by
  let u := (a n).divMaxPow 2
  let e := padicValNat 2 (a n)
  let S := (Finset.Ico 1 n).filter (fun i => (a i).divMaxPow 2 = u)
  have hu_odd : Odd u := divMaxPow_odd (a_pos hn)
  have hsn : 2 ^ e * u = a n := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
  let f : ℕ → ℕ := fun i => padicValNat 2 (a i)
  have hbij : S.image f = Finset.range e := by
    ext k
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, f]
    constructor
    · rintro ⟨i, ⟨⟨hi1, hin⟩, hdm⟩, rfl⟩
      exact (unconditional_ray_valuation_strictly_increasing hi1 hin hdm).1
    · intro hk
      obtain ⟨i, hi1, hin, hai⟩ := drop_twos_before hn hu_odd.pos hk hsn.symm
      refine ⟨i, ⟨⟨hi1, hin⟩, ?_⟩, ?_⟩
      · rw [hai]; exact odd_divMaxPow_pow k u hu_odd
      · rw [hai]; exact padicValNat_two_pow_mul_odd k u hu_odd
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨hiI, hdm_i⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    obtain ⟨hjI, hdm_j⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hiI).1
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
    have hsi := Nat.pow_padicValNat_mul_divMaxPow 2 (a i)
    have hsj := Nat.pow_padicValNat_mul_divMaxPow 2 (a j)
    have ha_eq : a i = a j := by
      rw [← hsi, ← hsj, hdm_i, hdm_j]
      change 2 ^ f i * u = 2 ^ f j * u
      rw [hij]
    exact injection i j hi1 hj1 ha_eq
  have hcard : S.card = (Finset.range e).card := by
    rw [← hbij, Finset.card_image_of_injOn hinj]
  rw [Finset.card_range] at hcard
  exact hcard.symm

/-- **Theorem 2c (Exact Doubling Law Along Every Dyadic Ray)**:
For every `1 ≤ m < n` with `(a m).divMaxPow 2 = (a n).divMaxPow 2`,
`a n = 2 ^ k * a m` where `k = |{i ∈ [m, n) : (a i).divMaxPow 2 = (a m).divMaxPow 2}|`. -/
theorem unconditional_ray_exact_doubling_law {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hsame : (a m).divMaxPow 2 = (a n).divMaxPow 2) :
    let k := ((Finset.Ico m n).filter (fun i => (a i).divMaxPow 2 = (a m).divMaxPow 2)).card
    a n = 2 ^ k * a m := by
  intro k
  let u := (a m).divMaxPow 2
  have hvm := unconditional_exact_valuation_eq_earlier_ray_count hm
  have hvn := unconditional_exact_valuation_eq_earlier_ray_count (n := n) (by omega)
  have hsplit : (Finset.Ico 1 n).filter (fun i => (a i).divMaxPow 2 = u) =
      (Finset.Ico 1 m).filter (fun i => (a i).divMaxPow 2 = u) ∪
      (Finset.Ico m n).filter (fun i => (a i).divMaxPow 2 = u) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨hi1, hin⟩, hdm⟩
      by_cases him : i < m
      · exact Or.inl ⟨⟨hi1, him⟩, hdm⟩
      · exact Or.inr ⟨⟨by omega, hin⟩, hdm⟩
    · rintro (⟨⟨hi1, him⟩, hdm⟩ | ⟨⟨hmi, hin⟩, hdm⟩)
      · exact ⟨⟨hi1, by omega⟩, hdm⟩
      · exact ⟨⟨by omega, hin⟩, hdm⟩
  have hdisj : Disjoint ((Finset.Ico 1 m).filter (fun i => (a i).divMaxPow 2 = u))
      ((Finset.Ico m n).filter (fun i => (a i).divMaxPow 2 = u)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi2).1).1
    omega
  have hcard : padicValNat 2 (a n) = padicValNat 2 (a m) + k := by
    rw [hvn, ← hsame]
    change ((Finset.Ico 1 n).filter (fun i => (a i).divMaxPow 2 = u)).card = _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ← hvm]
  have hsm := Nat.pow_padicValNat_mul_divMaxPow 2 (a m)
  have hsn := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
  rw [← hsame, hcard, pow_add] at hsn
  calc a n = 2 ^ padicValNat 2 (a m) * 2 ^ k * (a m).divMaxPow 2 := hsn.symm
    _ = 2 ^ k * (2 ^ padicValNat 2 (a m) * (a m).divMaxPow 2) := by ring
    _ = 2 ^ k * a m := by rw [hsm]

/-- **Theorem 3a (Exact Single-Ray Valuation Sum Identity)**:
For every `N` and `u`, `2 * (∑ n ∈ Ray N u, padicValNat 2 (a n)) + (Ray N u).card = (Ray N u).card ^ 2`. -/
theorem unconditional_single_ray_valuation_sum (N u : ℕ) :
    2 * (∑ n ∈ Ray N u, padicValNat 2 (a n)) + (Ray N u).card = (Ray N u).card ^ 2 := by
  let f : ℕ → ℕ := fun n => padicValNat 2 (a n)
  have hinj : Set.InjOn f (Ray N u : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨hiI, hdm_i⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjI, hdm_j⟩ := Finset.mem_filter.mp hj
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiI).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjI).1
    have hsi := Nat.pow_padicValNat_mul_divMaxPow 2 (a i)
    have hsj := Nat.pow_padicValNat_mul_divMaxPow 2 (a j)
    have ha_eq : a i = a j := by
      rw [← hsi, ← hsj, hdm_i, hdm_j]
      change 2 ^ f i * u = 2 ^ f j * u
      rw [hij]
    exact injection i j hi1 hj1 ha_eq
  let T := (Ray N u).image f
  have hT_card : T.card = (Ray N u).card := Finset.card_image_of_injOn hinj
  have hdown : ∀ x ∈ T, ∀ y : ℕ, y < x → y ∈ T := by
    intro x hx y hy
    obtain ⟨n, hnR, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnI, hdm⟩ := Finset.mem_filter.mp hnR
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2
    have hu_odd : Odd u := hdm ▸ divMaxPow_odd (a_pos hn1)
    have hsn : 2 ^ f n * u = a n := by
      have h := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
      rwa [hdm] at h
    obtain ⟨m, hm1, hmn, ham⟩ := drop_twos_before hn1 hu_odd.pos hy hsn.symm
    refine Finset.mem_image.mpr ⟨m, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ?_⟩
      rw [ham]; exact odd_divMaxPow_pow y u hu_odd
    · dsimp [f]; rw [ham]; exact padicValNat_two_pow_mul_odd y u hu_odd
  have hT_eq : T = Finset.range (Ray N u).card := by
    rw [← hT_card]
    exact downward_closed_eq_range T hdown
  have hsum : ∑ n ∈ Ray N u, f n = ∑ k ∈ Finset.range (Ray N u).card, k := by
    rw [← hT_eq, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  change 2 * (∑ n ∈ Ray N u, f n) + (Ray N u).card = (Ray N u).card ^ 2
  rw [hsum]
  exact two_mul_sum_range_add (Ray N u).card

/-- **Theorem 3b (Exact Zero-Error Global 2-Adic Valuation Energy Identity)**:
For EVERY `N : ℕ`,
`2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N = ∑ u ∈ OddParts N, (Ray N u).card ^ 2`. -/
theorem unconditional_valuation_energy_identity (N : ℕ) :
    2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N =
      ∑ u ∈ OddParts N, (Ray N u).card ^ 2 := by
  have hfiber_sum : ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n) =
      ∑ u ∈ OddParts N, ∑ n ∈ Ray N u, padicValNat 2 (a n) := by
    have h := (Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := OddParts N)
      (g := fun n => (a n).divMaxPow 2) (f := fun n => padicValNat 2 (a n))
      (fun n hn => Finset.mem_image_of_mem _ hn)).symm
    exact h
  have hfiber_card : N = ∑ u ∈ OddParts N, (Ray N u).card := by
    have h := (Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := OddParts N)
      (g := fun n => (a n).divMaxPow 2) (f := fun _ => (1 : ℕ))
      (fun n hn => Finset.mem_image_of_mem _ hn)).symm
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h
    exact h
  calc 2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N
      = 2 * (∑ u ∈ OddParts N, ∑ n ∈ Ray N u, padicValNat 2 (a n)) +
          ∑ u ∈ OddParts N, (Ray N u).card := by rw [hfiber_sum, ← hfiber_card]
    _ = ∑ u ∈ OddParts N, (2 * (∑ n ∈ Ray N u, padicValNat 2 (a n)) + (Ray N u).card) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ u ∈ OddParts N, (Ray N u).card ^ 2 :=
          Finset.sum_congr rfl fun u _ => unconditional_single_ray_valuation_sum N u

/-- **Theorem 3c (Exact Zero-Error Per-Class 2-Adic Valuation Energy Identity)**:
For EVERY `N, r : ℕ`,
`2 * (∑ n ∈ IdxClass N r, padicValNat 2 (a n)) + (IdxClass N r).card = ∑ u ∈ OddPartsClass N r, (Ray N u).card ^ 2`. -/
theorem unconditional_class_valuation_energy_identity (N r : ℕ) :
    2 * (∑ n ∈ IdxClass N r, padicValNat 2 (a n)) + (IdxClass N r).card =
      ∑ u ∈ OddPartsClass N r, (Ray N u).card ^ 2 := by
  have hray_eq : ∀ u ∈ OddPartsClass N r,
      (IdxClass N r).filter (fun n => (a n).divMaxPow 2 = u) = Ray N u := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    have hm_mod : (a m).divMaxPow 2 % 4 = r := (Finset.mem_filter.mp hm).2
    ext n
    simp only [IdxClass, Ray, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnI, _⟩, hdm⟩; exact ⟨hnI, hdm⟩
    · rintro ⟨hnI, hdm⟩; exact ⟨⟨hnI, by rwa [hdm]⟩, hdm⟩
  have hfiber_sum : ∑ n ∈ IdxClass N r, padicValNat 2 (a n) =
      ∑ u ∈ OddPartsClass N r, ∑ n ∈ Ray N u, padicValNat 2 (a n) := by
    have h := (Finset.sum_fiberwise_of_maps_to (s := IdxClass N r) (t := OddPartsClass N r)
      (g := fun n => (a n).divMaxPow 2) (f := fun n => padicValNat 2 (a n))
      (fun n hn => Finset.mem_image_of_mem _ hn)).symm
    rw [h]
    exact Finset.sum_congr rfl fun u hu => by rw [hray_eq u hu]
  have hfiber_card : (IdxClass N r).card = ∑ u ∈ OddPartsClass N r, (Ray N u).card := by
    have h := (Finset.sum_fiberwise_of_maps_to (s := IdxClass N r) (t := OddPartsClass N r)
      (g := fun n => (a n).divMaxPow 2) (f := fun _ => (1 : ℕ))
      (fun n hn => Finset.mem_image_of_mem _ hn)).symm
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [h]
    exact Finset.sum_congr rfl fun u hu => by rw [hray_eq u hu]
  rw [hfiber_sum, hfiber_card, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact unconditional_single_ray_valuation_sum N u

/-- **Theorem 4a (Zero-Log Global Cauchy-Schwarz Odd-Part Lower Bound from Valuation Sum)**:
For EVERY `N : ℕ`,
`N ^ 2 ≤ (OddParts N).card * (2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N)`. -/
theorem unconditional_cauchy_schwarz_oddparts_from_valuation (N : ℕ) :
    N ^ 2 ≤ (OddParts N).card * (2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N) := by
  have hcs := cauchy_schwarz_nat (OddParts N) (fun u => (Ray N u).card)
  have hfiber_card : ∑ u ∈ OddParts N, (Ray N u).card = N := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := OddParts N)
      (g := fun n => (a n).divMaxPow 2) (f := fun _ => (1 : ℕ))
      (fun n hn => Finset.mem_image_of_mem _ hn)
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h
    exact h
  rw [hfiber_card, ← unconditional_valuation_energy_identity N] at hcs
  exact hcs

/-- **Theorem 4b (Zero-Log Per-Class Cauchy-Schwarz Odd-Part Lower Bound from Valuation Sum)**:
For EVERY `N, r : ℕ`,
`(IdxClass N r).card ^ 2 ≤ (OddPartsClass N r).card * (2 * (∑ n ∈ IdxClass N r, padicValNat 2 (a n)) + (IdxClass N r).card)`. -/
theorem unconditional_cauchy_schwarz_class_oddparts_from_valuation (N r : ℕ) :
    (IdxClass N r).card ^ 2 ≤
      (OddPartsClass N r).card *
        (2 * (∑ n ∈ IdxClass N r, padicValNat 2 (a n)) + (IdxClass N r).card) := by
  have hcs := cauchy_schwarz_nat (OddPartsClass N r) (fun u => (Ray N u).card)
  have hray_eq : ∀ u ∈ OddPartsClass N r,
      (IdxClass N r).filter (fun n => (a n).divMaxPow 2 = u) = Ray N u := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    have hm_mod : (a m).divMaxPow 2 % 4 = r := (Finset.mem_filter.mp hm).2
    ext n
    simp only [IdxClass, Ray, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnI, _⟩, hdm⟩; exact ⟨hnI, hdm⟩
    · rintro ⟨hnI, hdm⟩; exact ⟨⟨hnI, by rwa [hdm]⟩, hdm⟩
  have hfiber_card : ∑ u ∈ OddPartsClass N r, (Ray N u).card = (IdxClass N r).card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := IdxClass N r) (t := OddPartsClass N r)
      (g := fun n => (a n).divMaxPow 2) (f := fun _ => (1 : ℕ))
      (fun n hn => Finset.mem_image_of_mem _ hn)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun u hu => by rw [hray_eq u hu]
  rw [hfiber_card, ← unconditional_class_valuation_energy_identity N r] at hcs
  exact hcs

/-- **Theorem 4c (Linear Distinct Odd Parts from Bounded Average 2-Adic Valuation, Zero Logs)**:
If `∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n) ≤ C * N`, then `N ≤ (2 * C + 1) * (OddParts N).card`. -/
theorem unconditional_linear_oddparts_of_bounded_avg_valuation {N C : ℕ}
    (havg : ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n) ≤ C * N) :
    N ≤ (2 * C + 1) * (OddParts N).card := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hcs := unconditional_cauchy_schwarz_oddparts_from_valuation N
    have hbound : 2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N ≤ (2 * C + 1) * N := by
      have hmul : 2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) ≤ 2 * (C * N) :=
        Nat.mul_le_mul_left 2 havg
      linarith
    have hle : N * N ≤ ((2 * C + 1) * (OddParts N).card) * N := by
      calc N * N = N ^ 2 := (sq N).symm
        _ ≤ (OddParts N).card * (2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N) := hcs
        _ ≤ (OddParts N).card * ((2 * C + 1) * N) := Nat.mul_le_mul_left _ hbound
        _ = ((2 * C + 1) * (OddParts N).card) * N := by ring
    exact Nat.le_of_mul_le_mul_right hle (Nat.pos_of_ne_zero hN)

/-- **Theorem 5a (Unconditional Product Lower Bound via Valuation Sum)**:
`2 ^ (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) ≤ ∏ n ∈ Finset.Icc 1 N, a n`. -/
theorem unconditional_product_ge_two_pow_valuation_sum (N : ℕ) :
    2 ^ (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) ≤ ∏ n ∈ Finset.Icc 1 N, a n := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hpos : 0 < a n := a_pos hn1
  have hodd_pos : 1 ≤ (a n).divMaxPow 2 := (divMaxPow_odd hpos).pos
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
  calc 2 ^ padicValNat 2 (a n) = 2 ^ padicValNat 2 (a n) * 1 := (mul_one _).symm
    _ ≤ 2 ^ padicValNat 2 (a n) * (a n).divMaxPow 2 := Nat.mul_le_mul_left _ hodd_pos
    _ = a n := hspec

/-- **Theorem 5b (Even-Term Count Bounded by Total 2-Adic Valuation)**:
`((Finset.Icc 1 N).filter (fun n => 2 ∣ a n)).card ≤ ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)`. -/
theorem unconditional_even_count_le_valuation_sum (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => 2 ∣ a n)).card ≤
      ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n) := by
  have hle_filter : ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => 2 ∣ a n), (1 : ℕ) ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => 2 ∣ a n), padicValNat 2 (a n) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hnI, heven⟩ := Finset.mem_filter.mp hn
    have hpos : 0 < a n := a_pos (Finset.mem_Icc.mp hnI).1
    exact padicValNat_pos_of_two_dvd hpos heven
  have hsub : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => 2 ∣ a n), padicValNat 2 (a n) ≤
      ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle_filter
  exact hle_filter.trans hsub

end OMA.Odd266.UnconditionalValuationEnergyIdentity
