import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Infinitude and Quantitative `Ω(N / (log N * (log log N)^2))` Bounds for Odd Terms `≡ 3 (mod 4)`

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only) four sharp quantitative and qualitative theorems on the odd integers congruent to `3 (mod 4)`
that occur in OEIS A266191:

1. **Unconditional Class-3 Dichotomy (`unconditional_class3_odd_count_or_large_jump`)**:
   For every `N ≥ 4`, letting `m := Nat.log 2 N + 2` and `ℓ := Nat.log 2 m + 1`, EITHER
   some odd term `≡ 3 (mod 4)` strictly larger than `N` already occurs in `a 1, ..., a N`
   (`N < maxOdd3 N`), OR the number of **distinct** odd parts `(S3 N).card` (and actual distinct
   odd terms `U3 N`) congruent to `3 (mod 4)` satisfies the near-linear lower bound
   `2 * ((N - 1) / 3) ≤ (S3 N).card * (1200000 * m * ℓ ^ 2)`.

2. **Unconditional Explicit Closed-Form `Ω(N / (log N * (log log N)^2))` Lower Bound**
   (`unconditional_class3_max_odd_explicit_lower`):
   Eliminating the nested `tBound` expression from `R2.max_odd_three_mod_four_lower`, for every
   `N ≥ 4`:
   `2 * ((N - 1) / 3) ≤ (maxOdd3 N + 1) * (1200000 * m * ℓ ^ 2)`.

3. **Unconditional Unboundedness of Actual Odd Terms `≡ 3 (mod 4)`**
   (`unconditional_unbounded_odd_three_mod_four`):
   For every `B : ℕ`, there exists `n ≥ 1` with `Odd (a n) ∧ a n % 4 = 3 ∧ B < a n`.

4. **Unconditional Infinitude of Distinct Actual Odd Terms `≡ 3 (mod 4)`**
   (`unconditional_infinitely_many_distinct_odd_three_mod_four`):
   For every `K : ℕ`, there exists `N : ℕ` such that at least `K` distinct odd integers
   `≡ 3 (mod 4)` occur in `terms N`.
-/

namespace OMA.Odd266.UnconditionalClass3Infinitude

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Explicit `O(log d * log log d)` base-4 subset-sum length matching `R2.lean`'s `tBound`. -/
def tb (d : ℕ) : ℕ :=
  let L := Nat.log 4 d + 2
  L * (70 * (Nat.log 2 L + 1) + 420)

/-- Distinct odd parts `≡ 3 (mod 4)` appearing among `a 1, ..., a N`. -/
noncomputable def S3 (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)).filter (fun u => u % 4 = 3)

/-- Maximum odd part `≡ 3 (mod 4)` appearing among `a 1, ..., a N`. -/
noncomputable def maxOdd3 (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3)).sup (fun n => (a n).divMaxPow 2)

/-- Number of distinct actual odd terms `≡ 3 (mod 4)` in `terms N`. -/
noncomputable def U3 (N : ℕ) : ℕ :=
  ((terms N).toFinset.filter (fun u => u % 4 = 3)).card

/-- Explicit closed-form `O(log N * (log log N)^2)` denominator factor. -/
def polyLogFactor (N : ℕ) : ℕ :=
  let m := Nat.log 2 N + 2
  let ℓ := Nat.log 2 m + 1
  1200000 * m * ℓ ^ 2

section Helpers

private lemma tb_mono : Monotone tb := by
  intro x y hxy
  dsimp only [tb]
  have hL : Nat.log 4 x + 2 ≤ Nat.log 4 y + 2 :=
    Nat.add_le_add_right (Nat.log_mono_right hxy) 2
  have hlog2 : Nat.log 2 (Nat.log 4 x + 2) ≤ Nat.log 2 (Nat.log 4 y + 2) :=
    Nat.log_mono_right hL
  exact Nat.mul_le_mul hL (by omega)

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma divMaxPow_le (x : ℕ) : x.divMaxPow 2 ≤ x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
    have hpow : 1 ≤ 2 ^ padicValNat 2 x := Nat.one_le_two_pow
    have hmul : x.divMaxPow 2 ≤ 2 ^ padicValNat 2 x * x.divMaxPow 2 :=
      Nat.le_mul_of_pos_left _ hpow
    omega

private lemma divMaxPow_odd {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

private lemma divMaxPow_a_mod_four {n : ℕ} (hn : 2 ≤ n) :
    (a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3 := by
  have hpos := a_pos (n := n) (by omega)
  obtain ⟨e, he⟩ := eq_pow_two_mul_oddPart hpos
  have ho := oddPart_odd hpos
  have hdm := (congrArg (fun z : ℕ => z.divMaxPow 2) he).trans (odd_divMaxPow_pow e _ ho)
  rw [hdm]
  exact oddPart_a_mod_four hn

private lemma step_upper_divMaxPow {n : ℕ} (hn : 4 ≤ n) :
    a n ≤ 16 * n ^ 2 * 4 ^ tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) := by
  have hst := step_upper_of_subset_sum (n := n) hn
  have hpos1 := a_pos (n := n - 2) (by omega)
  have hpos2 := a_pos (n := n - 1) (by omega)
  obtain ⟨e1, he1⟩ := eq_pow_two_mul_oddPart hpos1
  obtain ⟨e2, he2⟩ := eq_pow_two_mul_oddPart hpos2
  have ho1 := oddPart_odd hpos1
  have ho2 := oddPart_odd hpos2
  have hdm1 := (congrArg (fun z : ℕ => z.divMaxPow 2) he1).trans (odd_divMaxPow_pow e1 _ ho1)
  have hdm2 := (congrArg (fun z : ℕ => z.divMaxPow 2) he2).trans (odd_divMaxPow_pow e2 _ ho2)
  rw [hdm1, hdm2]
  exact hst

private lemma nested_tb_le_polyLogFactor {N : ℕ} (hN : 4 ≤ N) :
    2 * Nat.log 2 N + 2 * tb (16 * N ^ 3 * 4 ^ tb (N ^ 2)) + 6 ≤ polyLogFactor N := by
  let m := Nat.log 2 N + 2
  let ℓ := Nat.log 2 m + 1
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have hℓ1 : 1 ≤ ℓ := by dsimp only [ℓ]; omega
  have hN_lt : N < 2 ^ (m - 1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have heq : m - 1 = Nat.log 2 N + 1 := by dsimp only [m]; omega
    rwa [heq]
  have hL1 : Nat.log 4 (N ^ 2) + 2 ≤ m := by
    have hsq : N ^ 2 < 4 ^ (m - 1) := by
      calc N ^ 2 < (2 ^ (m - 1)) ^ 2 := Nat.pow_lt_pow_left hN_lt (by decide)
        _ = (2 ^ 2) ^ (m - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = 4 ^ (m - 1) := by norm_num
    have hlog := Nat.log_lt_of_lt_pow (by positivity : N ^ 2 ≠ 0) hsq
    omega
  have hT1 : tb (N ^ 2) ≤ 490 * m * ℓ := by
    dsimp only [tb]
    have hlogL1 : Nat.log 2 (Nat.log 4 (N ^ 2) + 2) + 1 ≤ ℓ := by
      dsimp only [ℓ]
      exact Nat.add_le_add_right (Nat.log_mono_right hL1) 1
    have hfac : 70 * (Nat.log 2 (Nat.log 4 (N ^ 2) + 2) + 1) + 420 ≤ 490 * ℓ := by omega
    calc (Nat.log 4 (N ^ 2) + 2) * (70 * (Nat.log 2 (Nat.log 4 (N ^ 2) + 2) + 1) + 420)
        ≤ m * (490 * ℓ) := Nat.mul_le_mul hL1 hfac
      _ = 490 * m * ℓ := by ring
  let T1 := tb (N ^ 2)
  let L3 := Nat.log 4 (16 * N ^ 3 * 4 ^ T1) + 2
  have hL3 : L3 ≤ 495 * m * ℓ := by
    have hcube : 16 * N ^ 3 * 4 ^ T1 < 4 ^ (T1 + 2 * m + 2) := by
      have hN3 : N ^ 3 < 4 ^ (2 * m) := by
        have h1 : N ^ 3 < (2 ^ (m - 1)) ^ 3 := Nat.pow_lt_pow_left hN_lt (by decide)
        have h2 : (2 ^ (m - 1)) ^ 3 ≤ 4 ^ (2 * m) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le h1 h2
      have hmul : 16 * N ^ 3 * 4 ^ T1 < 16 * 4 ^ (2 * m) * 4 ^ T1 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hN3 (by decide)) (by positivity)
      have hpow : 16 * 4 ^ (2 * m) * 4 ^ T1 = 4 ^ (T1 + 2 * m + 2) := by
        rw [show (16 : ℕ) = 4 ^ 2 by decide, ← pow_add, ← pow_add]
        congr 1; ring
      omega
    have hlog3 := Nat.log_lt_of_lt_pow (by positivity : 16 * N ^ 3 * 4 ^ T1 ≠ 0) hcube
    have hL3_le : L3 ≤ T1 + 2 * m + 3 := by dsimp only [L3]; omega
    have h5m : 2 * m + 3 ≤ 5 * m * ℓ := by nlinarith
    have hadd : 490 * m * ℓ + 5 * m * ℓ = 495 * m * ℓ := by ring
    change L3 ≤ 495 * m * ℓ
    linarith
  have hlogL3 : Nat.log 2 L3 + 1 ≤ 11 * ℓ := by
    have hm_lt : m < 2 ^ ℓ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have hℓ_lt : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
    have hL3_lt : L3 < 2 ^ (2 * ℓ + 9) := by
      have h1 : 495 * m * ℓ < 512 * 2 ^ ℓ * 2 ^ ℓ := by
        have hmℓ : m * ℓ < 2 ^ ℓ * 2 ^ ℓ := Nat.mul_lt_mul'' hm_lt hℓ_lt
        have : 495 * (m * ℓ) < 512 * (2 ^ ℓ * 2 ^ ℓ) := by
          calc 495 * (m * ℓ) ≤ 495 * (2 ^ ℓ * 2 ^ ℓ) := Nat.mul_le_mul_left 495 hmℓ.le
            _ < 512 * (2 ^ ℓ * 2 ^ ℓ) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
        linarith
      have h2 : 512 * 2 ^ ℓ * 2 ^ ℓ = 2 ^ (2 * ℓ + 9) := by
        rw [show (512 : ℕ) = 2 ^ 9 by decide, ← pow_add, ← pow_add]
        congr 1; ring
      omega
    have hL3_pos : L3 ≠ 0 := by dsimp only [L3]; omega
    have := Nat.log_lt_of_lt_pow hL3_pos hL3_lt
    omega
  have hT3 : tb (16 * N ^ 3 * 4 ^ T1) ≤ 589050 * m * ℓ ^ 2 := by
    dsimp only [tb]
    change L3 * (70 * (Nat.log 2 L3 + 1) + 420) ≤ 589050 * m * ℓ ^ 2
    have hfac : 70 * (Nat.log 2 L3 + 1) + 420 ≤ 1190 * ℓ := by omega
    calc L3 * (70 * (Nat.log 2 L3 + 1) + 420)
        ≤ (495 * m * ℓ) * (1190 * ℓ) := Nat.mul_le_mul hL3 hfac
      _ = 589050 * m * ℓ ^ 2 := by ring
  dsimp only [polyLogFactor]
  change 2 * Nat.log 2 N + 2 * tb (16 * N ^ 3 * 4 ^ T1) + 6 ≤ 1200000 * m * ℓ ^ 2
  have h2m6 : 2 * Nat.log 2 N + 6 ≤ 5 * m * ℓ ^ 2 := by
    have h1 : 2 * Nat.log 2 N + 6 ≤ 5 * m := by dsimp only [m]; omega
    have h2 : 1 ≤ ℓ ^ 2 := by nlinarith
    nlinarith
  have hsum_le : 5 * m * ℓ ^ 2 + 2 * (589050 * m * ℓ ^ 2) ≤ 1200000 * m * ℓ ^ 2 := by
    have h1 : 5 * m * ℓ ^ 2 + 2 * (589050 * m * ℓ ^ 2) = 1178105 * (m * ℓ ^ 2) := by ring
    have h2 : 1200000 * m * ℓ ^ 2 = 1200000 * (m * ℓ ^ 2) := by ring
    omega
  linarith

private lemma card_idx3_ge (N : ℕ) :
    2 * ((N - 1) / 3) ≤ ((Finset.Icc 3 N).filter (fun n => n % 3 ≠ 2)).card := by
  let k := (N - 1) / 3
  let A := (Finset.range k).image (fun j => 3 * j + 3)
  let B := (Finset.range k).image (fun j => 3 * j + 4)
  have hA : A.card = k := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
  have hB : B.card = k := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j2, _, heq⟩ := Finset.mem_image.mp hxB
    omega
  have hsub : A ∪ B ⊆ (Finset.Icc 3 N).filter (fun n => n % 3 ≠ 2) := by
    intro n hn
    rcases Finset.mem_union.mp hn with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hc
  omega

private lemma card_S3_le_U3 (N : ℕ) : (S3 N).card ≤ U3 N := by
  have hsub : S3 N ⊆ (terms N).toFinset.filter (fun u => u % 4 = 3) := by
    intro u hu
    obtain ⟨huI, hu3⟩ := Finset.mem_filter.mp hu
    obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp huI
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    have hmem : a n ∈ terms N := mem_terms_iff_exists_a.mpr ⟨n, hn1, by omega, rfl⟩
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    rw [← hspec] at hmem
    have hpos_u : 0 < (a n).divMaxPow 2 := (divMaxPow_odd (a_pos hn1)).pos
    have hdown := drop_twos N ((a n).divMaxPow 2) (padicValNat 2 (a n)) hpos_u hmem
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hdown, hu3⟩
  exact Finset.card_le_card hsub

end Helpers

/-- **Unconditional Class-3 Dichotomy**:
for every `N ≥ 4`, EITHER some odd part `≡ 3 (mod 4)` strictly larger than `N` already occurs
in `a 1, ..., a N` (`N < maxOdd3 N`), OR the count of distinct odd parts `(S3 N).card` (and
actual distinct odd terms `U3 N`) satisfies `2 * ((N - 1) / 3) ≤ (S3 N).card * polyLogFactor N`. -/
theorem unconditional_class3_odd_count_or_large_jump {N : ℕ} (hN : 4 ≤ N) :
    N < maxOdd3 N ∨
      (2 * ((N - 1) / 3) ≤ (S3 N).card * polyLogFactor N ∧
       2 * ((N - 1) / 3) ≤ U3 N * polyLogFactor N) := by
  by_cases hbig : N < maxOdd3 N
  · exact Or.inl hbig
  · right
    have hmax_le : maxOdd3 N ≤ N := by omega
    let T1 := tb (N ^ 2)
    let M1 := 16 * N ^ 2 * 4 ^ T1
    let T3 := tb (16 * N ^ 3 * 4 ^ T1)
    let M3 := 16 * N ^ 2 * 4 ^ T3
    have hodd3_le : ∀ n : ℕ, 1 ≤ n → n ≤ N → (a n).divMaxPow 2 % 4 = 3 →
        (a n).divMaxPow 2 ≤ maxOdd3 N := by
      intro n hn1 hnN hm3
      exact Finset.le_sup (f := fun k => (a k).divMaxPow 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, hm3⟩)
    have hM1 : ∀ n : ℕ, 1 ≤ n → n ≤ N → n % 3 = 2 → a n ≤ M1 := by
      intro n hn1 hnN hm2
      by_cases hn4 : n < 4
      · have : n = 2 := by omega
        subst this
        rw [a_two]
        dsimp only [M1]
        have : 1 ≤ 4 ^ T1 := Nat.one_le_pow _ _ (by decide)
        nlinarith
      · have hst := step_upper_divMaxPow (n := n) (by omega)
        have ho1 : (a (n - 2)).divMaxPow 2 ≤ maxOdd3 N := hodd3_le (n - 2) (by omega) (by omega) (by
          rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
        have ho2 : (a (n - 1)).divMaxPow 2 ≤ maxOdd3 N := hodd3_le (n - 1) (by omega) (by omega) (by
          rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
        have hd_le : (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2 ≤ N ^ 2 := by
          calc (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2
              ≤ N * N := Nat.mul_le_mul (ho1.trans hmax_le) (ho2.trans hmax_le)
            _ = N ^ 2 := by ring
        have htb : tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) ≤ T1 := tb_mono hd_le
        calc a n ≤ 16 * n ^ 2 * 4 ^ tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) := hst
          _ ≤ 16 * N ^ 2 * 4 ^ T1 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnN 2))
                (Nat.pow_le_pow_right (by decide) htb)
    have hM3 : ∀ n : ℕ, 1 ≤ n → n ≤ N → n % 3 ≠ 2 → a n ≤ M3 := by
      intro n hn1 hnN hnm2
      by_cases hn4 : n < 4
      · have hcases : n = 1 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl
        · rw [a_one]; dsimp only [M3]
          have : 1 ≤ 4 ^ T3 := Nat.one_le_pow _ _ (by decide); nlinarith
        · rw [a_three]; dsimp only [M3]
          have : 1 ≤ 4 ^ T3 := Nat.one_le_pow _ _ (by decide); nlinarith
      · have hst := step_upper_divMaxPow (n := n) (by omega)
        have hd_le : (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2 ≤ 16 * N ^ 3 * 4 ^ T1 := by
          by_cases hm : (n - 2) % 3 = 2
          · have h1 : (a (n - 2)).divMaxPow 2 ≤ M1 :=
              (divMaxPow_le _).trans (hM1 (n - 2) (by omega) (by omega) hm)
            have h2 : (a (n - 1)).divMaxPow 2 ≤ N :=
              (hodd3_le (n - 1) (by omega) (by omega) (by
                rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])).trans hmax_le
            calc (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2
                ≤ M1 * N := Nat.mul_le_mul h1 h2
              _ = 16 * N ^ 3 * 4 ^ T1 := by dsimp only [M1]; ring
          · have hm' : (n - 1) % 3 = 2 := by omega
            have h1 : (a (n - 2)).divMaxPow 2 ≤ N :=
              (hodd3_le (n - 2) (by omega) (by omega) (by
                rw [divMaxPow_a_mod_four (by omega), if_neg hm])).trans hmax_le
            have h2 : (a (n - 1)).divMaxPow 2 ≤ M1 :=
              (divMaxPow_le _).trans (hM1 (n - 1) (by omega) (by omega) hm')
            calc (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2
                ≤ N * M1 := Nat.mul_le_mul h1 h2
              _ = 16 * N ^ 3 * 4 ^ T1 := by dsimp only [M1]; ring
        have htb : tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) ≤ T3 := tb_mono hd_le
        calc a n ≤ 16 * n ^ 2 * 4 ^ tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) := hst
          _ ≤ 16 * N ^ 2 * 4 ^ T3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnN 2))
                (Nat.pow_le_pow_right (by decide) htb)
    have hlogM3 : Nat.log 2 M3 + 1 ≤ polyLogFactor N := by
      have hN2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      have hM3_lt : M3 < 2 ^ (2 * Nat.log 2 N + 2 * T3 + 6) := by
        dsimp only [M3]
        have hsq : N ^ 2 < (2 ^ (Nat.log 2 N + 1)) ^ 2 := Nat.pow_lt_pow_left hN2 (by decide)
        have h4T : 4 ^ T3 = 2 ^ (2 * T3) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        calc 16 * N ^ 2 * 4 ^ T3
            < 16 * (2 ^ (Nat.log 2 N + 1)) ^ 2 * 2 ^ (2 * T3) := by
              rw [h4T]
              exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (by positivity)
          _ = 2 ^ (2 * Nat.log 2 N + 2 * T3 + 6) := by
              rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add, ← pow_add]
              congr 1; ring
      have hle_log : Nat.log 2 M3 < 2 * Nat.log 2 N + 2 * T3 + 6 :=
        Nat.log_lt_of_lt_pow (by
          dsimp only [M3]; have := Nat.one_le_pow T3 4 (by decide); nlinarith) hM3_lt
      have hfac : 2 * Nat.log 2 N + 2 * T3 + 6 ≤ polyLogFactor N := nested_tb_le_polyLogFactor hN
      omega
    let idx := (Finset.Icc 3 N).filter (fun n => n % 3 ≠ 2)
    let target := S3 N ×ˢ Finset.range (Nat.log 2 M3 + 1)
    have hcard_le : idx.card ≤ target.card := by
      let f : ℕ → ℕ × ℕ := fun n => ((a n).divMaxPow 2, padicValNat 2 (a n))
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro n hn
        have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        have hnI := Finset.mem_Icc.mp hn'.1
        have hnm2 : n % 3 ≠ 2 := hn'.2
        apply Finset.mem_coe.mpr
        simp only [target, Finset.mem_product, Finset.mem_range, f]
        have hmod3 : (a n).divMaxPow 2 % 4 = 3 := by
          rw [divMaxPow_a_mod_four (by omega), if_neg hnm2]
        have huS3 : (a n).divMaxPow 2 ∈ S3 N :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨by omega, hnI.2⟩, rfl⟩, hmod3⟩
        have hval_le : padicValNat 2 (a n) ≤ Nat.log 2 M3 := by
          have ha_le : a n ≤ M3 := hM3 n (by omega) hnI.2 hnm2
          have hpow_le : 2 ^ padicValNat 2 (a n) ≤ a n := by
            have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
            have hpos_u : 1 ≤ (a n).divMaxPow 2 := (divMaxPow_odd (a_pos (by omega))).pos
            have hmul : 2 ^ padicValNat 2 (a n) ≤ 2 ^ padicValNat 2 (a n) * (a n).divMaxPow 2 :=
              Nat.le_mul_of_pos_right _ hpos_u
            omega
          exact Nat.le_log_of_pow_le (by decide : 1 < 2) (hpow_le.trans ha_le)
        exact ⟨huS3, Nat.lt_succ_of_le hval_le⟩
      · intro n1 hn1 n2 hn2 heq
        have hn1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn1)).1
        have hn2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn2)).1
        have hpair : ((a n1).divMaxPow 2, padicValNat 2 (a n1)) =
            ((a n2).divMaxPow 2, padicValNat 2 (a n2)) := heq
        have hu_eq : (a n1).divMaxPow 2 = (a n2).divMaxPow 2 := (Prod.mk.inj hpair).1
        have hv_eq : padicValNat 2 (a n1) = padicValNat 2 (a n2) := (Prod.mk.inj hpair).2
        have ha_eq : a n1 = a n2 := by
          rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a n1),
            ← Nat.pow_padicValNat_mul_divMaxPow 2 (a n2), hu_eq, hv_eq]
        exact injection n1 n2 (by omega) (by omega) ha_eq
    have hS3_bound : 2 * ((N - 1) / 3) ≤ (S3 N).card * polyLogFactor N := by
      calc 2 * ((N - 1) / 3) ≤ idx.card := card_idx3_ge N
        _ ≤ target.card := hcard_le
        _ = (S3 N).card * (Nat.log 2 M3 + 1) := by simp [target, Finset.card_product]
        _ ≤ (S3 N).card * polyLogFactor N := Nat.mul_le_mul_left _ hlogM3
    exact ⟨hS3_bound, hS3_bound.trans (Nat.mul_le_mul_right _ (card_S3_le_U3 N))⟩

/-- **Unconditional Explicit Closed-Form `Ω(N / (log N * (log log N)^2))` Lower Bound** on
`maxOdd3 N` for every `N ≥ 4`. -/
theorem unconditional_class3_max_odd_explicit_lower {N : ℕ} (hN : 4 ≤ N) :
    2 * ((N - 1) / 3) ≤ (maxOdd3 N + 1) * polyLogFactor N := by
  rcases unconditional_class3_odd_count_or_large_jump hN with hbig | ⟨hcnt, _⟩
  · have hpos : 1 ≤ polyLogFactor N := by
      dsimp only [polyLogFactor]
      have : 1 ≤ Nat.log 2 N + 2 := by omega
      have : 1 ≤ (Nat.log 2 (Nat.log 2 N + 2) + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      nlinarith
    calc 2 * ((N - 1) / 3) ≤ N := by omega
      _ ≤ maxOdd3 N + 1 := by omega
      _ = (maxOdd3 N + 1) * 1 := (mul_one _).symm
      _ ≤ (maxOdd3 N + 1) * polyLogFactor N := Nat.mul_le_mul_left _ hpos
  · have hsub : S3 N ⊆ Finset.range (maxOdd3 N + 1) := by
      intro u hu
      obtain ⟨huI, hu3⟩ := Finset.mem_filter.mp hu
      obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp huI
      have hle : (a n).divMaxPow 2 ≤ maxOdd3 N :=
        Finset.le_sup (f := fun k => (a k).divMaxPow 2) (Finset.mem_filter.mpr ⟨hnI, hu3⟩)
      exact Finset.mem_range.mpr (by omega)
    have hcard : (S3 N).card ≤ maxOdd3 N + 1 := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    exact hcnt.trans (Nat.mul_le_mul_right _ hcard)

/-- **Unconditional Unboundedness of Actual Odd Terms `≡ 3 (mod 4)`**:
for every `B : ℕ`, there exists `n ≥ 1` such that `a n` is an odd integer `≡ 3 (mod 4)`
strictly larger than `B`. -/
theorem unconditional_unbounded_odd_three_mod_four (B : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ Odd (a n) ∧ a n % 4 = 3 ∧ B < a n := by
  let C := 3 * (B + 1) * 1200000
  let t := max 2 (125 * C + 1)
  let N := 2 ^ (4 * t)
  have ht2 : 2 ≤ t := le_max_left _ _
  have hN4 : 4 ≤ N := by
    have : 2 ≤ 4 * t := by omega
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (4 * t) := Nat.pow_le_pow_right (by decide) this
  have hlogN : Nat.log 2 N = 4 * t := Nat.log_pow (by decide : 1 < 2) (4 * t)
  have hpoly_le : polyLogFactor N ≤ 1200000 * (4 * t + 2) ^ 3 := by
    dsimp only [polyLogFactor]
    rw [hlogN]
    have hℓ_le : Nat.log 2 (4 * t + 2) + 1 ≤ 4 * t + 2 := by
      have h1 : Nat.log 2 (4 * t + 2) < 4 * t + 2 := Nat.log_lt_self 2 (by omega)
      omega
    have hsq : (Nat.log 2 (4 * t + 2) + 1) ^ 2 ≤ (4 * t + 2) ^ 2 := Nat.pow_le_pow_left hℓ_le 2
    have hmul : 1200000 * (4 * t + 2) * (Nat.log 2 (4 * t + 2) + 1) ^ 2 ≤
        1200000 * (4 * t + 2) * (4 * t + 2) ^ 2 := Nat.mul_le_mul_left _ hsq
    have hcube : 1200000 * (4 * t + 2) * (4 * t + 2) ^ 2 = 1200000 * (4 * t + 2) ^ 3 := by ring
    omega
  have hB_lt_max : B < maxOdd3 N := by
    by_contra! hle
    have hlow := unconditional_class3_max_odd_explicit_lower hN4
    have h1 : 2 * ((N - 1) / 3) ≤ (B + 1) * (1200000 * (4 * t + 2) ^ 3) := by
      calc 2 * ((N - 1) / 3) ≤ (maxOdd3 N + 1) * polyLogFactor N := hlow
        _ ≤ (B + 1) * (1200000 * (4 * t + 2) ^ 3) :=
            Nat.mul_le_mul (by omega) hpoly_le
    have h2 : N ≤ 3 * ((B + 1) * (1200000 * (4 * t + 2) ^ 3)) + 3 := by omega
    have h3 : 3 * ((B + 1) * (1200000 * (4 * t + 2) ^ 3)) = C * (4 * t + 2) ^ 3 := by
      dsimp only [C]; ring
    have h4 : (4 * t + 2) ^ 3 ≤ 125 * t ^ 3 := by
      have : 4 * t + 2 ≤ 5 * t := by omega
      calc (4 * t + 2) ^ 3 ≤ (5 * t) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 125 * t ^ 3 := by ring
    have ht_lt : t < 2 ^ t := Nat.lt_two_pow_self
    have ht3 : t ^ 3 ≤ 2 ^ (3 * t) := by
      calc t ^ 3 ≤ (2 ^ t) ^ 3 := Nat.pow_le_pow_left ht_lt.le 3
        _ = 2 ^ (3 * t) := by rw [← pow_mul, mul_comm]
    have hC_lt : 125 * C + 1 ≤ 2 ^ t := by
      have : 125 * C + 1 ≤ t := le_max_right _ _
      omega
    have hbig : C * (4 * t + 2) ^ 3 + 3 < 2 ^ (4 * t) := by
      have hpow : 2 ^ t * 2 ^ (3 * t) = 2 ^ (4 * t) := by
        rw [← pow_add, show t + 3 * t = 4 * t by omega]
      have h3t : 8 ≤ 2 ^ (3 * t) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm1 : C * (4 * t + 2) ^ 3 ≤ (125 * C) * 2 ^ (3 * t) := by
        calc C * (4 * t + 2) ^ 3 ≤ C * (125 * t ^ 3) := Nat.mul_le_mul_left C h4
          _ = (125 * C) * t ^ 3 := by ring
          _ ≤ (125 * C) * 2 ^ (3 * t) := Nat.mul_le_mul_left _ ht3
      have hm2 : (125 * C + 1) * 2 ^ (3 * t) ≤ 2 ^ (4 * t) := by
        rw [← hpow]
        exact Nat.mul_le_mul_right _ hC_lt
      have hstep : (125 * C) * 2 ^ (3 * t) + 2 ^ (3 * t) = (125 * C + 1) * 2 ^ (3 * t) := by ring
      omega
    omega
  have hne : ((Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : maxOdd3 N = 0 := by unfold maxOdd3; rw [hemp]; simp
    omega
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_mem_eq_sup _ hne (fun n => (a n).divMaxPow 2)
  obtain ⟨hkI, hk3⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hkI
  let u := (a k).divMaxPow 2
  have hu_gt : B < u := by
    change B < maxOdd3 N at hB_lt_max
    change maxOdd3 N = u at hkmax
    omega
  have hmem : a k ∈ terms N := mem_terms_iff_exists_a.mpr ⟨k, hk1, by omega, rfl⟩
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a k)
  rw [← hspec] at hmem
  have hu_odd : Odd u := divMaxPow_odd (a_pos hk1)
  have hdown : u ∈ terms N := drop_twos N u (padicValNat 2 (a k)) hu_odd.pos hmem
  obtain ⟨n, hn1, _, hna⟩ := mem_terms_iff_exists_a.mp hdown
  refine ⟨n, hn1, ?_, ?_, ?_⟩
  · rw [hna]; exact hu_odd
  · rw [hna]; exact hk3
  · rw [hna]; exact hu_gt

/-- **Unconditional Infinitude of Distinct Actual Odd Terms `≡ 3 (mod 4)`**:
for every `K : ℕ`, there exists `N : ℕ` such that `terms N` contains at least `K` distinct odd
integers congruent to `3 (mod 4)`. -/
theorem unconditional_infinitely_many_distinct_odd_three_mod_four (K : ℕ) :
    ∃ N : ℕ, K ≤ U3 N := by
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn1, _, hn3, hgt⟩ := unconditional_unbounded_odd_three_mod_four (terms N).sum
    let M := max N n
    have hsub : (terms N).toFinset.filter (fun u => u % 4 = 3) ⊆
        (terms M).toFinset.filter (fun u => u % 4 = 3) := by
      intro u hu
      obtain ⟨hum, hu3⟩ := Finset.mem_filter.mp hu
      obtain ⟨k, hk1, hkN, hku⟩ := mem_terms_iff_exists_a.mp (List.mem_toFinset.mp hum)
      have hkm : k ≤ M + 3 := by dsimp only [M]; omega
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (mem_terms_iff_exists_a.mpr ⟨k, hk1, hkm, hku⟩), hu3⟩
    have hmemM : a n ∈ (terms M).toFinset.filter (fun u => u % 4 = 3) := by
      have hmn : n ≤ M + 3 := by dsimp only [M]; omega
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (mem_terms_iff_exists_a.mpr ⟨n, hn1, hmn, rfl⟩), hn3⟩
    have hnotN : a n ∉ (terms N).toFinset.filter (fun u => u % 4 = 3) := by
      intro hm
      have hml := List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
      exact hgt.not_ge (List.le_sum_of_mem hml)
    have hins : insert (a n) ((terms N).toFinset.filter (fun u => u % 4 = 3)) ⊆
        (terms M).toFinset.filter (fun u => u % 4 = 3) :=
      Finset.insert_subset hmemM hsub
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnotN] at hcard
    exact ⟨M, by dsimp only [U3] at hN ⊢; omega⟩

end OMA.Odd266.UnconditionalClass3Infinitude
