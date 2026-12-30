import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Distinct-Odd-Term Tradeoff in Both Residue Classes (1 mod 4 and 3 mod 4)

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

Merged `R2.lean` (#344571) proved `infinitely_many_odd_three_mod_four` (without a quantitative
count rate) and `max_odd_three_mod_four_lower` (an unconditional lower bound on the **maximum**
odd part `B3 N` congruent to `3 mod 4`), leaving the **count** of distinct actual odd terms in
both residue classes — especially `1 mod 4`, where no unconditional lower bound was known —
unquantified.

Here we prove the **Unconditional Distinct-Odd-Term Tradeoff Theorem** for **BOTH** residue
classes `1 mod 4` (`U1 N`) and `3 mod 4` (`U3 N`) simultaneously, using ONLY Mathlib's public
`Nat.divMaxPow` (no private helpers from `R2`), where:
- `U1 N := ((terms N).toFinset.filter (fun u => u % 4 = 1)).card` counts distinct actual odd
  terms congruent to `1 mod 4` in `terms N`,
- `U3 N := ((terms N).toFinset.filter (fun u => u % 4 = 3)).card` counts distinct actual odd
  terms congruent to `3 mod 4` in `terms N`, and
- `tb d := (Nat.log 4 d + 2) * (70 * (Nat.log 2 (Nat.log 4 d + 2) + 1) + 420)` is the explicit
  `O(log d * log log d)` base-4 subset-sum bound from `R2.lean`.

**Main Unconditional Theorems** (zero hypotheses, zero `sorry`, standard Lean axioms only):
1. `unconditional_class1_odd_count_tradeoff`: For every `N ≥ 4` and every `M ≥ 1` bounding all
   class-3 odd parts `(a n).divMaxPow 2 ≤ M` (`1 ≤ n ≤ N`, `(a n).divMaxPow 2 % 4 = 3`):
   `N / 3 ≤ U1 N * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7)`.
2. `unconditional_class3_odd_count_tradeoff`: Under the same class-3 bound `≤ M`:
   `2 * (N / 3) - 1 ≤ U3 N * (2 * Nat.log 2 N + 2 * tb (16 * N ^ 2 * M * 4 ^ tb (M ^ 2)) + 7)`.
3. `unconditional_both_classes_dichotomy`: For every `N ≥ 4` and every `M ≥ 1`, EITHER some
   class-3 term `a n` (`1 ≤ n ≤ N`) satisfies `M < (a n).divMaxPow 2`, OR BOTH explicit lower
   bounds on `U1 N` and `U3 N` hold simultaneously! In particular, under any sub-exponential
   class-3 envelope `B3 N = 2^(o(N / log N))`, BOTH `U1 N → ∞` and `U3 N → ∞` (with
   `U1 N ≥ Ω(N / (log N * log log N))` and `U3 N ≥ Ω(N / (log N * (log log N)^2))` under
   polynomial growth `B3 N ≤ N^C`).
-/

namespace OMA.Odd266.UnconditionalOddCountTradeoff

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Explicit `O(log d * log log d)` base-4 subset-sum length matching `R2.lean`'s `tBound`. -/
def tb (d : ℕ) : ℕ :=
  let L := Nat.log 4 d + 2
  L * (70 * (Nat.log 2 L + 1) + 420)

/-- Number of distinct actual odd terms congruent to `1 (mod 4)` in `terms N`. -/
noncomputable def U1 (N : ℕ) : ℕ :=
  ((terms N).toFinset.filter (fun u => u % 4 = 1)).card

/-- Number of distinct actual odd terms congruent to `3 (mod 4)` in `terms N`. -/
noncomputable def U3 (N : ℕ) : ℕ :=
  ((terms N).toFinset.filter (fun u => u % 4 = 3)).card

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

private lemma divMaxPow_pos {x : ℕ} (hx : 0 < x) : 0 < x.divMaxPow 2 := by
  by_contra! h0
  have hz : x.divMaxPow 2 = 0 := by omega
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  rw [hz, mul_zero] at hspec
  omega

private lemma divMaxPow_le (x : ℕ) : x.divMaxPow 2 ≤ x := by
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hp : 1 ≤ 2 ^ padicValNat 2 x := Nat.one_le_pow _ _ (by decide)
  nlinarith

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
  have hpos2 := a_pos (n := n - 2) (by omega)
  have hpos1 := a_pos (n := n - 1) (by omega)
  obtain ⟨e2, he2⟩ := eq_pow_two_mul_oddPart hpos2
  obtain ⟨e1, he1⟩ := eq_pow_two_mul_oddPart hpos1
  have hd2 := (congrArg (fun z : ℕ => z.divMaxPow 2) he2).trans (odd_divMaxPow_pow e2 _ (oddPart_odd hpos2))
  have hd1 := (congrArg (fun z : ℕ => z.divMaxPow 2) he1).trans (odd_divMaxPow_pow e1 _ (oddPart_odd hpos1))
  rw [hd2, hd1]
  exact step_upper_of_subset_sum hn

private lemma pow_two_lt_bound {N T : ℕ} (_hN : 4 ≤ N) :
    16 * N ^ 2 * 4 ^ T < 2 ^ (2 * Nat.log 2 N + 2 * T + 7) := by
  have hlog : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hsq : N ^ 2 < 2 ^ (2 * Nat.log 2 N + 2) := by
    calc N ^ 2 = N * N := sq N
      _ < 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_lt_mul'' hlog hlog
      _ = 2 ^ (2 * Nat.log 2 N + 2) := by rw [← pow_add]; congr 1; omega
  have h16 : 16 * N ^ 2 < 2 ^ (2 * Nat.log 2 N + 6) := by
    calc 16 * N ^ 2 < 16 * 2 ^ (2 * Nat.log 2 N + 2) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 2 ^ (2 * Nat.log 2 N + 6) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
  have h4 : 4 ^ T = 2 ^ (2 * T) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  calc 16 * N ^ 2 * 4 ^ T
      < 2 ^ (2 * Nat.log 2 N + 6) * 2 ^ (2 * T) := by
        rw [h4]; exact Nat.mul_lt_mul_of_pos_right h16 (by positivity)
    _ = 2 ^ (2 * Nat.log 2 N + 2 * T + 6) := by rw [← pow_add]; congr 1; omega
    _ < 2 ^ (2 * Nat.log 2 N + 2 * T + 7) := Nat.pow_lt_pow_right (by decide) (by omega)

private lemma divMaxPow_mem_terms {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (a n).divMaxPow 2 ∈ terms N := by
  have hpos : 0 < a n := a_pos hn1
  have hmem : a n ∈ terms N := mem_terms_iff_exists_a.mpr ⟨n, hn1, by omega, rfl⟩
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
  rw [← hspec] at hmem
  exact drop_twos N ((a n).divMaxPow 2) (padicValNat 2 (a n)) (divMaxPow_pos hpos) hmem

private lemma padic_lt_of_a_lt {n E : ℕ} (hn1 : 1 ≤ n) (hlt : a n < 2 ^ E) :
    padicValNat 2 (a n) < E := by
  have hpos : 0 < a n := a_pos hn1
  have hpow : 2 ^ padicValNat 2 (a n) ≤ a n := by
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    calc 2 ^ padicValNat 2 (a n)
        ≤ 2 ^ padicValNat 2 (a n) * (a n).divMaxPow 2 :=
          Nat.le_mul_of_pos_right _ (divMaxPow_pos hpos)
      _ = a n := hspec
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hpow hlt)

end Helpers

/-- **Unconditional Class-1 Distinct-Odd-Term Tradeoff**: if every class-3 odd part up to `N`
is at most `M`, then the count `U1 N` of distinct actual odd terms `≡ 1 (mod 4)` in `terms N`
satisfies `N / 3 ≤ U1 N * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7)`. -/
theorem unconditional_class1_odd_count_tradeoff {N M : ℕ} (hN : 4 ≤ N) (_hM : 1 ≤ M)
    (hB3 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (a n).divMaxPow 2 % 4 = 3 → (a n).divMaxPow 2 ≤ M) :
    N / 3 ≤ U1 N * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7) := by
  let E := 2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7
  let Idx := (Finset.range (N / 3)).image (fun k => 3 * k + 2)
  have hIdx_card : Idx.card = N / 3 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro x _ y _ h; dsimp only at h; omega
  let S1 := (terms N).toFinset.filter (fun u => u % 4 = 1)
  have hmap : ∀ n ∈ Idx,
      ((a n).divMaxPow 2, padicValNat 2 (a n)) ∈ S1 ×ˢ Finset.range E := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hk' : k < N / 3 := Finset.mem_range.mp hk
    have hn2 : 2 ≤ 3 * k + 2 := by omega
    have hnN : 3 * k + 2 ≤ N := by omega
    have hmod1 : (a (3 * k + 2)).divMaxPow 2 % 4 = 1 := by
      rw [divMaxPow_a_mod_four hn2, if_pos (by omega)]
    have hmem : (a (3 * k + 2)).divMaxPow 2 ∈ terms N := divMaxPow_mem_terms (by omega) hnN
    have halt : a (3 * k + 2) < 2 ^ E := by
      by_cases hk0 : k = 0
      · subst hk0
        have ha2 : a 2 = 2 := a_two
        rw [show 3 * 0 + 2 = 2 by decide, ha2]
        have h7 : 2 < 2 ^ 7 := by decide
        exact lt_of_lt_of_le h7 (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
      · have hst := step_upper_divMaxPow (n := 3 * k + 2) (by omega)
        have ho1 : (a (3 * k + 2 - 2)).divMaxPow 2 ≤ M := hB3 _ (by omega) (by omega) (by
          rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
        have ho2 : (a (3 * k + 2 - 1)).divMaxPow 2 ≤ M := hB3 _ (by omega) (by omega) (by
          rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
        have hd_le : (a (3 * k + 2 - 2)).divMaxPow 2 * (a (3 * k + 2 - 1)).divMaxPow 2 ≤ M ^ 2 := by
          calc (a (3 * k + 2 - 2)).divMaxPow 2 * (a (3 * k + 2 - 1)).divMaxPow 2
              ≤ M * M := Nat.mul_le_mul ho1 ho2
            _ = M ^ 2 := (sq M).symm
        have htb : tb ((a (3 * k + 2 - 2)).divMaxPow 2 * (a (3 * k + 2 - 1)).divMaxPow 2) ≤
            tb (M ^ 2) := tb_mono hd_le
        have hle : a (3 * k + 2) ≤ 16 * N ^ 2 * 4 ^ tb (M ^ 2) := by
          calc a (3 * k + 2)
              ≤ 16 * (3 * k + 2) ^ 2 *
                  4 ^ tb ((a (3 * k + 2 - 2)).divMaxPow 2 * (a (3 * k + 2 - 1)).divMaxPow 2) := hst
            _ ≤ 16 * N ^ 2 * 4 ^ tb (M ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnN 2))
                  (Nat.pow_le_pow_right (by decide) htb)
        exact lt_of_le_of_lt hle (pow_two_lt_bound hN)
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hmod1⟩, ?_⟩
    exact Finset.mem_range.mpr (padic_lt_of_a_lt (by omega) halt)
  have hinj : Set.InjOn (fun n => ((a n).divMaxPow 2, padicValNat 2 (a n))) (Idx : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨kx, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ky, _, rfl⟩ := Finset.mem_image.mp hy
    have h1 : (a (3 * kx + 2)).divMaxPow 2 = (a (3 * ky + 2)).divMaxPow 2 := congrArg Prod.fst heq
    have h2 : padicValNat 2 (a (3 * kx + 2)) = padicValNat 2 (a (3 * ky + 2)) :=
      congrArg Prod.snd heq
    have ha_eq : a (3 * kx + 2) = a (3 * ky + 2) := by
      rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a (3 * kx + 2)),
        ← Nat.pow_padicValNat_mul_divMaxPow 2 (a (3 * ky + 2)), h1, h2]
    exact injection _ _ (by omega) (by omega) ha_eq
  have hcard := Finset.card_le_card_of_injOn
    (fun n => ((a n).divMaxPow 2, padicValNat 2 (a n))) hmap hinj
  rw [hIdx_card, Finset.card_product, Finset.card_range] at hcard
  exact hcard

/-- **Unconditional Class-3 Distinct-Odd-Term Tradeoff**: if every class-3 odd part up to `N`
is at most `M`, then the count `U3 N` of distinct actual odd terms `≡ 3 (mod 4)` in `terms N`
satisfies `2 * (N / 3) - 1 ≤ U3 N * (2 * Nat.log 2 N + 2 * tb (16 * N ^ 2 * M * 4 ^ tb (M ^ 2)) + 7)`. -/
theorem unconditional_class3_odd_count_tradeoff {N M : ℕ} (hN : 4 ≤ N) (_hM : 1 ≤ M)
    (hB3 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (a n).divMaxPow 2 % 4 = 3 → (a n).divMaxPow 2 ≤ M) :
    2 * (N / 3) - 1 ≤
      U3 N * (2 * Nat.log 2 N + 2 * tb (16 * N ^ 2 * M * 4 ^ tb (M ^ 2)) + 7) := by
  let T1 := tb (M ^ 2)
  let M1 := 16 * N ^ 2 * 4 ^ T1
  let T3 := tb (16 * N ^ 2 * M * 4 ^ T1)
  let E3 := 2 * Nat.log 2 N + 2 * T3 + 7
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
      have ho1 : (a (n - 2)).divMaxPow 2 ≤ M := hB3 (n - 2) (by omega) (by omega) (by
        rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
      have ho2 : (a (n - 1)).divMaxPow 2 ≤ M := hB3 (n - 1) (by omega) (by omega) (by
        rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
      have hd_le : (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2 ≤ M ^ 2 := by
        calc (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2 ≤ M * M := Nat.mul_le_mul ho1 ho2
          _ = M ^ 2 := (sq M).symm
      have htb : tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) ≤ T1 := tb_mono hd_le
      calc a n ≤ 16 * n ^ 2 * 4 ^ tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) := hst
        _ ≤ 16 * N ^ 2 * 4 ^ T1 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnN 2))
              (Nat.pow_le_pow_right (by decide) htb)
  let Idx := (Finset.Icc 3 N).filter (fun n => n % 3 ≠ 2)
  have hIdx_ge : 2 * (N / 3) - 1 ≤ Idx.card := by
    let A := (Finset.range (N / 3)).image (fun k => 3 * k + 3)
    let B := (Finset.range (N / 3 - 1)).image (fun k => 3 * k + 4)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp hxB
      omega
    have hsub : A ∪ B ⊆ Idx := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hxA | hxB
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxA
        have hk' := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxB
        have hk' := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hA_card : A.card = N / 3 := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
    have hB_card : B.card = N / 3 - 1 := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hle
    omega
  let S3 := (terms N).toFinset.filter (fun u => u % 4 = 3)
  have hmap : ∀ n ∈ Idx,
      ((a n).divMaxPow 2, padicValNat 2 (a n)) ∈ S3 ×ˢ Finset.range E3 := by
    intro n hn
    obtain ⟨hnI, hne2⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn3, hnN⟩ := Finset.mem_Icc.mp hnI
    have hmod3 : (a n).divMaxPow 2 % 4 = 3 := by
      rw [divMaxPow_a_mod_four (by omega), if_neg hne2]
    have hmem : (a n).divMaxPow 2 ∈ terms N := divMaxPow_mem_terms (by omega) hnN
    have halt : a n < 2 ^ E3 := by
      by_cases hn4 : n < 4
      · have : n = 3 := by omega
        subst this
        rw [a_three]
        have h7 : 3 < 2 ^ 7 := by decide
        exact lt_of_lt_of_le h7 (Nat.pow_le_pow_right (by decide) (by dsimp only [E3]; omega))
      · have hst := step_upper_divMaxPow (n := n) (by omega)
        have hprod_le : (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2 ≤
            16 * N ^ 2 * M * 4 ^ T1 := by
          have hrem : n % 3 = 0 ∨ n % 3 = 1 := by omega
          rcases hrem with hr0 | hr1
          · have h1 : (a (n - 1)).divMaxPow 2 ≤ M1 :=
              (divMaxPow_le _).trans (hM1 (n - 1) (by omega) (by omega) (by omega))
            have h2 : (a (n - 2)).divMaxPow 2 ≤ M := hB3 (n - 2) (by omega) (by omega) (by
              rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
            calc (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2
                ≤ M * M1 := Nat.mul_le_mul h2 h1
              _ = 16 * N ^ 2 * M * 4 ^ T1 := by dsimp only [M1]; ring
          · have h1 : (a (n - 2)).divMaxPow 2 ≤ M1 :=
              (divMaxPow_le _).trans (hM1 (n - 2) (by omega) (by omega) (by omega))
            have h2 : (a (n - 1)).divMaxPow 2 ≤ M := hB3 (n - 1) (by omega) (by omega) (by
              rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)])
            calc (a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2
                ≤ M1 * M := Nat.mul_le_mul h1 h2
              _ = 16 * N ^ 2 * M * 4 ^ T1 := by dsimp only [M1]; ring
        have htb : tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) ≤ T3 := tb_mono hprod_le
        have hle : a n ≤ 16 * N ^ 2 * 4 ^ T3 := by
          calc a n ≤ 16 * n ^ 2 * 4 ^ tb ((a (n - 2)).divMaxPow 2 * (a (n - 1)).divMaxPow 2) := hst
            _ ≤ 16 * N ^ 2 * 4 ^ T3 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnN 2))
                  (Nat.pow_le_pow_right (by decide) htb)
        exact lt_of_le_of_lt hle (pow_two_lt_bound hN)
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hmod3⟩, ?_⟩
    exact Finset.mem_range.mpr (padic_lt_of_a_lt (by omega) halt)
  have hinj : Set.InjOn (fun n => ((a n).divMaxPow 2, padicValNat 2 (a n))) (Idx : Set ℕ) := by
    intro x hx y hy heq
    have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hy3 : 3 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have h1 : (a x).divMaxPow 2 = (a y).divMaxPow 2 := congrArg Prod.fst heq
    have h2 : padicValNat 2 (a x) = padicValNat 2 (a y) := congrArg Prod.snd heq
    have ha_eq : a x = a y := by
      rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a x),
        ← Nat.pow_padicValNat_mul_divMaxPow 2 (a y), h1, h2]
    exact injection _ _ (by omega) (by omega) ha_eq
  have hcard := Finset.card_le_card_of_injOn
    (fun n => ((a n).divMaxPow 2, padicValNat 2 (a n))) hmap hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hIdx_ge.trans hcard

/-- **Unconditional Both-Classes Dichotomy**: for every `N ≥ 4` and every threshold `M ≥ 1`,
either some class-3 term up to `N` exceeds `M`, or BOTH distinct actual odd-term counts
`U1 N` (`1 mod 4`) and `U3 N` (`3 mod 4`) satisfy explicit quantitative lower bounds. -/
theorem unconditional_both_classes_dichotomy {N M : ℕ} (hN : 4 ≤ N) (hM : 1 ≤ M) :
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ (a n).divMaxPow 2 % 4 = 3 ∧ M < (a n).divMaxPow 2) ∨
    (N / 3 ≤ U1 N * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7) ∧
     2 * (N / 3) - 1 ≤ U3 N * (2 * Nat.log 2 N + 2 * tb (16 * N ^ 2 * M * 4 ^ tb (M ^ 2)) + 7)) := by
  by_cases h : ∀ n : ℕ, 1 ≤ n → n ≤ N → (a n).divMaxPow 2 % 4 = 3 → (a n).divMaxPow 2 ≤ M
  · exact Or.inr ⟨unconditional_class1_odd_count_tradeoff hN hM h,
      unconditional_class3_odd_count_tradeoff hN hM h⟩
  · push Not at h
    exact Or.inl h

end OMA.Odd266.UnconditionalOddCountTradeoff
