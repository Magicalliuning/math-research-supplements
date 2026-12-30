import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Multi-Scale 2-Adic Shell Variance Identity and Odd/Even Equilibrium Laws

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

Decomposing the class-3 prefix `Idx3 N` (and class-1 prefix `Idx1 N`) by exact `2`-adic valuation
shells `Shell3 N e := {n ∈ Idx3 N : padicValNat 2 (a n) = e}` and tails
`Tail3 N e := {n ∈ Idx3 N : e < padicValNat 2 (a n)}`, we prove completely unconditionally
(zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms only) an exact multi-scale
Lagrange-variance lower bound on the prefix sum of OEIS A266191:

1. **Exact Telescopic Dyadic Variance Identity (`telescope_dyadic_variance`)**:
   For any `c R : ℕ → ℕ` and `k : ℕ` with `c 0 + R 0 = k` and `c (e + 1) + R (e + 1) = R e`,
   `k ^ 2 + ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (c e) (R e) = (∑ e ∈ Finset.range (E + 1), 2 ^ (e + 1) * (c e) ^ 2) + 2 ^ (E + 1) * (R E) ^ 2`.

2. **Unconditional Class-3 Multi-Scale 2-Adic Shell Variance Bound (`unconditional_class3_dyadic_shell_variance`)**:
   For **every** `N : ℕ` and **every** depth `E : ℕ` (with zero error terms and zero logarithms):
   `(Idx3 N).card ^ 2 + ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (Shell3 N e).card (Tail3 N e).card ≤ ∑ n ∈ Idx3 N, a n`.
   Every `2`-adic shell `e = 0, 1, ..., E` contributes an independent positive quadratic energy
   penalty `2 ^ e * (|Shell3 N e| - |Tail3 N e|)^2` measuring its deviation from the geometric
   `2^{-(e+1)}` equilibrium `|Shell3 N e| = |Tail3 N e|`.

3. **Unconditional Class-3 Odd/Even Imbalance Penalty (`unconditional_class3_odd_even_imbalance`)**:
   Specializing to `E = 0` (`Shell3 N 0` = actual odd terms `≡ 3 (mod 4)`, `Tail3 N 0` = even
   terms with odd part `≡ 3 (mod 4)`):
   `(Idx3 N).card ^ 2 + sqDiff (Shell3 N 0).card (Tail3 N 0).card ≤ ∑ n ∈ Idx3 N, a n`.

4. **Unconditional Class-1 Multi-Scale 2-Adic Shell Variance Bound (`unconditional_class1_dyadic_shell_variance`)**:
   For every `N, E : ℕ` such that `∀ n ∈ Idx1 N, padicValNat 2 (a n) ≤ E`:
   `(Idx1 N).card ^ 2 + ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (Shell1 N e).card (Tail1 N e).card ≤ (∑ n ∈ Idx1 N, a n) + (∑ n ∈ Idx1 N, 2 ^ padicValNat 2 (a n))`.

5. **Unconditional Linear Odd AND Even Equilibrium Density (`unconditional_class3_low_sum_forces_odd_and_even_linear`)**:
   Whenever `2 * (∑ n ∈ Idx3 N, a n) ≤ 3 * (Idx3 N).card ^ 2`, **both** actual odd class-3 terms
   and even class-3 terms must have positive linear density:
   `7 * (Idx3 N).card ≤ 50 * (Shell3 N 0).card` AND `7 * (Idx3 N).card ≤ 50 * (Tail3 N 0).card`.
   Moreover, whenever `∑ n ∈ Idx3 N, a n < 2 * (Idx3 N).card ^ 2` (`N ≥ 3`), at least one even
   class-3 term and at least one odd class-3 term must exist in `{1, ..., N}`.
-/

namespace OMA.Odd266.UnconditionalDyadicShellVariance

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Pure-`ℕ` squared difference `(x - y)^2`. -/
def sqDiff (x y : ℕ) : ℕ :=
  if x ≤ y then (y - x) ^ 2 else (x - y) ^ 2

/-- Indices `n ∈ {1, ..., N}` whose term `a n` has odd part `≡ 1 (mod 4)`. -/
noncomputable def Idx1 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 1)

/-- Indices `n ∈ {1, ..., N}` whose term `a n` has odd part `≡ 3 (mod 4)`. -/
noncomputable def Idx3 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3)

/-- `2`-adic shell `v₂(a n) = e` inside `Idx1 N`. -/
noncomputable def Shell1 (N e : ℕ) : Finset ℕ :=
  (Idx1 N).filter (fun n => padicValNat 2 (a n) = e)

/-- `2`-adic shell `v₂(a n) = e` inside `Idx3 N`. -/
noncomputable def Shell3 (N e : ℕ) : Finset ℕ :=
  (Idx3 N).filter (fun n => padicValNat 2 (a n) = e)

/-- `2`-adic tail `v₂(a n) > e` inside `Idx1 N`. -/
noncomputable def Tail1 (N e : ℕ) : Finset ℕ :=
  (Idx1 N).filter (fun n => e < padicValNat 2 (a n))

/-- `2`-adic tail `v₂(a n) > e` inside `Idx3 N`. -/
noncomputable def Tail3 (N e : ℕ) : Finset ℕ :=
  (Idx3 N).filter (fun n => e < padicValNat 2 (a n))

/-- Count of `x ∈ {1, ..., M}` whose odd part is `≡ 3 (mod 4)`. -/
noncomputable def C3 (M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3)).card

section Helpers

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma divMaxPow_odd {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

private lemma divMaxPow_of_odd {x : ℕ} (hx : Odd x) : x.divMaxPow 2 = x := by
  have h := odd_divMaxPow_pow 0 x hx
  simpa using h

private lemma divMaxPow_two_mul (x : ℕ) : (2 * x).divMaxPow 2 = x.divMaxPow 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < x := Nat.pos_of_ne_zero hx
    have ho : Odd (x.divMaxPow 2) := divMaxPow_odd hpos
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
    have hmul : 2 * x = 2 ^ (padicValNat 2 x + 1) * x.divMaxPow 2 := by
      rw [pow_succ', mul_assoc, hspec]
    rw [hmul]
    exact odd_divMaxPow_pow (padicValNat 2 x + 1) (x.divMaxPow 2) ho

private lemma divMaxPow_pow_two_mul (e x : ℕ) : (2 ^ e * x).divMaxPow 2 = x.divMaxPow 2 := by
  induction e with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, divMaxPow_two_mul, ih]

private lemma two_mul_sq_add_sq (x y : ℕ) :
    (x + y) ^ 2 + sqDiff x y = 2 * (x ^ 2 + y ^ 2) := by
  unfold sqDiff
  split_ifs with h
  · have : x + (y - x) = y := Nat.add_sub_cancel' h
    nlinarith
  · have : y + (x - y) = x := Nat.add_sub_cancel' (by omega)
    nlinarith

/-- **Exact Telescopic Dyadic Variance Identity**:
for any shell counts `c e` and tail counts `R e` satisfying `c 0 + R 0 = k` and
`c (e + 1) + R (e + 1) = R e`,
`k ^ 2 + ∑ e ≤ E, 2 ^ e * sqDiff (c e) (R e) = (∑ e ≤ E, 2 ^ (e + 1) * (c e) ^ 2) + 2 ^ (E + 1) * (R E) ^ 2`. -/
theorem telescope_dyadic_variance (c R : ℕ → ℕ) (k : ℕ)
    (h0 : c 0 + R 0 = k) (hstep : ∀ e : ℕ, c (e + 1) + R (e + 1) = R e) :
    ∀ E : ℕ,
      k ^ 2 + ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (c e) (R e) =
        (∑ e ∈ Finset.range (E + 1), 2 ^ (e + 1) * (c e) ^ 2) + 2 ^ (E + 1) * (R E) ^ 2 := by
  intro E
  induction E with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one]
    rw [← h0, two_mul_sq_add_sq]
    ring
  | succ m ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hm := hstep m
    have hsq := two_mul_sq_add_sq (c (m + 1)) (R (m + 1))
    rw [hm] at hsq
    have hmul : 2 ^ (m + 1) * ((R m) ^ 2 + sqDiff (c (m + 1)) (R (m + 1))) =
        2 ^ (m + 2) * (c (m + 1)) ^ 2 + 2 ^ (m + 2) * (R (m + 1)) ^ 2 := by
      rw [hsq, show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    linarith

private lemma sum_eq_sum_orderEmb_f (S : Finset ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ S, g x = ∑ i : Fin S.card, g (S.orderEmbOfFin rfl i) := by
  have himg : (Finset.univ : Finset (Fin S.card)).image (S.orderEmbOfFin rfl) = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
    · intro hx
      have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact hmem
  conv_lhs => rw [← himg]
  rw [Finset.sum_image (fun a _ b _ h => (S.orderEmbOfFin rfl).injective h)]

private lemma sum_fin_id (k : ℕ) :
    2 * (∑ i : Fin k, i.1) + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

private lemma order_rank_mod4_3 {U : Finset ℕ} (hU : ∀ u ∈ U, u % 4 = 3) (i : Fin U.card) :
    4 * i.1 + 3 ≤ U.orderEmbOfFin rfl i := by
  let f := U.orderEmbOfFin rfl
  let sub := (Finset.univ.filter (fun j : Fin U.card => j ≤ i)).image f
  have hsub : sub ⊆ (Finset.range ((f i + 1) / 4)).image (fun k => 4 * k + 3) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hjle : j ≤ i := (Finset.mem_filter.mp hj).2
    have hmem : f j ∈ U := Finset.orderEmbOfFin_mem U rfl j
    have hmod := hU (f j) hmem
    have hle : f j ≤ f i := f.monotone hjle
    exact Finset.mem_image.mpr ⟨f j / 4, Finset.mem_range.mpr (by omega), by omega⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [Finset.card_image_of_injective _ f.injective]
    have hbi : (Finset.range (i.1 + 1)).attach.image
        (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin U.card)) =
        Finset.univ.filter (fun j : Fin U.card => j ≤ i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact Fin.mk_le_mk.mpr (by omega)
      · intro hle; exact ⟨j.1, by have := Fin.le_def.mp hle; omega, rfl⟩
    rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; exact Subtype.ext this), Finset.card_attach, Finset.card_range]
  have hle_card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hcard_sub, Finset.card_range] at hle_card
  dsimp only [f] at hle_card
  omega

private lemma order_rank_mod4_1 {U : Finset ℕ} (hU : ∀ u ∈ U, u % 4 = 1) (i : Fin U.card) :
    4 * i.1 + 1 ≤ U.orderEmbOfFin rfl i := by
  let f := U.orderEmbOfFin rfl
  let sub := (Finset.univ.filter (fun j : Fin U.card => j ≤ i)).image f
  have hsub : sub ⊆ (Finset.range ((f i + 3) / 4)).image (fun k => 4 * k + 1) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hjle : j ≤ i := (Finset.mem_filter.mp hj).2
    have hmem : f j ∈ U := Finset.orderEmbOfFin_mem U rfl j
    have hmod := hU (f j) hmem
    have hle : f j ≤ f i := f.monotone hjle
    exact Finset.mem_image.mpr ⟨f j / 4, Finset.mem_range.mpr (by omega), by omega⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [Finset.card_image_of_injective _ f.injective]
    have hbi : (Finset.range (i.1 + 1)).attach.image
        (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin U.card)) =
        Finset.univ.filter (fun j : Fin U.card => j ≤ i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact Fin.mk_le_mk.mpr (by omega)
      · intro hle; exact ⟨j.1, by have := Fin.le_def.mp hle; omega, rfl⟩
    rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; exact Subtype.ext this), Finset.card_attach, Finset.card_range]
  have hle_card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hcard_sub, Finset.card_range] at hle_card
  dsimp only [f] at hle_card
  omega

private lemma shell3_sum_lower (N e : ℕ) :
    2 ^ (e + 1) * (Shell3 N e).card ^ 2 + 2 ^ e * (Shell3 N e).card ≤ ∑ n ∈ Shell3 N e, a n := by
  let U := (Shell3 N e).image (fun n => (a n).divMaxPow 2)
  have hinj : Set.InjOn (fun n => (a n).divMaxPow 2) (Shell3 N e : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨hi3, hiv⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj3, hjv⟩ := Finset.mem_filter.mp hj
    dsimp only at hij
    have ha_eq : a i = a j := by
      rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a i),
        ← Nat.pow_padicValNat_mul_divMaxPow 2 (a j), hiv, hjv, hij]
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi3).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj3).1).1 ha_eq
  have hUc : U.card = (Shell3 N e).card := Finset.card_image_of_injOn hinj
  have hUsum : ∑ n ∈ Shell3 N e, a n = 2 ^ e * ∑ u ∈ U, u := by
    rw [Finset.mul_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hve := (Finset.mem_filter.mp hn).2
    rw [← hve, Nat.pow_padicValNat_mul_divMaxPow 2 (a n)]
  have hUmod : ∀ u ∈ U, u % 4 = 3 := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
  have hsum_u : 2 * U.card ^ 2 + U.card ≤ ∑ u ∈ U, u := by
    rw [sum_eq_sum_orderEmb_f U (fun u => u)]
    have hle : ∑ i : Fin U.card, (4 * i.1 + 3) ≤ ∑ i : Fin U.card, U.orderEmbOfFin rfl i :=
      Finset.sum_le_sum (fun i _ => order_rank_mod4_3 hUmod i)
    have hcalc : ∑ i : Fin U.card, (4 * i.1 + 3) = 2 * U.card ^ 2 + U.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hid := sum_fin_id U.card
      nlinarith
    rw [← hcalc]
    exact hle
  rw [hUsum, ← hUc, pow_succ]
  have := Nat.mul_le_mul_left (2 ^ e) hsum_u
  nlinarith

private lemma shell1_sum_lower (N e : ℕ) :
    2 ^ (e + 1) * (Shell1 N e).card ^ 2 ≤
      (∑ n ∈ Shell1 N e, a n) + 2 ^ e * (Shell1 N e).card := by
  let U := (Shell1 N e).image (fun n => (a n).divMaxPow 2)
  have hinj : Set.InjOn (fun n => (a n).divMaxPow 2) (Shell1 N e : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨hi1, hiv⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj1, hjv⟩ := Finset.mem_filter.mp hj
    dsimp only at hij
    have ha_eq : a i = a j := by
      rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a i),
        ← Nat.pow_padicValNat_mul_divMaxPow 2 (a j), hiv, hjv, hij]
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi1).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj1).1).1 ha_eq
  have hUc : U.card = (Shell1 N e).card := Finset.card_image_of_injOn hinj
  have hUsum : ∑ n ∈ Shell1 N e, a n = 2 ^ e * ∑ u ∈ U, u := by
    rw [Finset.mul_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hve := (Finset.mem_filter.mp hn).2
    rw [← hve, Nat.pow_padicValNat_mul_divMaxPow 2 (a n)]
  have hUmod : ∀ u ∈ U, u % 4 = 1 := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
  have hsum_u : 2 * U.card ^ 2 ≤ (∑ u ∈ U, u) + U.card := by
    rw [sum_eq_sum_orderEmb_f U (fun u => u)]
    have hle : ∑ i : Fin U.card, (4 * i.1 + 1) ≤ ∑ i : Fin U.card, U.orderEmbOfFin rfl i :=
      Finset.sum_le_sum (fun i _ => order_rank_mod4_1 hUmod i)
    have hcalc : ∑ i : Fin U.card, (4 * i.1 + 1) + U.card = 2 * U.card ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      have hid := sum_fin_id U.card
      nlinarith
    rw [← hcalc]
    exact Nat.add_le_add_right hle U.card
  rw [hUsum, ← hUc, pow_succ]
  have := Nat.mul_le_mul_left (2 ^ e) hsum_u
  nlinarith

private lemma two_mul_C3_add_one_le : ∀ M : ℕ, 1 ≤ M → 2 * C3 M + 1 ≤ M := by
  let C1 := fun M : ℕ => ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1)).card
  have hsum : ∀ M : ℕ, C1 M + C3 M = M := by
    intro M; dsimp only [C1, C3]
    have h3 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3) =
        (Finset.Icc 1 M).filter (fun x => ¬ (x.divMaxPow 2 % 4 = 1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hm⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, hne⟩; obtain ⟨k, hk⟩ := divMaxPow_odd (by omega : 0 < x); exact ⟨hx, by omega⟩
    rw [h3, Finset.card_filter_add_card_filter_not]; simp
  have hrec1 : ∀ M : ℕ, C1 M = (M + 3) / 4 + C1 (M / 2) := by
    intro M; dsimp only [C1]
    rw [← Finset.card_filter_add_card_filter_not (p := fun x => Odd x)]
    simp only [Finset.filter_filter]
    have hodd : ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ Odd x)).card = (M + 3) / 4 := by
      have hbi : (Finset.range ((M + 3) / 4)).image (fun k => 4 * k + 1) =
          (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ Odd x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨k, hk, rfl⟩; have ho : Odd (4 * k + 1) := ⟨2 * k, by ring⟩
          refine ⟨⟨by omega, by omega⟩, ?_, ho⟩; rw [divMaxPow_of_odd ho]; omega
        · rintro ⟨⟨hx1, hxM⟩, hmod, ho⟩; rw [divMaxPow_of_odd ho] at hmod; exact ⟨x / 4, by omega, by omega⟩
      rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hev : ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ ¬ Odd x)).card =
        ((Finset.Icc 1 (M / 2)).filter (fun y => y.divMaxPow 2 % 4 = 1)).card := by
      have hbi : ((Finset.Icc 1 (M / 2)).filter (fun y => y.divMaxPow 2 % 4 = 1)).image (fun y => 2 * y) =
          (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ ¬ Odd x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨y, ⟨⟨hy1, hyM⟩, hm⟩, rfl⟩; refine ⟨⟨by omega, by omega⟩, ?_, fun ⟨k, hk⟩ => by omega⟩
          rwa [divMaxPow_two_mul]
        · rintro ⟨⟨hx1, hxM⟩, hm, hno⟩; obtain ⟨y, rfl⟩ := Nat.not_odd_iff_even.mp hno
          refine ⟨y, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
          rw [show y + y = 2 * y by ring, divMaxPow_two_mul] at hm; exact hm
      rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega)]
    rw [hodd, hev]
  have hrec3 : ∀ M : ℕ, C3 M = (M + 1) / 4 + C3 (M / 2) := by
    intro M; dsimp only [C3]
    rw [← Finset.card_filter_add_card_filter_not (p := fun x => Odd x)]
    simp only [Finset.filter_filter]
    have hodd : ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ Odd x)).card = (M + 1) / 4 := by
      have hbi : (Finset.range ((M + 1) / 4)).image (fun k => 4 * k + 3) =
          (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ Odd x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨k, hk, rfl⟩; have ho : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
          refine ⟨⟨by omega, by omega⟩, ?_, ho⟩; rw [divMaxPow_of_odd ho]; omega
        · rintro ⟨⟨hx1, hxM⟩, hmod, ho⟩; rw [divMaxPow_of_odd ho] at hmod; exact ⟨x / 4, by omega, by omega⟩
      rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hev : ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ ¬ Odd x)).card =
        ((Finset.Icc 1 (M / 2)).filter (fun y => y.divMaxPow 2 % 4 = 3)).card := by
      have hbi : ((Finset.Icc 1 (M / 2)).filter (fun y => y.divMaxPow 2 % 4 = 3)).image (fun y => 2 * y) =
          (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ ¬ Odd x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨y, ⟨⟨hy1, hyM⟩, hm⟩, rfl⟩; refine ⟨⟨by omega, by omega⟩, ?_, fun ⟨k, hk⟩ => by omega⟩
          rwa [divMaxPow_two_mul]
        · rintro ⟨⟨hx1, hxM⟩, hm, hno⟩; obtain ⟨y, rfl⟩ := Nat.not_odd_iff_even.mp hno
          refine ⟨y, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
          rw [show y + y = 2 * y by ring, divMaxPow_two_mul] at hm; exact hm
      rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega)]
    rw [hodd, hev]
  have hlt : ∀ M : ℕ, 1 ≤ M → C3 M + 1 ≤ C1 M := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hM
      by_cases h1 : M = 1
      · subst h1; rw [hrec1 1, hrec3 1]; simp [C1, C3]
      · have hih := ih (M / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
        rw [hrec1 M, hrec3 M]; omega
  intro M hM
  have := hsum M; have := hlt M hM; omega

private lemma tail3_sum_lower (N E : ℕ) :
    2 ^ (E + 1) * (Tail3 N E).card ^ 2 ≤ ∑ n ∈ Tail3 N E, a n := by
  let Y := (Tail3 N E).image (fun n => a n / 2 ^ (E + 1))
  have hdvd_mem : ∀ n ∈ Tail3 N E, 2 ^ (E + 1) ∣ a n := by
    intro n hn
    have hgt : E + 1 ≤ padicValNat 2 (a n) := (Finset.mem_filter.mp hn).2
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    have hpow : 2 ^ (E + 1) ∣ 2 ^ padicValNat 2 (a n) := Nat.pow_dvd_pow 2 hgt
    exact hpow.trans ⟨(a n).divMaxPow 2, hspec.symm⟩
  have hinj : Set.InjOn (fun n => a n / 2 ^ (E + 1)) (Tail3 N E : Set ℕ) := by
    intro i hi j hj hij
    dsimp only at hij
    have hi_eq := Nat.mul_div_cancel' (hdvd_mem i hi)
    have hj_eq := Nat.mul_div_cancel' (hdvd_mem j hj)
    have ha_eq : a i = a j := by rw [← hi_eq, ← hj_eq, hij]
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1 ha_eq
  have hYc : Y.card = (Tail3 N E).card := Finset.card_image_of_injOn hinj
  have hYsum : ∑ n ∈ Tail3 N E, a n = 2 ^ (E + 1) * ∑ y ∈ Y, y := by
    rw [Finset.mul_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun n hn => (Nat.mul_div_cancel' (hdvd_mem n hn)).symm)
  have hYprop : ∀ y ∈ Y, 1 ≤ y ∧ y.divMaxPow 2 % 4 = 3 := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    have hpos : 0 < a n := a_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    have hmul := Nat.mul_div_cancel' (hdvd_mem n hn)
    have hypos : 1 ≤ a n / 2 ^ (E + 1) := by
      by_contra! h0
      have h0' : a n / 2 ^ (E + 1) = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero] at hmul
      omega
    have hmod3 : (a n).divMaxPow 2 % 4 = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    have hdm : (a n / 2 ^ (E + 1)).divMaxPow 2 = (a n).divMaxPow 2 := by
      conv_rhs => rw [← hmul]
      exact (divMaxPow_pow_two_mul (E + 1) (a n / 2 ^ (E + 1))).symm
    exact ⟨hypos, hdm.symm ▸ hmod3⟩
  have hsum_y : Y.card ^ 2 ≤ ∑ y ∈ Y, y := by
    rw [sum_eq_sum_orderEmb_f Y (fun y => y)]
    have hpt : ∀ i : Fin Y.card, 2 * i.1 + 3 ≤ Y.orderEmbOfFin rfl i := by
      intro i
      let f := Y.orderEmbOfFin rfl
      let sub := (Finset.univ.filter (fun j : Fin Y.card => j ≤ i)).image f
      have hsub : sub ⊆ (Finset.Icc 1 (f i)).filter (fun x => x.divMaxPow 2 % 4 = 3) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hmem := Finset.orderEmbOfFin_mem Y rfl j
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(hYprop _ hmem).1, f.monotone (Finset.mem_filter.mp hj).2⟩, (hYprop _ hmem).2⟩
      have hcs : sub.card = i.1 + 1 := by
        rw [Finset.card_image_of_injective _ f.injective]
        have hbi : (Finset.range (i.1 + 1)).attach.image
            (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin Y.card)) =
            Finset.univ.filter (fun j : Fin Y.card => j ≤ i) := by
          ext j
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_range, Finset.mem_filter, Finset.mem_univ]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact Fin.mk_le_mk.mpr (by omega)
          · intro hle; exact ⟨j.1, by have := Fin.le_def.mp hle; omega, rfl⟩
        rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by
          have := congrArg Fin.val h; exact Subtype.ext this), Finset.card_attach, Finset.card_range]
      have hC3_ge : i.1 + 1 ≤ C3 (f i) := hcs ▸ Finset.card_le_card hsub
      have hC3_le := two_mul_C3_add_one_le (f i) (hYprop _ (Finset.orderEmbOfFin_mem Y rfl i)).1
      dsimp only [f] at hC3_ge hC3_le
      omega
    have hle : ∑ i : Fin Y.card, (2 * i.1 + 3) ≤ ∑ i : Fin Y.card, Y.orderEmbOfFin rfl i :=
      Finset.sum_le_sum (fun i _ => hpt i)
    have hcalc : ∑ i : Fin Y.card, (2 * i.1 + 3) = Y.card ^ 2 + 2 * Y.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hid := sum_fin_id Y.card
      nlinarith
    have hle' : Y.card ^ 2 + 2 * Y.card ≤ ∑ i : Fin Y.card, Y.orderEmbOfFin rfl i := by
      rwa [← hcalc]
    omega
  rw [hYsum, ← hYc]
  exact Nat.mul_le_mul_left _ hsum_y

private lemma idx_shell_tail_decomp_3 (N : ℕ) :
    ((Shell3 N 0).card + (Tail3 N 0).card = (Idx3 N).card) ∧
    (∀ e : ℕ, (Shell3 N (e + 1)).card + (Tail3 N (e + 1)).card = (Tail3 N e).card) := by
  constructor
  · unfold Shell3 Tail3
    have hne : (Idx3 N).filter (fun n => 0 < padicValNat 2 (a n)) =
        (Idx3 N).filter (fun n => ¬ (padicValNat 2 (a n) = 0)) := by
      ext n; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hne, Finset.card_filter_add_card_filter_not]
  · intro e
    unfold Shell3 Tail3
    have heq1 : (Idx3 N).filter (fun n => padicValNat 2 (a n) = e + 1) =
        ((Idx3 N).filter (fun n => e < padicValNat 2 (a n))).filter (fun n => padicValNat 2 (a n) = e + 1) := by
      ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    have heq2 : (Idx3 N).filter (fun n => e + 1 < padicValNat 2 (a n)) =
        ((Idx3 N).filter (fun n => e < padicValNat 2 (a n))).filter (fun n => ¬ (padicValNat 2 (a n) = e + 1)) := by
      ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
    rw [heq1, heq2, Finset.card_filter_add_card_filter_not]

private lemma idx_shell_tail_decomp_1 (N : ℕ) :
    ((Shell1 N 0).card + (Tail1 N 0).card = (Idx1 N).card) ∧
    (∀ e : ℕ, (Shell1 N (e + 1)).card + (Tail1 N (e + 1)).card = (Tail1 N e).card) := by
  constructor
  · unfold Shell1 Tail1
    have hne : (Idx1 N).filter (fun n => 0 < padicValNat 2 (a n)) =
        (Idx1 N).filter (fun n => ¬ (padicValNat 2 (a n) = 0)) := by
      ext n; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hne, Finset.card_filter_add_card_filter_not]
  · intro e
    unfold Shell1 Tail1
    have heq1 : (Idx1 N).filter (fun n => padicValNat 2 (a n) = e + 1) =
        ((Idx1 N).filter (fun n => e < padicValNat 2 (a n))).filter (fun n => padicValNat 2 (a n) = e + 1) := by
      ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    have heq2 : (Idx1 N).filter (fun n => e + 1 < padicValNat 2 (a n)) =
        ((Idx1 N).filter (fun n => e < padicValNat 2 (a n))).filter (fun n => ¬ (padicValNat 2 (a n) = e + 1)) := by
      ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
    rw [heq1, heq2, Finset.card_filter_add_card_filter_not]

private lemma sum_idx3_eq_shells_add_tail (N : ℕ) :
    ∀ E : ℕ, (∑ e ∈ Finset.range (E + 1), ∑ n ∈ Shell3 N e, a n) + ∑ n ∈ Tail3 N E, a n =
      ∑ n ∈ Idx3 N, a n := by
  intro E
  induction E with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    unfold Shell3 Tail3
    have hne : (Idx3 N).filter (fun n => 0 < padicValNat 2 (a n)) =
        (Idx3 N).filter (fun n => ¬ (padicValNat 2 (a n) = 0)) := by
      ext n; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hne, Finset.sum_filter_add_sum_filter_not]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hsplit : (∑ n ∈ Shell3 N (m + 1), a n) + ∑ n ∈ Tail3 N (m + 1), a n = ∑ n ∈ Tail3 N m, a n := by
      unfold Shell3 Tail3
      have heq1 : (Idx3 N).filter (fun n => padicValNat 2 (a n) = m + 1) =
          ((Idx3 N).filter (fun n => m < padicValNat 2 (a n))).filter (fun n => padicValNat 2 (a n) = m + 1) := by
        ext n; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      have heq2 : (Idx3 N).filter (fun n => m + 1 < padicValNat 2 (a n)) =
          ((Idx3 N).filter (fun n => m < padicValNat 2 (a n))).filter (fun n => ¬ (padicValNat 2 (a n) = m + 1)) := by
        ext n; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      rw [heq1, heq2, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit, ih]

private lemma sum_idx1_eq_shells_add_tail (N : ℕ) (g : ℕ → ℕ) :
    ∀ E : ℕ, (∑ e ∈ Finset.range (E + 1), ∑ n ∈ Shell1 N e, g n) + ∑ n ∈ Tail1 N E, g n =
      ∑ n ∈ Idx1 N, g n := by
  intro E
  induction E with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    unfold Shell1 Tail1
    have hne : (Idx1 N).filter (fun n => 0 < padicValNat 2 (a n)) =
        (Idx1 N).filter (fun n => ¬ (padicValNat 2 (a n) = 0)) := by
      ext n; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hne, Finset.sum_filter_add_sum_filter_not]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hsplit : (∑ n ∈ Shell1 N (m + 1), g n) + ∑ n ∈ Tail1 N (m + 1), g n = ∑ n ∈ Tail1 N m, g n := by
      unfold Shell1 Tail1
      have heq1 : (Idx1 N).filter (fun n => padicValNat 2 (a n) = m + 1) =
          ((Idx1 N).filter (fun n => m < padicValNat 2 (a n))).filter (fun n => padicValNat 2 (a n) = m + 1) := by
        ext n; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      have heq2 : (Idx1 N).filter (fun n => m + 1 < padicValNat 2 (a n)) =
          ((Idx1 N).filter (fun n => m < padicValNat 2 (a n))).filter (fun n => ¬ (padicValNat 2 (a n) = m + 1)) := by
        ext n; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      rw [heq1, heq2, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit, ih]

end Helpers

/-- **Unconditional Class-3 Multi-Scale 2-Adic Shell Variance Bound**:
for **every** `N, E : ℕ` (with zero error terms and zero logarithms),
`(Idx3 N).card ^ 2 + ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (Shell3 N e).card (Tail3 N e).card ≤ ∑ n ∈ Idx3 N, a n`. -/
theorem unconditional_class3_dyadic_shell_variance (N E : ℕ) :
    (Idx3 N).card ^ 2 +
      ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (Shell3 N e).card (Tail3 N e).card ≤
        ∑ n ∈ Idx3 N, a n := by
  have hdec := idx_shell_tail_decomp_3 N
  have htel := telescope_dyadic_variance (fun e => (Shell3 N e).card) (fun e => (Tail3 N e).card)
    (Idx3 N).card hdec.1 hdec.2 E
  rw [htel, ← sum_idx3_eq_shells_add_tail N E]
  apply Nat.add_le_add
  · refine Finset.sum_le_sum (fun e _ => ?_)
    have := shell3_sum_lower N e; omega
  · exact tail3_sum_lower N E

/-- **Unconditional Class-3 Odd/Even Imbalance Penalty (`E = 0`)**:
for every `N : ℕ`,
`(Idx3 N).card ^ 2 + sqDiff (Shell3 N 0).card (Tail3 N 0).card ≤ ∑ n ∈ Idx3 N, a n`. -/
theorem unconditional_class3_odd_even_imbalance (N : ℕ) :
    (Idx3 N).card ^ 2 + sqDiff (Shell3 N 0).card (Tail3 N 0).card ≤ ∑ n ∈ Idx3 N, a n := by
  have h := unconditional_class3_dyadic_shell_variance N 0
  simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul] using h

/-- **Unconditional Class-1 Multi-Scale 2-Adic Shell Variance Bound**:
for every `N, E : ℕ` such that `∀ n ∈ Idx1 N, padicValNat 2 (a n) ≤ E`,
`(Idx1 N).card ^ 2 + ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (Shell1 N e).card (Tail1 N e).card ≤ (∑ n ∈ Idx1 N, a n) + (∑ n ∈ Idx1 N, 2 ^ padicValNat 2 (a n))`. -/
theorem unconditional_class1_dyadic_shell_variance {N E : ℕ}
    (hE : ∀ n ∈ Idx1 N, padicValNat 2 (a n) ≤ E) :
    (Idx1 N).card ^ 2 +
      ∑ e ∈ Finset.range (E + 1), 2 ^ e * sqDiff (Shell1 N e).card (Tail1 N e).card ≤
        (∑ n ∈ Idx1 N, a n) + (∑ n ∈ Idx1 N, 2 ^ padicValNat 2 (a n)) := by
  have hdec := idx_shell_tail_decomp_1 N
  have htel := telescope_dyadic_variance (fun e => (Shell1 N e).card) (fun e => (Tail1 N e).card)
    (Idx1 N).card hdec.1 hdec.2 E
  have htail_empty : Tail1 N E = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    obtain ⟨hn1, hgt⟩ := Finset.mem_filter.mp hn
    have := hE n hn1; omega
  rw [htel, htail_empty, Finset.card_empty, zero_pow (by decide), mul_zero, add_zero]
  have ha_eq : ∑ n ∈ Idx1 N, a n = ∑ e ∈ Finset.range (E + 1), ∑ n ∈ Shell1 N e, a n := by
    have := sum_idx1_eq_shells_add_tail N a E
    rw [htail_empty, Finset.sum_empty, add_zero] at this
    exact this.symm
  have hv_eq : ∑ n ∈ Idx1 N, 2 ^ padicValNat 2 (a n) =
      ∑ e ∈ Finset.range (E + 1), 2 ^ e * (Shell1 N e).card := by
    have := sum_idx1_eq_shells_add_tail N (fun n => 2 ^ padicValNat 2 (a n)) E
    rw [htail_empty, Finset.sum_empty, add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have hcongr : ∑ n ∈ Shell1 N e, 2 ^ padicValNat 2 (a n) = ∑ _n ∈ Shell1 N e, 2 ^ e :=
      Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2])
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [ha_eq, hv_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun e _ => shell1_sum_lower N e)

/-- **Unconditional Linear Odd AND Even Equilibrium Density**:
whenever `2 * (∑ n ∈ Idx3 N, a n) ≤ 3 * (Idx3 N).card ^ 2`, both actual odd class-3 terms
`Shell3 N 0` and even class-3 terms `Tail3 N 0` must account for at least `14%` (`7/50`) of `Idx3 N`. -/
theorem unconditional_class3_low_sum_forces_odd_and_even_linear {N : ℕ}
    (hsum : 2 * (∑ n ∈ Idx3 N, a n) ≤ 3 * (Idx3 N).card ^ 2) :
    7 * (Idx3 N).card ≤ 50 * (Shell3 N 0).card ∧
    7 * (Idx3 N).card ≤ 50 * (Tail3 N 0).card := by
  have himb := unconditional_class3_odd_even_imbalance N
  have hpart := (idx_shell_tail_decomp_3 N).1
  set x := (Shell3 N 0).card
  set y := (Tail3 N 0).card
  set k := (Idx3 N).card
  have hsq : 2 * sqDiff x y ≤ k ^ 2 := by nlinarith
  have hxy : 2 * (x ^ 2 + y ^ 2) = k ^ 2 + sqDiff x y := by
    rw [← hpart, two_mul_sq_add_sq]
  have hbd : 4 * (x ^ 2 + y ^ 2) ≤ 3 * k ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- **Unconditional Existence of Both Odd and Even Class-3 Terms Below `2 * k_3^2`**:
for every `N : ℕ` with `1 ≤ (Idx3 N).card`, if `∑ n ∈ Idx3 N, a n < 2 * (Idx3 N).card ^ 2`,
then both `(Shell3 N 0).card > 0` (at least one odd class-3 term) and `(Tail3 N 0).card > 0`
(at least one even class-3 term). -/
theorem unconditional_class3_below_two_sq_forces_both_parities {N : ℕ}
    (hk : 1 ≤ (Idx3 N).card)
    (hsum : ∑ n ∈ Idx3 N, a n < 2 * (Idx3 N).card ^ 2) :
    0 < (Shell3 N 0).card ∧ 0 < (Tail3 N 0).card := by
  have himb := unconditional_class3_odd_even_imbalance N
  have hpart := (idx_shell_tail_decomp_3 N).1
  set x := (Shell3 N 0).card
  set y := (Tail3 N 0).card
  set k := (Idx3 N).card
  have hxy : 2 * (x ^ 2 + y ^ 2) = k ^ 2 + sqDiff x y := by
    rw [← hpart, two_mul_sq_add_sq]
  constructor <;> by_contra! h0 <;> (have : x = 0 ∨ y = 0 := by omega) <;> nlinarith

end OMA.Odd266.UnconditionalDyadicShellVariance
