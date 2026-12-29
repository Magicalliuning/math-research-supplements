import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional `L^(1/2)` Moment, Quantile Tail, and Ray-Convexity Bounds (Matching `R17`–`R22`)

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only) the matching lower bounds and actual-odd-term forcing theorems for the exact `L^(1/2)`
square-root moment (`R17`) and outlier-immune quantile (`R18`–`R22`) functionals:

1. **Unconditional Zero-Log `L^(1/2)` Square-Root Moment Lower Bounds Beating the Permutation
   Floor**:
   - Class-3 floor: `8 * (Idx3 N).card ^ 3 ≤ 9 * (∑ n ∈ Idx3 N, (Nat.sqrt (a n) + 1)) ^ 2`.
   - Class-1 floor: `6 * (Idx1 N).card ^ 3 ≤ 9 * (∑ n ∈ Idx1 N, (Nat.sqrt (a n) + 1)) ^ 2`.
   - Total floor: `109 * ((N - 1) / 3) ^ 3 ≤ 9 * (∑ n ∈ Finset.Icc 1 N, (Nat.sqrt (a n) + 1)) ^ 2`,
     strictly beating the trivial permutation floor `108 * q ^ 3` (`(2/3)^2 * (3q)^3 = 12 q^3`)
     with **zero logarithms** and **zero real numbers**.

2. **Unconditional Quantile Tail Excess Beyond Any Permutation**:
   - General tail law: `2 * ((N - 1) / 3) ≤ |{n ∈ [1, N] : M < a n}| + M / 2`.
   - `4/5`-threshold (`≥ 26.67%` vs permutation `20%`):
     `4 * N ≤ 15 * |{n ∈ [1, N] : 4 * N < 5 * a n}| + 30`.
   - `6/5`-threshold (`≥ 6.67%` vs permutation `0%`):
     `N ≤ 15 * |{n ∈ [1, N] : 6 * N < 5 * a n}| + 30`.

3. **Unconditional Quantile-to-Actual-Odd Forcing (Both Mod-4 Classes Simultaneously)**:
   For every `N ≥ 1` and threshold `B ≥ 1`, letting `Out := {n ∈ [1, N] : B < a n}`:
   - `(Idx1 N).card ≤ Out.card + (Nat.log 2 B + 1) * (OddIdx1 N).card`,
   - `(Idx3 N).card ≤ Out.card + (Nat.log 2 B + 1) * (OddIdx3 N).card`.
   In particular, even an outlier-immune **`7/10`-quantile** (`10 * Out.card ≤ 3 * N`, allowing
   `30%` arbitrary super-exponential outliers, as in `R20`–`R22`) at any polynomial threshold
   `B = N ^ k` forces `Ω(N / log N)` distinct **actual odd terms** in **both** residue classes
   modulo 4 simultaneously.

4. **Unconditional `L^(1/2)` Dyadic-Ray Exponential Convexity**:
   For every `N, q : ℕ`:
   - `2 ^ q * (Idx1 N).card ≤ 2 * (∑ n ∈ Idx1 N, Nat.sqrt (a n)) + 2 * (OddIdx1 N).card + 2 ^ q * (2 * q) * (OddIdx1 N).card`,
   - `2 ^ q * (Idx3 N).card ≤ 2 * (∑ n ∈ Idx3 N, Nat.sqrt (a n)) + 2 * (OddIdx3 N).card + 2 ^ q * (2 * q) * (OddIdx3 N).card`.
   Consequently, any `L^(1/2)` bound `∑_{n=1}^N Nat.sqrt (a n) ≤ 2 ^ M` forces
   `(Idx1 N).card ≤ (2 * M + 5) * (OddIdx1 N).card + 1` and
   `(Idx3 N).card ≤ (2 * M + 5) * (OddIdx3 N).card + 1`.
-/

namespace OMA.Odd266.UnconditionalMomentAndQuantileBounds

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Count of `x ∈ {1, ..., M}` whose odd part is `≡ 1 (mod 4)`. -/
noncomputable def C1 (M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1)).card

/-- Count of `x ∈ {1, ..., M}` whose odd part is `≡ 3 (mod 4)`. -/
noncomputable def C3 (M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3)).card

/-- Indices `n ∈ {1, ..., N}` whose term `a n` has odd part `≡ 1 (mod 4)`. -/
noncomputable def Idx1 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 1)

/-- Indices `n ∈ {1, ..., N}` whose term `a n` has odd part `≡ 3 (mod 4)`. -/
noncomputable def Idx3 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3)

/-- Indices `n ∈ {1, ..., N}` whose term `a n` is an actual odd integer `≡ 1 (mod 4)`. -/
noncomputable def OddIdx1 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ a n % 4 = 1)

/-- Indices `n ∈ {1, ..., N}` whose term `a n` is an actual odd integer `≡ 3 (mod 4)`. -/
noncomputable def OddIdx3 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ a n % 4 = 3)

/-- Distinct odd parts `≡ 1 (mod 4)` occurring among `a 1, ..., a N`. -/
noncomputable def S1 (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)).filter (fun u => u % 4 = 1)

/-- Distinct odd parts `≡ 3 (mod 4)` occurring among `a 1, ..., a N`. -/
noncomputable def S3 (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)).filter (fun u => u % 4 = 3)

/-- Dyadic ray indices in `{1, ..., N}` with odd part `u`. -/
noncomputable def Ray (N u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 = u)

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

private lemma divMaxPow_a_mod_four {n : ℕ} (hn : 2 ≤ n) :
    (a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3 := by
  have hpos := a_pos (n := n) (by omega)
  obtain ⟨e, he⟩ := eq_pow_two_mul_oddPart hpos
  have ho := oddPart_odd hpos
  have hdm := (congrArg (fun z : ℕ => z.divMaxPow 2) he).trans (odd_divMaxPow_pow e _ ho)
  rw [hdm]
  exact oddPart_a_mod_four hn

private lemma divMaxPow_a_one : (a 1).divMaxPow 2 % 4 = 1 := by
  rw [a_one, divMaxPow_of_odd ⟨0, by ring⟩]

private lemma C1_zero : C1 0 = 0 := by simp [C1]
private lemma C3_zero : C3 0 = 0 := by simp [C3]

private lemma card_odd_mod4_eq_1 (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 1)).card = (M + 3) / 4 := by
  have hbi : (Finset.range ((M + 3) / 4)).image (fun k => 4 * k + 1) =
      (Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have ho : Odd (4 * k + 1) := ⟨2 * k, by ring⟩
      refine ⟨⟨by omega, by omega⟩, ho, ?_⟩
      rw [divMaxPow_of_odd ho]; omega
    · rintro ⟨⟨hx1, hxM⟩, ho, hmod⟩
      rw [divMaxPow_of_odd ho] at hmod
      exact ⟨x / 4, by omega, by omega⟩
  rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

private lemma card_odd_mod4_eq_3 (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 3)).card = (M + 1) / 4 := by
  have hbi : (Finset.range ((M + 1) / 4)).image (fun k => 4 * k + 3) =
      (Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 3) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have ho : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
      refine ⟨⟨by omega, by omega⟩, ho, ?_⟩
      rw [divMaxPow_of_odd ho]; omega
    · rintro ⟨⟨hx1, hxM⟩, ho, hmod⟩
      rw [divMaxPow_of_odd ho] at hmod
      exact ⟨x / 4, by omega, by omega⟩
  rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

private lemma card_even_mod4 (M r : ℕ) :
    ((Finset.Icc 1 M).filter (fun x => ¬ Odd x ∧ x.divMaxPow 2 % 4 = r)).card =
      ((Finset.Icc 1 (M / 2)).filter (fun y => y.divMaxPow 2 % 4 = r)).card := by
  have hbi : ((Finset.Icc 1 (M / 2)).filter (fun y => y.divMaxPow 2 % 4 = r)).image (fun y => 2 * y) =
      (Finset.Icc 1 M).filter (fun x => ¬ Odd x ∧ x.divMaxPow 2 % 4 = r) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨⟨hy1, hyM⟩, hmod⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · intro ⟨k, hk⟩; omega
      · rwa [divMaxPow_two_mul]
    · rintro ⟨⟨hx1, hxM⟩, hno, hmod⟩
      have hev : Even x := Nat.not_odd_iff_even.mp hno
      obtain ⟨y, rfl⟩ := hev
      refine ⟨y, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
      have h2y : y + y = 2 * y := by ring
      rw [h2y, divMaxPow_two_mul] at hmod
      exact hmod
  rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega)]

private lemma C1_rec (M : ℕ) : C1 M = (M + 3) / 4 + C1 (M / 2) := by
  unfold C1
  rw [← Finset.card_filter_add_card_filter_not (p := fun x => Odd x)]
  simp only [Finset.filter_filter]
  have h1 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ Odd x) =
      (Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 1) := by
    ext x; simp [and_comm]
  have h2 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ ¬ Odd x) =
      (Finset.Icc 1 M).filter (fun x => ¬ Odd x ∧ x.divMaxPow 2 % 4 = 1) := by
    ext x; simp [and_comm]
  rw [h1, h2, card_odd_mod4_eq_1, card_even_mod4]

private lemma C3_rec (M : ℕ) : C3 M = (M + 1) / 4 + C3 (M / 2) := by
  unfold C3
  rw [← Finset.card_filter_add_card_filter_not (p := fun x => Odd x)]
  simp only [Finset.filter_filter]
  have h1 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ Odd x) =
      (Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 3) := by
    ext x; simp [and_comm]
  have h2 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ ¬ Odd x) =
      (Finset.Icc 1 M).filter (fun x => ¬ Odd x ∧ x.divMaxPow 2 % 4 = 3) := by
    ext x; simp [and_comm]
  rw [h1, h2, card_odd_mod4_eq_3, card_even_mod4]

private lemma card_class1_add_class3 (M : ℕ) : C1 M + C3 M = M := by
  unfold C1 C3
  have h3 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3) =
      (Finset.Icc 1 M).filter (fun x => ¬ (x.divMaxPow 2 % 4 = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, hmod⟩; exact ⟨hx, by omega⟩
    · rintro ⟨hx, hne⟩
      have ho := divMaxPow_odd (by omega : 0 < x)
      obtain ⟨k, hk⟩ := ho
      exact ⟨hx, by omega⟩
  rw [h3, Finset.card_filter_add_card_filter_not]
  simp

private lemma C3_add_one_le_C1 : ∀ M : ℕ, 1 ≤ M → C3 M + 1 ≤ C1 M := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    by_cases h1 : M = 1
    · subst h1; rw [C1_rec 1, C3_rec 1]; simp [C1_zero, C3_zero]
    · have hih := ih (M / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      rw [C1_rec M, C3_rec M]; omega

private lemma two_mul_C3_add_one_le {M : ℕ} (hM : 1 ≤ M) : 2 * C3 M + 1 ≤ M := by
  have := C3_add_one_le_C1 M hM
  have := card_class1_add_class3 M
  omega

private lemma two_mul_C3_le (M : ℕ) : 2 * C3 M ≤ M := by
  by_cases hM : M = 0
  · subst hM; simp [C3_zero]
  · have := two_mul_C3_add_one_le (M := M) (by omega); omega

private lemma three_mul_C1_le : ∀ M : ℕ, 3 * C1 M ≤ 2 * M + 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h4 : M < 4
    · interval_cases M
      · simp [C1_zero]
      · rw [C1_rec 1]; simp [C1_zero]
      · rw [C1_rec 2, C1_rec 1]; simp [C1_zero]
      · rw [C1_rec 3, C1_rec 1]; simp [C1_zero]
    · have hih := ih (M / 2) (Nat.div_lt_self (by omega) (by decide))
      rw [C1_rec M]; omega

private lemma card_Idx1_eq : ∀ N : ℕ, 1 ≤ N → (Idx1 N).card = (N + 1) / 3 + 1 := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have hset : Idx1 1 = {1} := by
        ext x
        simp only [Idx1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, divMaxPow_a_one⟩
      rw [hset]; simp
    · have hih := ih (by omega)
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      have hmod := divMaxPow_a_mod_four (n := k + 1) (by omega)
      unfold Idx1
      rw [hIcc, Finset.filter_insert]
      by_cases hm : (k + 1) % 3 = 2
      · rw [if_pos (by rw [hmod, if_pos hm]),
          Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
        change (Idx1 k).card + 1 = (k + 1 + 1) / 3 + 1
        omega
      · rw [if_neg (by rw [hmod, if_neg hm]; omega)]
        change (Idx1 k).card = (k + 1 + 1) / 3 + 1
        omega

private lemma card_Idx1_add_Idx3 (N : ℕ) : (Idx1 N).card + (Idx3 N).card = N := by
  unfold Idx1 Idx3
  have h3 : (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3) =
      (Finset.Icc 1 N).filter (fun n => ¬ ((a n).divMaxPow 2 % 4 = 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hn, hmod⟩; exact ⟨hn, by omega⟩
    · rintro ⟨hn, hne⟩
      have ho := divMaxPow_odd (a_pos hn.1)
      obtain ⟨k, hk⟩ := ho
      exact ⟨hn, by omega⟩
  rw [h3, Finset.card_filter_add_card_filter_not]
  simp

private lemma card_Idx3_ge (N : ℕ) : 2 * ((N - 1) / 3) ≤ (Idx3 N).card := by
  by_cases hN : N = 0
  · subst hN; simp
  · have := card_Idx1_eq N (by omega)
    have := card_Idx1_add_Idx3 N
    omega

private lemma card_Idx1_ge (N : ℕ) : (N - 1) / 3 ≤ (Idx1 N).card := by
  by_cases hN : N = 0
  · subst hN; simp
  · have := card_Idx1_eq N (by omega)
    omega

private lemma order_rank_le_C3 {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x.divMaxPow 2 % 4 = 3)
    (i : Fin S.card) :
    i.1 + 1 ≤ C3 (S.orderEmbOfFin rfl i) := by
  let f := S.orderEmbOfFin rfl
  let sub := (Finset.univ.filter (fun j : Fin S.card => j ≤ i)).image f
  have hsub : sub ⊆ (Finset.Icc 1 (f i)).filter (fun x => x.divMaxPow 2 % 4 = 3) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjle : j ≤ i := (Finset.mem_filter.mp hj).2
    have hmem : f j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hS (f j) hmem).1, f.monotone hjle⟩, (hS (f j) hmem).2⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [Finset.card_image_of_injective _ f.injective]
    have hbi : (Finset.range (i.1 + 1)).attach.image
        (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin S.card)) =
        Finset.univ.filter (fun j : Fin S.card => j ≤ i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact Fin.mk_le_mk.mpr (by omega)
      · intro hle; exact ⟨j.1, by have := Fin.le_def.mp hle; omega, rfl⟩
    rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; exact Subtype.ext this),
      Finset.card_attach, Finset.card_range]
  rw [← hcard_sub]
  exact Finset.card_le_card hsub

private lemma order_rank_le_C1 {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x.divMaxPow 2 % 4 = 1)
    (i : Fin S.card) :
    i.1 + 1 ≤ C1 (S.orderEmbOfFin rfl i) := by
  let f := S.orderEmbOfFin rfl
  let sub := (Finset.univ.filter (fun j : Fin S.card => j ≤ i)).image f
  have hsub : sub ⊆ (Finset.Icc 1 (f i)).filter (fun x => x.divMaxPow 2 % 4 = 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjle : j ≤ i := (Finset.mem_filter.mp hj).2
    have hmem : f j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hS (f j) hmem).1, f.monotone hjle⟩, (hS (f j) hmem).2⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [Finset.card_image_of_injective _ f.injective]
    have hbi : (Finset.range (i.1 + 1)).attach.image
        (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin S.card)) =
        Finset.univ.filter (fun j : Fin S.card => j ≤ i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact Fin.mk_le_mk.mpr (by omega)
      · intro hle; exact ⟨j.1, by have := Fin.le_def.mp hle; omega, rfl⟩
    rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; exact Subtype.ext this),
      Finset.card_attach, Finset.card_range]
  rw [← hcard_sub]
  exact Finset.card_le_card hsub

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

private lemma le_of_sq_le_sq {x y : ℕ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

private lemma sum_sqrt_class3_ind :
    ∀ k : ℕ, ∀ f : Fin k → ℕ,
      (∀ i : Fin k, 2 * (i.1 + 1) + 1 < (f i) ^ 2) →
      8 * k ^ 3 ≤ 9 * (∑ i : Fin k, f i) ^ 2 := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ m ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc]
    set S := ∑ i : Fin m, f i.castSucc
    set s := f (Fin.last m) with hsdef
    have hS : 8 * m ^ 3 ≤ 9 * S ^ 2 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hs : 2 * m + 4 ≤ s ^ 2 := by
      have hfm := hf (Fin.last m)
      simp only [Fin.val_last] at hfm
      rw [← hsdef] at hfm
      omega
    by_cases hm : m = 0
    · subst hm
      have hsq : s ^ 2 ≤ (S + s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · have hcross_sq : (24 * m ^ 2 + 6 * m) ^ 2 ≤ (18 * S * s) ^ 2 := by
        have h1 : 36 * (8 * m ^ 3) * (2 * m + 4) ≤ 36 * (9 * S ^ 2) * s ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 36 hS) hs
        have h2 : 36 * (9 * S ^ 2) * s ^ 2 = (18 * S * s) ^ 2 := by ring
        have h3 : (24 * m ^ 2 + 6 * m) ^ 2 ≤ 36 * (8 * m ^ 3) * (2 * m + 4) := by
          have hm1 : 1 ≤ m := by omega
          have hm23 : m ^ 2 ≤ m ^ 3 := by nlinarith
          nlinarith
        omega
      have hcross : 24 * m ^ 2 + 6 * m ≤ 18 * S * s := le_of_sq_le_sq hcross_sq
      nlinarith

private lemma sum_sqrt_class1_ind :
    ∀ k : ℕ, ∀ f : Fin k → ℕ,
      (∀ i : Fin k, 3 * (i.1 + 1) < 2 * (f i) ^ 2 + 2) →
      6 * k ^ 3 ≤ 9 * (∑ i : Fin k, f i) ^ 2 := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ m ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc]
    set S := ∑ i : Fin m, f i.castSucc
    set s := f (Fin.last m) with hsdef
    have hS : 6 * m ^ 3 ≤ 9 * S ^ 2 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hs2 : 3 * m + 2 ≤ 2 * s ^ 2 := by
      have hfm := hf (Fin.last m)
      simp only [Fin.val_last] at hfm
      rw [← hsdef] at hfm
      omega
    by_cases hm : m = 0
    · subst hm
      have h1 : 1 ≤ s ^ 2 := by omega
      have hsq : s ^ 2 ≤ (S + s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · have hcross_sq : (18 * m ^ 2 + 5 * m) ^ 2 ≤ (18 * S * s) ^ 2 := by
        have h1 : 18 * (6 * m ^ 3) * (3 * m + 2) ≤ 18 * (9 * S ^ 2) * (2 * s ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 18 hS) hs2
        have h2 : 18 * (9 * S ^ 2) * (2 * s ^ 2) = (18 * S * s) ^ 2 := by ring
        have h3 : (18 * m ^ 2 + 5 * m) ^ 2 ≤ 18 * (6 * m ^ 3) * (3 * m + 2) := by
          have hm1 : 1 ≤ m := by omega
          have hm23 : m ^ 2 ≤ m ^ 3 := by nlinarith
          nlinarith
        omega
      have hcross : 18 * m ^ 2 + 5 * m ≤ 18 * S * s := le_of_sq_le_sq hcross_sq
      nlinarith

private lemma ray_prefix_in_Icc {N n e u : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hu : Odd u) (ha : a n = 2 ^ e * u) :
    ∀ j : ℕ, j ≤ e → ∃ m ∈ Finset.Icc 1 N, a m = 2 ^ j * u := by
  intro j hj
  by_cases hje : j = e
  · subst hje; exact ⟨n, Finset.mem_Icc.mpr ⟨hn1, hnN⟩, ha⟩
  · have hjlt : j < e := by omega
    have hu_pos : 0 < u := hu.pos
    have hpos_j : 0 < 2 ^ j * u := Nat.mul_pos (by positivity) hu_pos
    by_cases hn_small : n ≤ 3
    · interval_cases n
      · rw [a_one] at ha
        have he0 : e = 0 := by
          by_contra hne
          have : 2 ≤ 2 ^ e := Nat.le_self_pow hne 2
          nlinarith
        omega
      · rw [a_two] at ha
        have hdm := (congrArg (fun z => z.divMaxPow 2) ha).trans (odd_divMaxPow_pow e u hu)
        have hu1 : u = 1 := by
          have h2 : (2 : ℕ).divMaxPow 2 = 1 := by simp
          omega
        subst hu1
        have he1 : e = 1 := by
          have h2e : 2 ^ e = 2 := by simpa using ha.symm
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h0 | h2
          · have : e = 0 := by omega
            subst this; norm_num at h2e
          · have : 4 ≤ 2 ^ e := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [a_one]; ring⟩
      · rw [a_three] at ha
        have he0 : e = 0 := by
          by_contra hne
          have hdvd : 2 ∣ 2 ^ e * u := dvd_mul_of_dvd_left (dvd_pow_self 2 hne) u
          rw [← ha] at hdvd; omega
        omega
    · have hmem : a n ∈ terms (n - 3) := mem_terms_iff_exists_a.mpr ⟨n, hn1, by omega, rfl⟩
      have heq : a n = 2 ^ (e - j) * (2 ^ j * u) := by
        rw [ha, ← mul_assoc, ← pow_add, show e - j + j = e by omega]
      rw [heq] at hmem
      have hdown : 2 ^ j * u ∈ terms (n - 3) := drop_twos (n - 3) (2 ^ j * u) (e - j) hpos_j hmem
      obtain ⟨m, hm1, hmle, ham⟩ := mem_terms_iff_exists_a.mp hdown
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ham⟩

private lemma card_OddIdx1_eq_S1 (N : ℕ) : (OddIdx1 N).card = (S1 N).card := by
  have himg : (OddIdx1 N).image a = S1 N := by
    ext u
    simp only [OddIdx1, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨⟨hn1, hnN⟩, ho, hmod⟩, rfl⟩
      exact ⟨⟨n, ⟨hn1, hnN⟩, divMaxPow_of_odd ho⟩, hmod⟩
    · rintro ⟨⟨n, ⟨hn1, hnN⟩, rfl⟩, hmod⟩
      have hpos := a_pos hn1
      have ho := divMaxPow_odd hpos
      have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
      obtain ⟨m, hmI, ham⟩ := ray_prefix_in_Icc hn1 hnN ho hspec.symm 0 (Nat.zero_le _)
      simp only [pow_zero, one_mul] at ham
      exact ⟨m, ⟨Finset.mem_Icc.mp hmI, ham.symm ▸ ho, ham.symm ▸ hmod⟩, ham⟩
  rw [← himg]
  refine (Finset.card_image_of_injOn ?_).symm
  intro i hi j hj hij
  exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij

private lemma card_OddIdx3_eq_S3 (N : ℕ) : (OddIdx3 N).card = (S3 N).card := by
  have himg : (OddIdx3 N).image a = S3 N := by
    ext u
    simp only [OddIdx3, S3, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨⟨hn1, hnN⟩, ho, hmod⟩, rfl⟩
      exact ⟨⟨n, ⟨hn1, hnN⟩, divMaxPow_of_odd ho⟩, hmod⟩
    · rintro ⟨⟨n, ⟨hn1, hnN⟩, rfl⟩, hmod⟩
      have hpos := a_pos hn1
      have ho := divMaxPow_odd hpos
      have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
      obtain ⟨m, hmI, ham⟩ := ray_prefix_in_Icc hn1 hnN ho hspec.symm 0 (Nat.zero_le _)
      simp only [pow_zero, one_mul] at ham
      exact ⟨m, ⟨Finset.mem_Icc.mp hmI, ham.symm ▸ ho, ham.symm ▸ hmod⟩, ham⟩
  rw [← himg]
  refine (Finset.card_image_of_injOn ?_).symm
  intro i hi j hj hij
  exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij

private lemma ray_vals_eq_range {N u : ℕ} (hu : Odd u) :
    (Ray N u).image (fun n => padicValNat 2 (a n)) = Finset.range (Ray N u).card := by
  let V := (Ray N u).image (fun n => padicValNat 2 (a n))
  have hinj : Set.InjOn (fun n => padicValNat 2 (a n)) (Ray N u : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨hiI, hiu⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjI, hju⟩ := Finset.mem_filter.mp hj
    dsimp only at hij
    have ha_eq : a i = a j := by
      rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a i),
        ← Nat.pow_padicValNat_mul_divMaxPow 2 (a j), hiu, hju, hij]
    exact injection i j (Finset.mem_Icc.mp hiI).1 (Finset.mem_Icc.mp hjI).1 ha_eq
  have hVcard : V.card = (Ray N u).card := Finset.card_image_of_injOn hinj
  have hdown : ∀ e ∈ V, ∀ j < e, j ∈ V := by
    intro e he j hj
    obtain ⟨n, hnR, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hnI, hnu⟩ := Finset.mem_filter.mp hnR
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    rw [hnu] at hspec
    obtain ⟨m, hmI, ham⟩ :=
      ray_prefix_in_Icc (Finset.mem_Icc.mp hnI).1 (Finset.mem_Icc.mp hnI).2 hu hspec.symm j hj.le
    have hmu : (a m).divMaxPow 2 = u := by rw [ham]; exact odd_divMaxPow_pow j u hu
    have hmv : padicValNat 2 (a m) = j := by
      have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
      rw [ham, padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd h2, add_zero]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hmI, hmu⟩, hmv⟩
  have hsub : V ⊆ Finset.range V.card := by
    intro e he
    rw [Finset.mem_range]
    by_contra! hge
    have hrsub : Finset.range (V.card + 1) ⊆ V := by
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      by_cases hje : j = e
      · rwa [hje]
      · exact hdown e he j (by omega)
    have hle := Finset.card_le_card hrsub
    rw [Finset.card_range] at hle
    omega
  rw [← hVcard]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

private lemma sum_two_pow_add_one (h : ℕ) :
    (∑ j ∈ Finset.range h, 2 ^ j) + 1 = 2 ^ h := by
  induction h with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma two_pow_tangent (q h : ℕ) :
    2 ^ q * (h + 1) ≤ 2 ^ h + 2 ^ q * q := by
  by_cases hle : h ≤ q
  · by_cases heq : h = q
    · subst heq; ring_nf; omega
    · have h1 : h + 1 ≤ q := by omega
      have h2 : 2 ^ q * (h + 1) ≤ 2 ^ q * q := Nat.mul_le_mul_left _ h1
      exact h2.trans (Nat.le_add_left _ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ h)
    have hind : ∀ d : ℕ, 2 ^ q * (d + 1) ≤ 2 ^ (q + d) := by
      intro d
      induction d with
      | zero => simp
      | succ k ih =>
        rw [show q + (k + 1) = (q + k) + 1 by omega, pow_succ]
        have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        have hk : 2 ^ q ≤ 2 ^ q * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith
    have := hind d
    nlinarith

private lemma ray_sqrt_convex (N u q : ℕ) (hu : Odd u) :
    2 ^ q * (Ray N u).card ≤ 2 * (∑ n ∈ Ray N u, Nat.sqrt (a n)) + 2 + 2 ^ q * (2 * q) := by
  let c := (Ray N u).card
  let h := c / 2
  have hsum_eq : ∑ n ∈ Ray N u, Nat.sqrt (a n) =
      ∑ e ∈ Finset.range c, Nat.sqrt (2 ^ e * u) := by
    have hinj : Set.InjOn (fun n => padicValNat 2 (a n)) (Ray N u : Set ℕ) := by
      intro i hi j hj hij
      obtain ⟨hiI, hiu⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjI, hju⟩ := Finset.mem_filter.mp hj
      dsimp only at hij
      have ha_eq : a i = a j := by
        rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a i),
          ← Nat.pow_padicValNat_mul_divMaxPow 2 (a j), hiu, hju, hij]
      exact injection i j (Finset.mem_Icc.mp hiI).1 (Finset.mem_Icc.mp hjI).1 ha_eq
    have h1 : ∑ e ∈ (Ray N u).image (fun n => padicValNat 2 (a n)), Nat.sqrt (2 ^ e * u) =
        ∑ n ∈ Ray N u, Nat.sqrt (2 ^ padicValNat 2 (a n) * u) :=
      Finset.sum_image hinj
    rw [ray_vals_eq_range hu] at h1
    rw [h1]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnu := (Finset.mem_filter.mp hn).2
    rw [← hnu, Nat.pow_padicValNat_mul_divMaxPow 2 (a n)]
  have hsub : (Finset.range h).image (fun j => 2 * j) ⊆ Finset.range c := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  have hsum_ge : 2 ^ h ≤ (∑ n ∈ Ray N u, Nat.sqrt (a n)) + 1 := by
    have hle1 : ∑ j ∈ Finset.range h, 2 ^ j ≤
        ∑ e ∈ (Finset.range h).image (fun j => 2 * j), Nat.sqrt (2 ^ e * u) := by
      rw [Finset.sum_image (fun a _ b _ heq => by omega)]
      refine Finset.sum_le_sum (fun j _ => ?_)
      apply Nat.le_sqrt.mpr
      have hsq : 2 ^ j * 2 ^ j = 2 ^ (2 * j) := by rw [← pow_add, two_mul]
      rw [hsq]
      exact Nat.le_mul_of_pos_right _ hu.pos
    have hle2 : ∑ e ∈ (Finset.range h).image (fun j => 2 * j), Nat.sqrt (2 ^ e * u) ≤
        ∑ e ∈ Finset.range c, Nat.sqrt (2 ^ e * u) :=
      Finset.sum_le_sum_of_subset hsub
    have hpow := sum_two_pow_add_one h
    rw [hsum_eq]
    omega
  have htan := two_pow_tangent q h
  have hc_le : c ≤ 2 * h + 2 := by dsimp only [h]; omega
  have hmul : 2 ^ q * c ≤ 2 ^ q * (2 * h + 2) := Nat.mul_le_mul_left _ hc_le
  nlinarith

end Helpers

/-- **Unconditional Class-3 `L^(1/2)` Square-Root Moment Lower Bound**:
`8 * (Idx3 N).card ^ 3 ≤ 9 * (∑ n ∈ Idx3 N, (Nat.sqrt (a n) + 1)) ^ 2` for every `N : ℕ`. -/
theorem unconditional_class3_sqrt_moment_lower (N : ℕ) :
    8 * (Idx3 N).card ^ 3 ≤ 9 * (∑ n ∈ Idx3 N, (Nat.sqrt (a n) + 1)) ^ 2 := by
  let S := (Idx3 N).image a
  have hinj : Set.InjOn a (Idx3 N : Set ℕ) := by
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij
  have hScard : S.card = (Idx3 N).card := Finset.card_image_of_injOn hinj
  have hSsum : ∑ x ∈ S, (Nat.sqrt x + 1) = ∑ n ∈ Idx3 N, (Nat.sqrt (a n) + 1) :=
    Finset.sum_image hinj
  have hSprop : ∀ x ∈ S, 1 ≤ x ∧ x.divMaxPow 2 % 4 = 3 := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnI, hmod3⟩ := Finset.mem_filter.mp hn
    exact ⟨a_pos (Finset.mem_Icc.mp hnI).1, hmod3⟩
  rw [← hScard, ← hSsum, sum_eq_sum_orderEmb_f S (fun x => Nat.sqrt x + 1)]
  apply sum_sqrt_class3_ind S.card (fun i => Nat.sqrt (S.orderEmbOfFin rfl i) + 1)
  intro i
  have hr := order_rank_le_C3 hSprop i
  have hpos := (hSprop _ (Finset.orderEmbOfFin_mem S rfl i)).1
  have hC3 := two_mul_C3_add_one_le hpos
  have hsq : S.orderEmbOfFin rfl i < (Nat.sqrt (S.orderEmbOfFin rfl i) + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt _
  omega

/-- **Unconditional Class-1 Zero-Log `L^(1/2)` Square-Root Moment Lower Bound**:
`6 * (Idx1 N).card ^ 3 ≤ 9 * (∑ n ∈ Idx1 N, (Nat.sqrt (a n) + 1)) ^ 2` for every `N : ℕ`. -/
theorem unconditional_class1_sqrt_moment_lower (N : ℕ) :
    6 * (Idx1 N).card ^ 3 ≤ 9 * (∑ n ∈ Idx1 N, (Nat.sqrt (a n) + 1)) ^ 2 := by
  let S := (Idx1 N).image a
  have hinj : Set.InjOn a (Idx1 N : Set ℕ) := by
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij
  have hScard : S.card = (Idx1 N).card := Finset.card_image_of_injOn hinj
  have hSsum : ∑ x ∈ S, (Nat.sqrt x + 1) = ∑ n ∈ Idx1 N, (Nat.sqrt (a n) + 1) :=
    Finset.sum_image hinj
  have hSprop : ∀ x ∈ S, 1 ≤ x ∧ x.divMaxPow 2 % 4 = 1 := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnI, hmod1⟩ := Finset.mem_filter.mp hn
    exact ⟨a_pos (Finset.mem_Icc.mp hnI).1, hmod1⟩
  rw [← hScard, ← hSsum, sum_eq_sum_orderEmb_f S (fun x => Nat.sqrt x + 1)]
  apply sum_sqrt_class1_ind S.card (fun i => Nat.sqrt (S.orderEmbOfFin rfl i) + 1)
  intro i
  have hr := order_rank_le_C1 hSprop i
  have hC1 := three_mul_C1_le (S.orderEmbOfFin rfl i)
  have hsq : S.orderEmbOfFin rfl i < (Nat.sqrt (S.orderEmbOfFin rfl i) + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt _
  omega

/-- **Unconditional Zero-Log `L^(1/2)` Total Moment Lower Bound Beating the Permutation Floor**:
for every `N : ℕ`,
`109 * ((N - 1) / 3) ^ 3 ≤ 9 * (∑ n ∈ Finset.Icc 1 N, (Nat.sqrt (a n) + 1)) ^ 2`,
strictly beating the trivial permutation floor `108 * q ^ 3` (`4/9 * (3q)^3`) with zero logs. -/
theorem unconditional_total_sqrt_moment_beats_permutation (N : ℕ) :
    109 * ((N - 1) / 3) ^ 3 ≤
      9 * (∑ n ∈ Finset.Icc 1 N, (Nat.sqrt (a n) + 1)) ^ 2 := by
  set q := (N - 1) / 3
  set A := ∑ n ∈ Idx3 N, (Nat.sqrt (a n) + 1)
  set B := ∑ n ∈ Idx1 N, (Nat.sqrt (a n) + 1)
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (Nat.sqrt (a n) + 1) = B + A := by
    dsimp only [A, B, Idx1, Idx3]
    have h3 : (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3) =
        (Finset.Icc 1 N).filter (fun n => ¬ ((a n).divMaxPow 2 % 4 = 1)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hn, hmod⟩; exact ⟨hn, by omega⟩
      · rintro ⟨hn, hne⟩
        have ho := divMaxPow_odd (a_pos hn.1)
        obtain ⟨k, hk⟩ := ho
        exact ⟨hn, by omega⟩
    rw [h3, Finset.sum_filter_add_sum_filter_not]
  have hA : 64 * q ^ 3 ≤ 9 * A ^ 2 := by
    have h3 : 8 * (Idx3 N).card ^ 3 ≤ 9 * A ^ 2 := unconditional_class3_sqrt_moment_lower N
    have hq3 : (2 * q) ^ 3 ≤ (Idx3 N).card ^ 3 := Nat.pow_le_pow_left (card_Idx3_ge N) 3
    have hmul : 64 * q ^ 3 = 8 * (2 * q) ^ 3 := by ring
    nlinarith
  have hB : 6 * q ^ 3 ≤ 9 * B ^ 2 := by
    have h1 : 6 * (Idx1 N).card ^ 3 ≤ 9 * B ^ 2 := unconditional_class1_sqrt_moment_lower N
    have hq1 : q ^ 3 ≤ (Idx1 N).card ^ 3 := Nat.pow_le_pow_left (card_Idx1_ge N) 3
    nlinarith
  have hAB_sq : (39 * q ^ 3) ^ 2 ≤ (18 * A * B) ^ 2 := by
    have h1 : 4 * (64 * q ^ 3) * (6 * q ^ 3) ≤ 4 * (9 * A ^ 2) * (9 * B ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA) hB
    have h2 : 4 * (9 * A ^ 2) * (9 * B ^ 2) = (18 * A * B) ^ 2 := by ring
    have h3 : (39 * q ^ 3) ^ 2 ≤ 4 * (64 * q ^ 3) * (6 * q ^ 3) := by
      have : (39 * q ^ 3) ^ 2 = 1521 * (q ^ 3) ^ 2 := by ring
      have : 4 * (64 * q ^ 3) * (6 * q ^ 3) = 1536 * (q ^ 3) ^ 2 := by ring
      nlinarith
    omega
  have hAB : 39 * q ^ 3 ≤ 18 * A * B := le_of_sq_le_sq hAB_sq
  rw [hsplit]
  nlinarith

/-- **Unconditional Quantile Tail Lower Bound**:
for every `N, M : ℕ`, `2 * ((N - 1) / 3) ≤ |{n ∈ [1, N] : M < a n}| + M / 2`. -/
theorem unconditional_quantile_tail_lower (N M : ℕ) :
    2 * ((N - 1) / 3) ≤ ((Finset.Icc 1 N).filter (fun n => M < a n)).card + M / 2 := by
  have hsplit : (Idx3 N).card =
      ((Idx3 N).filter (fun n => a n ≤ M)).card + ((Idx3 N).filter (fun n => ¬ (a n ≤ M))).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hle : ((Idx3 N).filter (fun n => a n ≤ M)).card ≤ C3 M := by
    have hsub : ((Idx3 N).filter (fun n => a n ≤ M)).image a ⊆
        (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3) := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hn3, hleM⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, hmod3⟩ := Finset.mem_filter.mp hn3
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a_pos (Finset.mem_Icc.mp hnI).1, hleM⟩, hmod3⟩
    have hinj : (((Idx3 N).filter (fun n => a n ≤ M)).image a).card =
        ((Idx3 N).filter (fun n => a n ≤ M)).card := by
      apply Finset.card_image_of_injOn
      intro i hi j hj hij
      exact injection i j
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1 hij
    rw [← hinj]
    exact Finset.card_le_card hsub
  have hgt_sub : (Idx3 N).filter (fun n => ¬ (a n ≤ M)) ⊆
      (Finset.Icc 1 N).filter (fun n => M < a n) := by
    intro n hn
    obtain ⟨hn3, hnot⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn3).1, by omega⟩
  have hgt_le := Finset.card_le_card hgt_sub
  have hC3 := two_mul_C3_le M
  have h3 := card_Idx3_ge N
  omega

/-- **Unconditional `4/5`-Threshold Tail Excess** (`≥ 26.67%` vs permutation `20%`):
`4 * N ≤ 15 * |{n ∈ [1, N] : 4 * N < 5 * a n}| + 30`. -/
theorem unconditional_tail_above_four_fifths_N (N : ℕ) :
    4 * N ≤ 15 * ((Finset.Icc 1 N).filter (fun n => 4 * N < 5 * a n)).card + 30 := by
  have h := unconditional_quantile_tail_lower N (4 * N / 5)
  have hsub : (Finset.Icc 1 N).filter (fun n => 4 * N / 5 < a n) ⊆
      (Finset.Icc 1 N).filter (fun n => 4 * N < 5 * a n) := by
    intro n hn
    obtain ⟨hnI, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnI, by omega⟩
  have hc := Finset.card_le_card hsub
  omega

/-- **Unconditional `6/5`-Threshold Tail Excess** (`≥ 6.67%` exceed `1.2 * N`, vs permutation `0%`):
`N ≤ 15 * |{n ∈ [1, N] : 6 * N < 5 * a n}| + 30`. -/
theorem unconditional_tail_above_six_fifths_N (N : ℕ) :
    N ≤ 15 * ((Finset.Icc 1 N).filter (fun n => 6 * N < 5 * a n)).card + 30 := by
  have h := unconditional_quantile_tail_lower N (6 * N / 5)
  have hsub : (Finset.Icc 1 N).filter (fun n => 6 * N / 5 < a n) ⊆
      (Finset.Icc 1 N).filter (fun n => 6 * N < 5 * a n) := by
    intro n hn
    obtain ⟨hnI, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnI, by omega⟩
  have hc := Finset.card_le_card hsub
  omega

/-- **Unconditional Quantile-to-Actual-Odd Forcing (Both Mod-4 Classes)**:
for every `N : ℕ` and threshold `B ≥ 1`, letting `Out := (Finset.Icc 1 N).filter (fun n => B < a n)`:
`(Idx1 N).card ≤ Out.card + (Nat.log 2 B + 1) * (OddIdx1 N).card` AND
`(Idx3 N).card ≤ Out.card + (Nat.log 2 B + 1) * (OddIdx3 N).card`. -/
theorem unconditional_quantile_forces_actual_odd_both_classes (N B : ℕ) :
    let Out := (Finset.Icc 1 N).filter (fun n => B < a n)
    (Idx1 N).card ≤ Out.card + (Nat.log 2 B + 1) * (OddIdx1 N).card ∧
    (Idx3 N).card ≤ Out.card + (Nat.log 2 B + 1) * (OddIdx3 N).card := by
  dsimp only
  let Out := (Finset.Icc 1 N).filter (fun n => B < a n)
  have hclass : ∀ r : ℕ, (r = 1 ∨ r = 3) →
      let IdxR := (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = r)
      let SR := ((Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)).filter (fun u => u % 4 = r)
      IdxR.card ≤ Out.card + (Nat.log 2 B + 1) * SR.card := by
    intro r _
    dsimp only
    let IdxR := (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = r)
    let SR := ((Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)).filter (fun u => u % 4 = r)
    let Good := IdxR.filter (fun n => a n ≤ B)
    have hsplit : IdxR.card = Good.card + (IdxR.filter (fun n => ¬ (a n ≤ B))).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hbad_le : (IdxR.filter (fun n => ¬ (a n ≤ B))).card ≤ Out.card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hnR, hnot⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnR).1, by omega⟩
    let target := SR ×ˢ Finset.range (Nat.log 2 B + 1)
    have hgood_le : Good.card ≤ target.card := by
      apply Finset.card_le_card_of_injOn (fun n => ((a n).divMaxPow 2, padicValNat 2 (a n)))
      · intro n hn
        obtain ⟨hnR, hleB⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnI, hmod⟩ := Finset.mem_filter.mp hnR
        have hpos := a_pos (Finset.mem_Icc.mp hnI).1
        have hmemS : (a n).divMaxPow 2 ∈ SR :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, hnI, rfl⟩, hmod⟩
        have hpow_le : 2 ^ padicValNat 2 (a n) ≤ B := by
          have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
          have hdm_pos : 1 ≤ (a n).divMaxPow 2 := (divMaxPow_odd hpos).pos
          have h1 : 2 ^ padicValNat 2 (a n) ≤ 2 ^ padicValNat 2 (a n) * (a n).divMaxPow 2 :=
            Nat.le_mul_of_pos_right _ hdm_pos
          omega
        have hv_lt : padicValNat 2 (a n) < Nat.log 2 B + 1 := by
          have := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow_le
          omega
        exact Finset.mem_product.mpr ⟨hmemS, Finset.mem_range.mpr hv_lt⟩
      · intro n1 hn1 n2 hn2 heq
        have hn1I := (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1
        have hn2I := (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).1
        dsimp only at heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        have ha_eq : a n1 = a n2 := by
          rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a n1),
            ← Nat.pow_padicValNat_mul_divMaxPow 2 (a n2), h1, h2]
        exact injection n1 n2 (Finset.mem_Icc.mp hn1I).1 (Finset.mem_Icc.mp hn2I).1 ha_eq
    have htc : target.card = (Nat.log 2 B + 1) * SR.card := by
      simp [target, Finset.card_product, mul_comm]
    change IdxR.card ≤ Out.card + (Nat.log 2 B + 1) * SR.card
    omega
  constructor
  · rw [card_OddIdx1_eq_S1]; exact hclass 1 (Or.inl rfl)
  · rw [card_OddIdx3_eq_S3]; exact hclass 3 (Or.inr rfl)

/-- **Unconditional `7/10`-Quantile Forces `Ω(N / log N)` Actual Odd Terms in Both Classes**:
if at most `3/10` of `a 1, ..., a N` exceed `N ^ k` (allowing `30%` arbitrary super-exponential
outliers), then BOTH `(OddIdx1 N).card` and `(OddIdx3 N).card` are `Ω(N / (k * log N))`. -/
theorem unconditional_7_10_quantile_forces_actual_odd {N k : ℕ} (hN : 1 ≤ N)
    (hquant : 10 * ((Finset.Icc 1 N).filter (fun n => N ^ k < a n)).card ≤ 3 * N) :
    N ≤ 30 * (k * (Nat.log 2 N + 1) + 1) * (OddIdx1 N).card ∧
    11 * N ≤ 30 * (k * (Nat.log 2 N + 1) + 1) * (OddIdx3 N).card + 60 := by
  have ⟨h1, h3⟩ := unconditional_quantile_forces_actual_odd_both_classes N (N ^ k)
  have hlog : Nat.log 2 (N ^ k) ≤ k * (Nat.log 2 N + 1) := by
    have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hpow : N ^ k < 2 ^ (k * (Nat.log 2 N + 1) + 1) := by
      calc N ^ k ≤ (2 ^ (Nat.log 2 N + 1)) ^ k := Nat.pow_le_pow_left hlt.le k
        _ = 2 ^ (k * (Nat.log 2 N + 1)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (k * (Nat.log 2 N + 1) + 1) :=
            Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    have hne : N ^ k ≠ 0 := by positivity
    have := Nat.log_lt_of_lt_pow hne hpow
    omega
  have hk1 := card_Idx1_eq N hN
  have hk3 := card_Idx3_ge N
  have h1' : (Idx1 N).card ≤ ((Finset.Icc 1 N).filter (fun n => N ^ k < a n)).card +
      (k * (Nat.log 2 N + 1) + 1) * (OddIdx1 N).card :=
    h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have h3' : (Idx3 N).card ≤ ((Finset.Icc 1 N).filter (fun n => N ^ k < a n)).card +
      (k * (Nat.log 2 N + 1) + 1) * (OddIdx3 N).card :=
    h3.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hm1 : 30 * ((k * (Nat.log 2 N + 1) + 1) * (OddIdx1 N).card) =
      30 * (k * (Nat.log 2 N + 1) + 1) * (OddIdx1 N).card := by ring
  have hm3 : 30 * ((k * (Nat.log 2 N + 1) + 1) * (OddIdx3 N).card) =
      30 * (k * (Nat.log 2 N + 1) + 1) * (OddIdx3 N).card := by ring
  constructor <;> omega

/-- **Unconditional `L^(1/2)` Dyadic-Ray Exponential Convexity**:
for every `N, q : ℕ`,
`2 ^ q * (Idx1 N).card ≤ 2 * (∑ n ∈ Idx1 N, Nat.sqrt (a n)) + 2 * (OddIdx1 N).card + 2 ^ q * (2 * q) * (OddIdx1 N).card`
and similarly for `Idx3 N` / `OddIdx3 N`. -/
theorem unconditional_sqrt_ray_convexity (N q : ℕ) :
    (2 ^ q * (Idx1 N).card ≤
      2 * (∑ n ∈ Idx1 N, Nat.sqrt (a n)) + 2 * (OddIdx1 N).card +
        2 ^ q * (2 * q) * (OddIdx1 N).card) ∧
    (2 ^ q * (Idx3 N).card ≤
      2 * (∑ n ∈ Idx3 N, Nat.sqrt (a n)) + 2 * (OddIdx3 N).card +
        2 ^ q * (2 * q) * (OddIdx3 N).card) := by
  have hclass : ∀ r : ℕ,
      let IdxR := (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = r)
      let SR := ((Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)).filter (fun u => u % 4 = r)
      2 ^ q * IdxR.card ≤
        2 * (∑ n ∈ IdxR, Nat.sqrt (a n)) + 2 * SR.card + 2 ^ q * (2 * q) * SR.card := by
    intro r
    dsimp only
    let IdxR := (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = r)
    let SR := ((Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)).filter (fun u => u % 4 = r)
    have hpart_card : IdxR.card = ∑ u ∈ SR, (Ray N u).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := IdxR) (t := SR)
        (f := fun n => (a n).divMaxPow 2) (fun n hn => by
          obtain ⟨hnI, hmod⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, hnI, rfl⟩, hmod⟩)
      rw [hfib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hmodu := (Finset.mem_filter.mp hu).2
      congr 1
      ext n
      simp only [IdxR, Ray, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnI, _⟩, rfl⟩; exact ⟨hnI, rfl⟩
      · rintro ⟨hnI, rfl⟩; exact ⟨⟨hnI, hmodu⟩, rfl⟩
    have hpart_sum : ∑ n ∈ IdxR, Nat.sqrt (a n) =
        ∑ u ∈ SR, ∑ n ∈ Ray N u, Nat.sqrt (a n) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := IdxR) (t := SR)
        (g := fun n => (a n).divMaxPow 2) (f := fun n => Nat.sqrt (a n)) (fun n hn => by
          obtain ⟨hnI, hmod⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, hnI, rfl⟩, hmod⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hmodu := (Finset.mem_filter.mp hu).2
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [IdxR, Ray, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnI, _⟩, rfl⟩; exact ⟨hnI, rfl⟩
      · rintro ⟨hnI, rfl⟩; exact ⟨⟨hnI, hmodu⟩, rfl⟩
    have hsum_ineq : ∑ u ∈ SR, (2 ^ q * (Ray N u).card) ≤
        ∑ u ∈ SR, (2 * (∑ n ∈ Ray N u, Nat.sqrt (a n)) + 2 + 2 ^ q * (2 * q)) := by
      refine Finset.sum_le_sum (fun u hu => ?_)
      obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
      exact ray_sqrt_convex N ((a n).divMaxPow 2) q (divMaxPow_odd (a_pos (Finset.mem_Icc.mp hnI).1))
    rw [← Finset.mul_sum, ← hpart_card, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← hpart_sum, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_comm SR.card 2, mul_comm SR.card (2 ^ q * (2 * q))] at hsum_ineq
    exact hsum_ineq
  constructor
  · rw [card_OddIdx1_eq_S1]; exact hclass 1
  · rw [card_OddIdx3_eq_S3]; exact hclass 3

/-- **Unconditional `L^(1/2)` Sum Bound Forces `Ω(N / M)` Actual Odd Terms in Both Classes**:
if `∑_{n=1}^N Nat.sqrt (a n) ≤ 2 ^ M`, then
`(Idx1 N).card ≤ (2 * M + 5) * (OddIdx1 N).card + 1` AND
`(Idx3 N).card ≤ (2 * M + 5) * (OddIdx3 N).card + 1`. -/
theorem unconditional_sqrt_sum_forces_actual_odd {N M : ℕ}
    (hsum : ∑ n ∈ Finset.Icc 1 N, Nat.sqrt (a n) ≤ 2 ^ M) :
    (Idx1 N).card ≤ (2 * M + 5) * (OddIdx1 N).card + 1 ∧
    (Idx3 N).card ≤ (2 * M + 5) * (OddIdx3 N).card + 1 := by
  have ⟨h1, h3⟩ := unconditional_sqrt_ray_convexity N (M + 2)
  have hs1 : ∑ n ∈ Idx1 N, Nat.sqrt (a n) ≤ 2 ^ M :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum
  have hs3 : ∑ n ∈ Idx3 N, Nat.sqrt (a n) ≤ 2 ^ M :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum
  have hpow2 : 2 ≤ 2 ^ (M + 2) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2M : 2 * 2 ^ M ≤ 2 ^ (M + 2) := by
    rw [show M + 2 = M + 1 + 1 by omega, pow_succ, pow_succ]; omega
  constructor
  · have hmul : 2 ^ (M + 2) * (Idx1 N).card ≤
        2 ^ (M + 2) * ((2 * M + 5) * (OddIdx1 N).card + 1) := by
      have h2s : 2 * (OddIdx1 N).card ≤ 2 ^ (M + 2) * (OddIdx1 N).card :=
        Nat.mul_le_mul_right _ hpow2
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · have hmul : 2 ^ (M + 2) * (Idx3 N).card ≤
        2 ^ (M + 2) * ((2 * M + 5) * (OddIdx3 N).card + 1) := by
      have h2s : 2 * (OddIdx3 N).card ≤ 2 ^ (M + 2) * (OddIdx3 N).card :=
        Nat.mul_le_mul_right _ hpow2
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end OMA.Odd266.UnconditionalMomentAndQuantileBounds
