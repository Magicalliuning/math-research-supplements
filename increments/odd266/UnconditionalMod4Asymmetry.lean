import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Mod-4 Asymmetry: `4/3` Max-Term Bound, `1/6` Surplus/Deficit, `3/2` Cover Time, and Sharp `5/9 N^2` Prefix Sum

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

Because OEIS A266191 allocates `2/3` of its indices (`n ≥ 2, n % 3 ≠ 2`) to integers whose odd
part is `≡ 3 (mod 4)` while at most `1/2` of `{1, ..., M}` has odd part `≡ 3 (mod 4)` (in fact,
strictly less than `M / 2` for every `M ≥ 1` with **zero error term**), the sequence suffers a
permanent, unconditional macroscopic drift away from the identity permutation.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only):

1. **Exact Zero-Error Mod-4 Domination (`two_mul_C3_add_one_le`)**:
   For every `M ≥ 1`, letting `C1 M` and `C3 M` be the counts of `x ∈ {1, ..., M}` with
   `x.divMaxPow 2 % 4 = 1` and `3`,
   - `C1 M + C3 M = M`,
   - `2 * C3 M + 1 ≤ M` (exact strict domination, zero `O(log M)` error),
   - `C1 M ≤ C3 M + Nat.log 2 M + 1` (hence `2 * C1 M ≤ M + Nat.log 2 M + 1`),
   - `3 * C1 M ≤ 2 * M + 2` (zero-log linear bound).

2. **Unconditional `4/3`-Factor Max-Term Lower Bound (`unconditional_max_term_ge_four_thirds`)**:
   For every `N ≥ 3`, there exists `n ∈ {1, ..., N}` with `(a n).divMaxPow 2 % 4 = 3` and
   `4 * ((N - 1) / 3) + 1 ≤ a n`, beating the trivial injectivity bound `N` by a strict factor
   of `4/3`.

3. **Unconditional `1/6`-Density Surplus Above `N` (`unconditional_linear_surplus_above_N`)**:
   For every `N : ℕ`, `N ≤ 6 * ((Finset.Icc 1 N).filter (fun n => N < a n)).card + 8`.

4. **Unconditional `1/6`-Density Missing Class-1 Deficit (`unconditional_linear_missing_class1_in_prefix`)**:
   For every `N ≥ 1`, at least `(N + 1) / 2 - ((N + 1) / 3 + 1)` integers in `{1, ..., N}`
   (all having odd part `≡ 1 (mod 4)`) have not yet occurred among `a 1, ..., a N`, giving
   `N ≤ 6 * ((Finset.Icc 1 N).filter (fun x => x ∉ (Finset.Icc 1 N).image a)).card + 11`.

5. **Unconditional `3/2`-Factor Prefix Cover-Time Lower Bound (`unconditional_cover_time_ge_three_halves`)**:
   For every `M ≥ 1` and `N : ℕ`, if every `x ∈ {1, ..., M}` appears among `a 1, ..., a N`, then
   `3 * M ≤ 2 * N + 8`.

6. **Unconditional `19/36 N^2` (Zero-Log) and Sharp `5/9 N^2 - O(N log N)` Prefix-Sum Lower Bounds**:
   Beating the trivial permutation lower bound `N(N+1)/2` by the exact mod-4 packing constant
   `(1/3)^2 + (2/3)^2 = 5/9`:
   - `19 * ((N - 1) / 3) ^ 2 ≤ 4 * (∑ n ∈ Finset.Icc 1 N, a n) + 4 * N` (zero logarithms),
   - `5 * ((N - 1) / 3) ^ 2 ≤ (∑ n ∈ Finset.Icc 1 N, a n) + ((N + 1) / 3 + 1) * (Nat.log 2 N + 3)`
     for every `N ≥ 1`, and
   - `5 * N ^ 2 ≤ 9 * (∑ n ∈ Finset.Icc 1 N, a n) + 9 * N * (Nat.log 2 N + 16)` for every `N ≥ 1`.
-/

namespace OMA.Odd266.UnconditionalMod4Asymmetry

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
  rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_range]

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
  rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_range]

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

end Helpers

/-- **Exact Mod-4 Partition of `{1, ..., M}`**: `C1 M + C3 M = M` for all `M : ℕ`. -/
theorem card_class1_add_class3 (M : ℕ) : C1 M + C3 M = M := by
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

/-- **Exact Strict Domination (`C3 M < C1 M`)**: for every `M ≥ 1`, `C3 M + 1 ≤ C1 M`. -/
theorem C3_add_one_le_C1 : ∀ M : ℕ, 1 ≤ M → C3 M + 1 ≤ C1 M := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    by_cases h1 : M = 1
    · subst h1
      rw [C1_rec 1, C3_rec 1]
      simp [C1_zero, C3_zero]
    · have hhalf_ge1 : 1 ≤ M / 2 := by omega
      have hhalf_lt : M / 2 < M := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (M / 2) hhalf_lt hhalf_ge1
      rw [C1_rec M, C3_rec M]
      omega

/-- **Exact Zero-Error Upper Bound on `C3 M`**: for every `M ≥ 1`, `2 * C3 M + 1 ≤ M`. -/
theorem two_mul_C3_add_one_le {M : ℕ} (hM : 1 ≤ M) : 2 * C3 M + 1 ≤ M := by
  have h1 := C3_add_one_le_C1 M hM
  have h2 := card_class1_add_class3 M
  omega

/-- **Exact Zero-Error Upper Bound on `C3 M` (all `M`)**: `2 * C3 M ≤ M`. -/
theorem two_mul_C3_le (M : ℕ) : 2 * C3 M ≤ M := by
  by_cases hM : M = 0
  · subst hM; simp [C3_zero]
  · have := two_mul_C3_add_one_le (M := M) (by omega); omega

/-- **Exact Discrepancy Bound**: for every `M ≥ 1`, `C1 M ≤ C3 M + Nat.log 2 M + 1`. -/
theorem C1_le_C3_add_log : ∀ M : ℕ, 1 ≤ M → C1 M ≤ C3 M + Nat.log 2 M + 1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    by_cases h1 : M = 1
    · subst h1
      rw [C1_rec 1, C3_rec 1]
      simp [C1_zero, C3_zero]
    · have hhalf_ge1 : 1 ≤ M / 2 := by omega
      have hhalf_lt : M / 2 < M := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (M / 2) hhalf_lt hhalf_ge1
      have hlog : Nat.log 2 (M / 2) + 1 = Nat.log 2 M := by
        have hdiv := Nat.log_div_base 2 M
        have hge1 : 1 ≤ Nat.log 2 M := by
          have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ M)
          exact this
        omega
      rw [C1_rec M, C3_rec M]
      omega

/-- **Log-Sharp Upper Bound on `C1 M`**: for every `M ≥ 1`, `2 * C1 M ≤ M + Nat.log 2 M + 1`. -/
theorem two_mul_C1_le_add_log {M : ℕ} (hM : 1 ≤ M) : 2 * C1 M ≤ M + Nat.log 2 M + 1 := by
  have h1 := C1_le_C3_add_log M hM
  have h2 := card_class1_add_class3 M
  omega

/-- **Zero-Log Linear Upper Bound on `C1 M`**: `3 * C1 M ≤ 2 * M + 2` for every `M : ℕ`. -/
theorem three_mul_C1_le : ∀ M : ℕ, 3 * C1 M ≤ 2 * M + 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h4 : M < 4
    · interval_cases M
      · simp [C1_zero]
      · rw [C1_rec 1]; simp [C1_zero]
      · rw [C1_rec 2, C1_rec 1]; simp [C1_zero]
      · rw [C1_rec 3, C1_rec 1]; simp [C1_zero]
    · have hhalf_lt : M / 2 < M := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (M / 2) hhalf_lt
      rw [C1_rec M]
      omega

/-- Exact count of class-1 indices in `{1, ..., N}` for `N ≥ 1`. -/
theorem card_Idx1_eq : ∀ N : ℕ, 1 ≤ N → (Idx1 N).card = (N + 1) / 3 + 1 := by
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
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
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

/-- Exact partition of `{1, ..., N}` into `Idx1 N` and `Idx3 N`. -/
theorem card_Idx1_add_Idx3 (N : ℕ) : (Idx1 N).card + (Idx3 N).card = N := by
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

/-- Exact count of class-3 indices in `{1, ..., N}` for `N ≥ 1`. -/
theorem card_Idx3_eq {N : ℕ} (hN : 1 ≤ N) :
    (Idx3 N).card = N - ((N + 1) / 3 + 1) := by
  have h1 := card_Idx1_eq N hN
  have h2 := card_Idx1_add_Idx3 N
  omega

/-- Lower bound `2 * ((N - 1) / 3) ≤ (Idx3 N).card` for all `N : ℕ`. -/
theorem card_Idx3_ge (N : ℕ) : 2 * ((N - 1) / 3) ≤ (Idx3 N).card := by
  by_cases hN : N = 0
  · subst hN; simp
  · have h := card_Idx3_eq (N := N) (by omega); omega

/-- **Unconditional `4/3`-Factor Max-Term Lower Bound**:
for every `N ≥ 3`, there exists `n ∈ {1, ..., N}` with `(a n).divMaxPow 2 % 4 = 3` and
`4 * ((N - 1) / 3) + 1 ≤ a n` (beating the trivial injectivity bound `N` by a factor of `4/3`). -/
theorem unconditional_max_term_ge_four_thirds {N : ℕ} (hN : 3 ≤ N) :
    ∃ n ∈ Finset.Icc 1 N, (a n).divMaxPow 2 % 4 = 3 ∧ 4 * ((N - 1) / 3) + 1 ≤ a n := by
  have hne : (Idx3 N).Nonempty := by
    have hc : 0 < (Idx3 N).card := by
      have := card_Idx3_eq (N := N) (by omega); omega
    exact Finset.card_pos.mp hc
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image (Idx3 N) a hne
  have hn₀I := (Finset.mem_filter.mp hn₀).1
  have hn₀3 := (Finset.mem_filter.mp hn₀).2
  have ha₀_pos : 1 ≤ a n₀ := a_pos (Finset.mem_Icc.mp hn₀I).1
  have himg_sub : (Idx3 N).image a ⊆ (Finset.Icc 1 (a n₀)).filter (fun x => x.divMaxPow 2 % 4 = 3) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hnI := (Finset.mem_filter.mp hn).1
    have hn3 := (Finset.mem_filter.mp hn).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a_pos (Finset.mem_Icc.mp hnI).1, hmax n hn⟩, hn3⟩
  have hcard_img : ((Idx3 N).image a).card = (Idx3 N).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij
  have hle_C3 : (Idx3 N).card ≤ C3 (a n₀) := by
    rw [← hcard_img]
    exact Finset.card_le_card himg_sub
  have hC3 := two_mul_C3_add_one_le ha₀_pos
  have hge3 := card_Idx3_ge N
  exact ⟨n₀, hn₀I, hn₀3, by omega⟩

/-- **Unconditional `1/6`-Density Surplus Above Any Threshold `M`**:
at least `(Idx3 N).card - M / 2` terms in `a 1, ..., a N` have odd part `≡ 3 (mod 4)` and
strictly exceed `M`. -/
theorem unconditional_surplus_above_threshold (N M : ℕ) :
    (Idx3 N).card ≤ ((Finset.Icc 1 N).filter (fun n => M < a n ∧ (a n).divMaxPow 2 % 4 = 3)).card + M / 2 := by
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
  have hgt_eq : (Idx3 N).filter (fun n => ¬ (a n ≤ M)) =
      (Finset.Icc 1 N).filter (fun n => M < a n ∧ (a n).divMaxPow 2 % 4 = 3) := by
    ext n
    simp only [Idx3, Finset.mem_filter, not_le]
    tauto
  have hC3 := two_mul_C3_le M
  rw [hgt_eq] at hsplit
  omega

/-- **Unconditional `1/6`-Density Surplus Above `N`**:
for every `N : ℕ`, at least `N / 6 - 1` terms among `a 1, ..., a N` strictly exceed `N`. -/
theorem unconditional_linear_surplus_above_N (N : ℕ) :
    N ≤ 6 * ((Finset.Icc 1 N).filter (fun n => N < a n)).card + 8 := by
  have h := unconditional_surplus_above_threshold N N
  have hsub : ((Finset.Icc 1 N).filter (fun n => N < a n ∧ (a n).divMaxPow 2 % 4 = 3)).card ≤
      ((Finset.Icc 1 N).filter (fun n => N < a n)).card :=
    Finset.card_le_card (fun n hn => by
      simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
  by_cases hN : N = 0
  · subst hN; simp
  · have h3 := card_Idx3_eq (N := N) (by omega)
    omega

/-- **Unconditional `1/6`-Density Missing Class-1 Deficit in `{1, ..., N}`**:
for every `N ≥ 1`, at least `C1 N - (Idx1 N).card ≥ N / 6 - 2` integers `x ∈ {1, ..., N}` with
odd part `≡ 1 (mod 4)` have not yet appeared in `a 1, ..., a N`. -/
theorem unconditional_linear_missing_class1_in_prefix {N : ℕ} (hN : 1 ≤ N) :
    N ≤ 6 * ((Finset.Icc 1 N).filter (fun x => x ∉ (Finset.Icc 1 N).image a)).card + 11 := by
  let S1 := (Finset.Icc 1 N).filter (fun x => x.divMaxPow 2 % 4 = 1)
  have hsplit : S1.card =
      (S1.filter (fun x => x ∈ (Finset.Icc 1 N).image a)).card +
      (S1.filter (fun x => x ∉ (Finset.Icc 1 N).image a)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hhit_le : (S1.filter (fun x => x ∈ (Finset.Icc 1 N).image a)).card ≤ (Idx1 N).card := by
    have hsub : S1.filter (fun x => x ∈ (Finset.Icc 1 N).image a) ⊆ (Idx1 N).image a := by
      intro x hx
      obtain ⟨hx1, himg⟩ := Finset.mem_filter.mp hx
      obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp himg
      exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hnI, (Finset.mem_filter.mp hx1).2⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmiss_le : (S1.filter (fun x => x ∉ (Finset.Icc 1 N).image a)).card ≤
      ((Finset.Icc 1 N).filter (fun x => x ∉ (Finset.Icc 1 N).image a)).card :=
    Finset.card_le_card (fun x hx => by
      simp only [S1, Finset.mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩)
  have hC1_ge : N + 1 ≤ 2 * C1 N := by
    have h1 := card_class1_add_class3 N
    have h2 := two_mul_C3_add_one_le hN
    omega
  have hIdx1 := card_Idx1_eq N hN
  change C1 N = _ at hsplit
  omega

/-- **Unconditional `3/2`-Factor Prefix Cover-Time Lower Bound**:
if every integer `x ∈ {1, ..., M}` (`M ≥ 1`) appears among `a 1, ..., a N`, then
`3 * M ≤ 2 * N + 8` (covering `[1, M]` takes at least `(3/2) * M - 4` steps). -/
theorem unconditional_cover_time_ge_three_halves {M N : ℕ} (hM : 1 ≤ M)
    (hcov : ∀ x ∈ Finset.Icc 1 M, x ∈ (Finset.Icc 1 N).image a) :
    3 * M ≤ 2 * N + 8 := by
  have hsub : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1) ⊆ (Idx1 N).image a := by
    intro x hx
    obtain ⟨hxI, hmod1⟩ := Finset.mem_filter.mp hx
    obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp (hcov x hxI)
    exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hnI, hmod1⟩, rfl⟩
  have hC1_le : C1 M ≤ (Idx1 N).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hC1_ge : M + 1 ≤ 2 * C1 M := by
    have h1 := card_class1_add_class3 M
    have h2 := two_mul_C3_add_one_le hM
    omega
  by_cases hN : N = 0
  · subst hN
    have : (Idx1 0).card = 0 := by simp [Idx1]
    omega
  · have hIdx1 := card_Idx1_eq N (by omega)
    omega

section PrefixSumLowerBounds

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

private lemma sum_eq_sum_orderEmb (S : Finset ℕ) :
    ∑ x ∈ S, x = ∑ i : Fin S.card, S.orderEmbOfFin rfl i := by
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

private lemma sum_fin_succ (k : ℕ) :
    2 * (∑ i : Fin k, (i.1 + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

/-- **Unconditional Class-3 Quadratic Sum Lower Bound**:
for every `N : ℕ`, `(Idx3 N).card * ((Idx3 N).card + 2) ≤ ∑ n ∈ Idx3 N, a n`. -/
theorem unconditional_class3_sum_lower (N : ℕ) :
    (Idx3 N).card * ((Idx3 N).card + 2) ≤ ∑ n ∈ Idx3 N, a n := by
  let S := (Idx3 N).image a
  have hinj : Set.InjOn a (Idx3 N : Set ℕ) := by
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij
  have hScard : S.card = (Idx3 N).card := Finset.card_image_of_injOn hinj
  have hSsum : ∑ x ∈ S, x = ∑ n ∈ Idx3 N, a n := Finset.sum_image hinj
  have hSprop : ∀ x ∈ S, 1 ≤ x ∧ x.divMaxPow 2 % 4 = 3 := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnI, hmod3⟩ := Finset.mem_filter.mp hn
    exact ⟨a_pos (Finset.mem_Icc.mp hnI).1, hmod3⟩
  have hpt : ∀ i : Fin S.card, 2 * (i.1 + 1) + 1 ≤ S.orderEmbOfFin rfl i := by
    intro i
    have hr := order_rank_le_C3 hSprop i
    have hpos : 1 ≤ S.orderEmbOfFin rfl i := (hSprop _ (Finset.orderEmbOfFin_mem S rfl i)).1
    have hC3 := two_mul_C3_add_one_le hpos
    omega
  have hsum_le : ∑ i : Fin S.card, (2 * (i.1 + 1) + 1) ≤ ∑ i : Fin S.card, S.orderEmbOfFin rfl i :=
    Finset.sum_le_sum (fun i _ => hpt i)
  have hcalc : ∑ i : Fin S.card, (2 * (i.1 + 1) + 1) = S.card * (S.card + 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, sum_fin_succ]
    ring
  rw [← hSsum, sum_eq_sum_orderEmb, ← hScard, ← hcalc]
  exact hsum_le

/-- **Unconditional Class-1 Zero-Log Quadratic Sum Lower Bound**:
for every `N : ℕ`, `3 * (Idx1 N).card * ((Idx1 N).card + 1) ≤ 4 * (∑ n ∈ Idx1 N, a n) + 4 * (Idx1 N).card`. -/
theorem unconditional_class1_sum_lower_zero_log (N : ℕ) :
    3 * (Idx1 N).card * ((Idx1 N).card + 1) ≤ 4 * (∑ n ∈ Idx1 N, a n) + 4 * (Idx1 N).card := by
  let S := (Idx1 N).image a
  have hinj : Set.InjOn a (Idx1 N : Set ℕ) := by
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij
  have hScard : S.card = (Idx1 N).card := Finset.card_image_of_injOn hinj
  have hSsum : ∑ x ∈ S, x = ∑ n ∈ Idx1 N, a n := Finset.sum_image hinj
  have hSprop : ∀ x ∈ S, 1 ≤ x ∧ x.divMaxPow 2 % 4 = 1 := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnI, hmod1⟩ := Finset.mem_filter.mp hn
    exact ⟨a_pos (Finset.mem_Icc.mp hnI).1, hmod1⟩
  have hpt : ∀ i : Fin S.card, 3 * (i.1 + 1) ≤ 2 * S.orderEmbOfFin rfl i + 2 := by
    intro i
    have hr := order_rank_le_C1 hSprop i
    have hC1 := three_mul_C1_le (S.orderEmbOfFin rfl i)
    omega
  have hsum_le : ∑ i : Fin S.card, (3 * (i.1 + 1)) ≤ ∑ i : Fin S.card, (2 * S.orderEmbOfFin rfl i + 2) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  have hlhs : ∑ i : Fin S.card, (3 * (i.1 + 1)) = 3 * ∑ i : Fin S.card, (i.1 + 1) :=
    (Finset.mul_sum _ _ _).symm
  have hrhs : ∑ i : Fin S.card, (2 * S.orderEmbOfFin rfl i + 2) =
      2 * (∑ n ∈ Idx1 N, a n) + 2 * S.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← sum_eq_sum_orderEmb, hSsum, mul_comm S.card 2]
  rw [hlhs, hrhs] at hsum_le
  have hfs := sum_fin_succ S.card
  rw [hScard] at hsum_le hfs
  nlinarith

/-- **Unconditional Class-1 Log-Sharp Quadratic Sum Lower Bound**:
for every `N : ℕ`,
`(Idx1 N).card * ((Idx1 N).card + 1) ≤ (∑ n ∈ Idx1 N, a n) + (Idx1 N).card * (Nat.log 2 (2 * (Idx1 N).card) + 1)`. -/
theorem unconditional_class1_sum_lower_log_sharp (N : ℕ) :
    (Idx1 N).card * ((Idx1 N).card + 1) ≤
      (∑ n ∈ Idx1 N, a n) + (Idx1 N).card * (Nat.log 2 (2 * (Idx1 N).card) + 1) := by
  let S := (Idx1 N).image a
  have hinj : Set.InjOn a (Idx1 N : Set ℕ) := by
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij
  have hScard : S.card = (Idx1 N).card := Finset.card_image_of_injOn hinj
  have hSsum : ∑ x ∈ S, x = ∑ n ∈ Idx1 N, a n := Finset.sum_image hinj
  have hSprop : ∀ x ∈ S, 1 ≤ x ∧ x.divMaxPow 2 % 4 = 1 := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnI, hmod1⟩ := Finset.mem_filter.mp hn
    exact ⟨a_pos (Finset.mem_Icc.mp hnI).1, hmod1⟩
  have hpt : ∀ i : Fin S.card,
      2 * (i.1 + 1) ≤ S.orderEmbOfFin rfl i + (Nat.log 2 (2 * S.card) + 1) := by
    intro i
    by_cases hge : 2 * (i.1 + 1) ≤ S.orderEmbOfFin rfl i
    · omega
    · have hpos : 1 ≤ S.orderEmbOfFin rfl i := (hSprop _ (Finset.orderEmbOfFin_mem S rfl i)).1
      have hr := order_rank_le_C1 hSprop i
      have hC1 := two_mul_C1_le_add_log hpos
      have hlog : Nat.log 2 (S.orderEmbOfFin rfl i) ≤ Nat.log 2 (2 * S.card) :=
        Nat.log_mono_right (by have := i.2; omega)
      omega
  have hsum_le : ∑ i : Fin S.card, (2 * (i.1 + 1)) ≤
      ∑ i : Fin S.card, (S.orderEmbOfFin rfl i + (Nat.log 2 (2 * S.card) + 1)) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  have hlhs : ∑ i : Fin S.card, (2 * (i.1 + 1)) = S.card * (S.card + 1) := by
    rw [← Finset.mul_sum, sum_fin_succ]
  have hrhs : ∑ i : Fin S.card, (S.orderEmbOfFin rfl i + (Nat.log 2 (2 * S.card) + 1)) =
      (∑ n ∈ Idx1 N, a n) + S.card * (Nat.log 2 (2 * S.card) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← sum_eq_sum_orderEmb, hSsum]
  rw [hlhs, hrhs, hScard] at hsum_le
  exact hsum_le

private lemma sum_Icc_eq_Idx1_add_Idx3 (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n = (∑ n ∈ Idx1 N, a n) + (∑ n ∈ Idx3 N, a n) := by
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
  rw [h3, Finset.sum_filter_add_sum_filter_not]

/-- **Unconditional Zero-Log `19/36 N^2` Prefix-Sum Lower Bound**:
beating the trivial permutation lower bound `N^2 / 2 = (18/36) N^2` with zero logarithms:
`19 * ((N - 1) / 3) ^ 2 ≤ 4 * (∑ n ∈ Finset.Icc 1 N, a n) + 4 * N` for all `N : ℕ`. -/
theorem unconditional_prefix_sum_ge_nineteen_thirty_sixths (N : ℕ) :
    19 * ((N - 1) / 3) ^ 2 ≤ 4 * (∑ n ∈ Finset.Icc 1 N, a n) + 4 * N := by
  by_cases hN : N = 0
  · subst hN; simp
  · have h1 := unconditional_class1_sum_lower_zero_log N
    have h3 := unconditional_class3_sum_lower N
    have hsplit := sum_Icc_eq_Idx1_add_Idx3 N
    have hk1 : (Idx1 N).card = (N + 1) / 3 + 1 := card_Idx1_eq N (by omega)
    have hk3 : 2 * ((N - 1) / 3) ≤ (Idx3 N).card := card_Idx3_ge N
    have hq1 : (N - 1) / 3 ≤ (Idx1 N).card := by omega
    have hk1_le : (Idx1 N).card ≤ N := by
      have := card_Idx1_add_Idx3 N; omega
    have hsq1 : ((N - 1) / 3) ^ 2 ≤ (Idx1 N).card ^ 2 := Nat.pow_le_pow_left hq1 2
    have hsq3 : (2 * ((N - 1) / 3)) ^ 2 ≤ (Idx3 N).card ^ 2 := Nat.pow_le_pow_left hk3 2
    nlinarith

/-- **Unconditional Sharp `5/9 N^2 - O(N log N)` Prefix-Sum Lower Bound** (exact optimal mod-4
packing constant `(1/3)^2 + (2/3)^2 = 5/9`):
for every `N ≥ 1`,
`5 * ((N - 1) / 3) ^ 2 ≤ (∑ n ∈ Finset.Icc 1 N, a n) + ((N + 1) / 3 + 1) * (Nat.log 2 N + 3)`. -/
theorem unconditional_prefix_sum_ge_five_ninths_q {N : ℕ} (hN : 1 ≤ N) :
    5 * ((N - 1) / 3) ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 N, a n) + ((N + 1) / 3 + 1) * (Nat.log 2 N + 3) := by
  have h1 := unconditional_class1_sum_lower_log_sharp N
  have h3 := unconditional_class3_sum_lower N
  have hsplit := sum_Icc_eq_Idx1_add_Idx3 N
  have hk1 : (Idx1 N).card = (N + 1) / 3 + 1 := card_Idx1_eq N hN
  have hk3 : 2 * ((N - 1) / 3) ≤ (Idx3 N).card := card_Idx3_ge N
  have hq1 : (N - 1) / 3 ≤ (Idx1 N).card := by omega
  have hlog : Nat.log 2 (2 * (Idx1 N).card) ≤ Nat.log 2 N + 2 := by
    have hle4 : 2 * (Idx1 N).card ≤ 4 * N := by omega
    have hm : Nat.log 2 (2 * (Idx1 N).card) ≤ Nat.log 2 (4 * N) := Nat.log_mono_right hle4
    have h4N : Nat.log 2 (4 * N) = Nat.log 2 N + 2 := by
      have h2 : Nat.log 2 ((N * 2) * 2) = Nat.log 2 (N * 2) + 1 :=
        Nat.log_mul_base (by decide : 1 < 2) (by omega : N * 2 ≠ 0)
      have h1' : Nat.log 2 (N * 2) = Nat.log 2 N + 1 :=
        Nat.log_mul_base (by decide : 1 < 2) (by omega : N ≠ 0)
      have h4 : 4 * N = (N * 2) * 2 := by ring
      rw [h4, h2, h1']
    omega
  have hsq1 : ((N - 1) / 3) ^ 2 ≤ (Idx1 N).card ^ 2 := Nat.pow_le_pow_left hq1 2
  have hsq3 : (2 * ((N - 1) / 3)) ^ 2 ≤ (Idx3 N).card ^ 2 := Nat.pow_le_pow_left hk3 2
  rw [hk1] at h1 hsq1
  have hmul : ((N + 1) / 3 + 1) * (Nat.log 2 (2 * ((N + 1) / 3 + 1)) + 1) ≤
      ((N + 1) / 3 + 1) * (Nat.log 2 N + 3) :=
    Nat.mul_le_mul_left _ (by rw [← hk1]; omega)
  nlinarith

/-- **Unconditional Sharp `5/9 N^2 - O(N log N)` Prefix-Sum Lower Bound (Direct in `N`)**:
for every `N ≥ 1`, `5 * N ^ 2 ≤ 9 * (∑ n ∈ Finset.Icc 1 N, a n) + 9 * N * (Nat.log 2 N + 16)`. -/
theorem unconditional_prefix_sum_ge_five_ninths {N : ℕ} (hN : 1 ≤ N) :
    5 * N ^ 2 ≤ 9 * (∑ n ∈ Finset.Icc 1 N, a n) + 9 * N * (Nat.log 2 N + 16) := by
  have hq := unconditional_prefix_sum_ge_five_ninths_q hN
  set q := (N - 1) / 3 with hqdef
  have hN_le : N ≤ 3 * q + 3 := by omega
  have hq1_le : (N + 1) / 3 + 1 ≤ N + 1 := by omega
  have hsq : N ^ 2 ≤ (3 * q + 3) ^ 2 := Nat.pow_le_pow_left hN_le 2
  have hlog_mul : 9 * (((N + 1) / 3 + 1) * (Nat.log 2 N + 3)) ≤ 9 * N * (Nat.log 2 N + 3) + 9 * (Nat.log 2 N + 3) := by
    nlinarith
  have hlog_le_N : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
  have h3q_le_N : 3 * q ≤ N := by omega
  nlinarith

end PrefixSumLowerBounds

end OMA.Odd266.UnconditionalMod4Asymmetry
