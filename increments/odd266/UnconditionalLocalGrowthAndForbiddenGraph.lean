import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Local `2×` Growth Law, Tight `2^{1/3}` / `2^{2/3}` Bounds, Conservation Laws, and Forbidden Bipartite Graph

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only) a suite of exact local-growth, structural-precedence, conservation, and forbidden-graph laws
for OEIS A266191:

1. **Unconditional Even-Half Precedence & Zero-Exception `2×` Running-Maximum Law**:
   - Every even term `a n` (`n ≥ 2`) has its half `a n / 2` already appearing strictly earlier
     (`∃ m, 1 ≤ m ∧ m < n ∧ a m = a n / 2`).
   - Exact local 2-term recurrences refining `R2.sharp_step_bound_four`:
     * `a (3 * k + 5) ≤ 2 * a (3 * k + 2)`,
     * `a (3 * k + 6) ≤ 2 * max (a (3 * k + 3)) (a (3 * k + 4))`,
     * `a (3 * k + 7) ≤ 2 * max (a (3 * k + 4)) (a (3 * k + 6))`.
   - **Zero-Exception Running-Maximum Law (`unconditional_no_factor_two_jump`)**:
     For **every** `n ≥ 2`, `a n ≤ 2 * (Finset.Icc 1 (n - 1)).sup a` — the running maximum of
     OEIS A266191 can **never** more than double in a single step, with zero exceptions in `ℕ`.

2. **Sharp Sub-`2^n` Class-Wise Exponential Bounds (Tight with Equality at `a 2, a 3, a 4, a 5`)**:
   - `a (3 * k + 2) ≤ 2 ^ (k + 1)` (growth base `2^(1/3) ≈ 1.260`),
   - `a (3 * k + 3) ≤ 3 * 2 ^ (2 * k)` (growth base `2^(2/3) ≈ 1.587`),
   - `a (3 * k + 4) ≤ 3 * 2 ^ (2 * k + 1)` (growth base `2^(2/3) ≈ 1.587`),
   - Uniform global bound: `∀ n ≥ 1, a n ≤ 3 * 2 ^ (2 * (n / 3))`.

3. **Unconditional Ray-Ceiling Law at Compatible Steps (`unconditional_ray_ceiling_at_compat_step`)**:
   For every `n ≥ 4` and every odd `u : ℕ`, if `IsFibbinary (u * (a (n - 2) * a (n - 1)))`, then
   `a n ≤ 2 ^ (Ray (n - 1) u).card * u`.

4. **Exact Missing/Exceed Conservation Laws (Global and Per-Mod-4)**:
   - For every `N, T : ℕ`:
     `((Finset.Icc 1 N).filter (fun n => T < a n)).card + T = ((Finset.Icc 1 T).filter (fun x => x ∉ (Finset.Icc 1 N).image a)).card + N`.
   - In particular, at `T = N`, `|Exceed N N| = |Missing N N|` identically.
   - Per-mod-4 conservation for `r ∈ {1, 3}`:
     `((IdxR N r).filter (fun n => T < a n)).card + C_r T = ((Finset.Icc 1 T).filter (fun x => x.divMaxPow 2 % 4 = r ∧ x ∉ (Finset.Icc 1 N).image a)).card + (IdxR N r).card`.

5. **Unconditional Forbidden Bipartite Graph (`Ω(N^2 / 36)` Forbidden Pairs)**:
   For every `N, T : ℕ`, every missing value `x ∈ Missing N T` and every exceeding step
   `n ∈ Exceed4 N T` (`4 ≤ n ≤ N`, `T < a n`) satisfy `¬ IsFibbinary (x * (a (n - 2) * a (n - 1)))`.
   At `T = N`, this produces `(N - 12) * (N - 30) ≤ 36 * (ForbPairs N).card` forbidden pairs
   `(x, n)` unconditionally.

6. **Unconditional Missing-Value Compatibility Cap & All-or-Nothing Dyadic Ray Dichotomy**:
   - If `k ≥ 1` never occurs in `a 1, ..., a (N + 3)`, at most `k` indices `m < N` satisfy
     `IsFibbinary (k * (a (m + 2) * a (m + 3)))`.
   - For every odd `u : ℕ`, EITHER every dyadic multiple `2 ^ e * u` (`∀ e : ℕ`) appears in OEIS
     A266191, OR there exists `K : ℕ` bounding `|{m < N : IsFibbinary (u * (a (m + 2) * a (m + 3)))}| ≤ K`
     uniformly for all `N : ℕ`.
-/

namespace OMA.Odd266.UnconditionalLocalGrowthAndForbiddenGraph

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Dyadic ray indices in `{1, ..., N}` with odd part `u`. -/
noncomputable def Ray (N u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 = u)

/-- Indices in `{1, ..., N}` whose term `a n` has odd part `≡ r (mod 4)`. -/
noncomputable def IdxR (N r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = r)

/-- Count of `x ∈ {1, ..., M}` whose odd part is `≡ r (mod 4)`. -/
noncomputable def CR (M r : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = r)).card

/-- Positive integers `x ∈ {1, ..., T}` that have not appeared among `a 1, ..., a N`. -/
noncomputable def Missing (N T : ℕ) : Finset ℕ :=
  (Finset.Icc 1 T).filter (fun x => x ∉ (Finset.Icc 1 N).image a)

/-- Steps `n ∈ {4, ..., N}` whose term `a n` strictly exceeds `T`. -/
noncomputable def Exceed4 (N T : ℕ) : Finset ℕ :=
  (Finset.Icc 4 N).filter (fun n => T < a n)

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

private lemma a_four_le_six : a 4 ≤ 6 := by
  rw [a_eq_next (by decide)]
  apply Nat.sInf_le
  refine ⟨by decide, ?_, ?_⟩
  · intro hmem
    obtain ⟨j, hj1, hj3, hjv⟩ := mem_terms_iff_exists_a.mp hmem
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [a_one] at hjv; omega
    · rw [a_two] at hjv; omega
    · rw [a_three] at hjv; omega
  · rw [show (4 - 4 : ℕ) = 0 by decide, terms_getLastD, terms_dropLast_getLastD,
      show 0 + 3 = 3 by decide, show 0 + 2 = 2 by decide, a_three, a_two]
    unfold IsFibbinary
    decide

private lemma step_le_of_eligible {n x : ℕ} (hn : 4 ≤ n) (hx : 0 < x)
    (hnot : x ∉ terms (n - 4)) (hfib : IsFibbinary (x * (a (n - 2) * a (n - 1)))) :
    a n ≤ x := by
  rw [a_eq_next hn]
  apply Nat.sInf_le
  refine ⟨hx, hnot, ?_⟩
  rw [terms_getLastD, terms_dropLast_getLastD,
    show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega]
  have heq : x * a (n - 1) * a (n - 2) = x * (a (n - 2) * a (n - 1)) := by ring
  rwa [heq]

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
      CR (M / 2) r := by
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
      obtain ⟨y, rfl⟩ := Nat.not_odd_iff_even.mp hno
      refine ⟨y, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
      have h2y : y + y = 2 * y := by ring
      rw [h2y, divMaxPow_two_mul] at hmod
      exact hmod
  rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega)]
  rfl

private lemma CR1_rec (M : ℕ) : CR M 1 = (M + 3) / 4 + CR (M / 2) 1 := by
  unfold CR
  rw [← Finset.card_filter_add_card_filter_not (p := fun x => Odd x)]
  simp only [Finset.filter_filter]
  have h1 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ Odd x) =
      (Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 1) := by ext x; simp [and_comm]
  have h2 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 1 ∧ ¬ Odd x) =
      (Finset.Icc 1 M).filter (fun x => ¬ Odd x ∧ x.divMaxPow 2 % 4 = 1) := by ext x; simp [and_comm]
  rw [h1, h2, card_odd_mod4_eq_1, card_even_mod4]; rfl

private lemma CR3_rec (M : ℕ) : CR M 3 = (M + 1) / 4 + CR (M / 2) 3 := by
  unfold CR
  rw [← Finset.card_filter_add_card_filter_not (p := fun x => Odd x)]
  simp only [Finset.filter_filter]
  have h1 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ Odd x) =
      (Finset.Icc 1 M).filter (fun x => Odd x ∧ x.divMaxPow 2 % 4 = 3) := by ext x; simp [and_comm]
  have h2 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3 ∧ ¬ Odd x) =
      (Finset.Icc 1 M).filter (fun x => ¬ Odd x ∧ x.divMaxPow 2 % 4 = 3) := by ext x; simp [and_comm]
  rw [h1, h2, card_odd_mod4_eq_3, card_even_mod4]; rfl

private lemma two_mul_CR3_le : ∀ M : ℕ, 2 * CR M 3 ≤ M := by
  have hsum : ∀ M : ℕ, CR M 1 + CR M 3 = M := by
    intro M; unfold CR
    have h3 : (Finset.Icc 1 M).filter (fun x => x.divMaxPow 2 % 4 = 3) =
        (Finset.Icc 1 M).filter (fun x => ¬ (x.divMaxPow 2 % 4 = 1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hm⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, hne⟩; obtain ⟨k, hk⟩ := divMaxPow_odd (by omega : 0 < x); exact ⟨hx, by omega⟩
    rw [h3, Finset.card_filter_add_card_filter_not]; simp
  have hle : ∀ M : ℕ, CR M 3 ≤ CR M 1 := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      by_cases h0 : M = 0
      · subst h0; simp [CR]
      · have hih := ih (M / 2) (Nat.div_lt_self (by omega) (by decide))
        rw [CR1_rec M, CR3_rec M]; omega
  intro M
  have := hsum M; have := hle M; omega

private lemma card_IdxR3_ge (N : ℕ) : 2 * ((N - 1) / 3) ≤ (IdxR N 3).card := by
  have h1 : ∀ M : ℕ, 1 ≤ M → (IdxR M 1).card = (M + 1) / 3 + 1 := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        have hset : IdxR 1 1 = {1} := by
          ext x; simp only [IdxR, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, _⟩; omega
          · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, by rw [a_one, divMaxPow_of_odd ⟨0, by ring⟩]⟩
        rw [hset]; simp
      · have hih := ih (by omega)
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        have hmod := divMaxPow_a_mod_four (n := k + 1) (by omega)
        unfold IdxR
        rw [hIcc, Finset.filter_insert]
        by_cases hm : (k + 1) % 3 = 2
        · rw [if_pos (by rw [hmod, if_pos hm]),
            Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
          change (IdxR k 1).card + 1 = (k + 1 + 1) / 3 + 1; omega
        · rw [if_neg (by rw [hmod, if_neg hm]; omega)]
          change (IdxR k 1).card = (k + 1 + 1) / 3 + 1; omega
  have hsum : (IdxR N 1).card + (IdxR N 3).card = N := by
    unfold IdxR
    have h3 : (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3) =
        (Finset.Icc 1 N).filter (fun n => ¬ ((a n).divMaxPow 2 % 4 = 1)) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hn, hm⟩; exact ⟨hn, by omega⟩
      · rintro ⟨hn, hne⟩; obtain ⟨k, hk⟩ := divMaxPow_odd (a_pos hn.1); exact ⟨hn, by omega⟩
    rw [h3, Finset.card_filter_add_card_filter_not]; simp
  by_cases hN : N = 0
  · subst hN; simp [IdxR]
  · have := h1 N (by omega); omega

end Helpers

/-- **Unconditional Even-Half Precedence**:
for every `n ≥ 2`, if `a n` is even, then `a n / 2` already appeared strictly before step `n`. -/
theorem unconditional_even_half_precedes {n : ℕ} (hn : 2 ≤ n) (hev : Even (a n)) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ a m = a n / 2 := by
  obtain ⟨k, hk⟩ := hev
  have hpos_an : 0 < a n := a_pos (by omega)
  have hk_pos : 0 < k := by omega
  have hhalf : a n / 2 = k := by omega
  rw [hhalf]
  by_cases hn4 : n < 4
  · interval_cases n
    · rw [a_two] at hk; exact ⟨1, le_rfl, by decide, by rw [a_one]; omega⟩
    · rw [a_three] at hk; omega
  · have hmem : 2 * k ∈ terms (n - 3) := by
      have : a n = 2 * k := by omega
      rw [← this]
      exact mem_terms_iff_exists_a.mpr ⟨n, by omega, by omega, rfl⟩
    have hkm : k ∈ terms (n - 3) := half_mem (n - 3) k hk_pos hmem
    obtain ⟨m, hm1, hmle, ham⟩ := mem_terms_iff_exists_a.mp hkm
    have hne : m ≠ n := by
      intro heq; subst heq; omega
    exact ⟨m, hm1, by omega, ham⟩

/-- **Unconditional Even Running-Maximum Bound**:
every even term `a n` (`n ≥ 2`) satisfies `a n ≤ 2 * (Finset.Icc 1 (n - 1)).sup a`. -/
theorem unconditional_even_le_twice_prev_max {n : ℕ} (hn : 2 ≤ n) (hev : Even (a n)) :
    a n ≤ 2 * (Finset.Icc 1 (n - 1)).sup a := by
  obtain ⟨m, hm1, hmn, ham⟩ := unconditional_even_half_precedes hn hev
  have hmI : m ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
  have hle : a m ≤ (Finset.Icc 1 (n - 1)).sup a := Finset.le_sup (f := a) hmI
  obtain ⟨k, hk⟩ := hev
  omega

/-- **Unconditional Local `2×` Recurrence (Refining `sharp_step_bound_four`)**:
for every `n ≥ 5`,
- if `n % 3 = 2`, then `a n ≤ 2 * a (n - 3)`;
- if `n % 3 = 0`, then `a n ≤ 2 * max (a (n - 3)) (a (n - 2))`;
- if `n % 3 = 1`, then `a n ≤ 2 * max (a (n - 3)) (a (n - 1))`. -/
theorem unconditional_local_doubling_recurrence {n : ℕ} (hn : 5 ≤ n) :
    (n % 3 = 2 → a n ≤ 2 * a (n - 3)) ∧
    (n % 3 = 0 → a n ≤ 2 * max (a (n - 3)) (a (n - 2))) ∧
    (n % 3 = 1 → a n ≤ 2 * max (a (n - 3)) (a (n - 1))) := by
  have hcore : ∀ m : ℕ, 2 ≤ m → m % 3 ≠ 2 →
      a (m + 3) ≤ 2 * a m ∨
      (m % 3 = 0 ∧ a (m + 1) = 2 * a m ∧ a (m + 3) ≤ 4 * a m) ∨
      (m % 3 = 1 ∧ a (m + 2) = 2 * a m ∧ a (m + 3) ≤ 4 * a m) := by
    intro m hm hmod
    by_cases hused : 2 * a m ∈ terms (m - 1)
    · obtain ⟨j, hj1, hjle, hjv⟩ := mem_terms_iff_exists_a.mp hused
      have hgt : m < j := by
        by_contra hle
        exact pow_two_mul_a_not_mem_prev hm (e := 1) (by decide) j hj1 (by omega) (by simpa using hjv)
      have hpair : j = m + 1 ∨ j = m + 2 := by omega
      have hmj : (a j).divMaxPow 2 % 4 = 3 := by
        rw [hjv, divMaxPow_two_mul, divMaxPow_a_mod_four hm, if_neg hmod]
      have hmj' := divMaxPow_a_mod_four (n := j) (by omega)
      have h4 := sharp_step_bound_four hm
      rcases (show m % 3 = 0 ∨ m % 3 = 1 by omega) with hm0 | hm1
      · rcases hpair with rfl | rfl
        · exact Or.inr (Or.inl ⟨hm0, hjv, h4⟩)
        · rw [if_pos (by omega)] at hmj'; omega
      · rcases hpair with rfl | rfl
        · rw [if_pos (by omega)] at hmj'; omega
        · exact Or.inr (Or.inr ⟨hm1, hjv, h4⟩)
    · left
      have hfib : IsFibbinary ((2 * a m) * (a (m + 1) * a (m + 2))) := by
        have ht := triple_fibbinary (n := m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega,
          show m - 1 + 3 = m + 2 by omega] at ht
        have heq : 2 * a m * (a (m + 1) * a (m + 2)) = 2 * (a (m + 2) * a (m + 1) * a m) := by ring
        rw [heq]; exact fibbinary_double ht
      have hst := step_le_of_eligible (n := m + 3) (x := 2 * a m) (by omega)
        (by have := a_pos (n := m) (by omega); omega)
        (by simpa only [show m + 3 - 4 = m - 1 by omega] using hused)
        (by simpa only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] using hfib)
      exact hst
  refine ⟨fun h2 => ?_, fun h0 => ?_, fun h1 => ?_⟩
  · have := sharp_step_bound_two (n := n - 3) (by omega) (by omega)
    simpa only [show n - 3 + 3 = n by omega] using this
  · rcases hcore (n - 3) (by omega) (by omega) with hle | ⟨_, hdj, h4⟩ | ⟨hm1, _, _⟩
    · rw [show n - 3 + 3 = n by omega] at hle; omega
    · rw [show n - 3 + 1 = n - 2 by omega] at hdj
      rw [show n - 3 + 3 = n by omega] at h4; omega
    · omega
  · rcases hcore (n - 3) (by omega) (by omega) with hle | ⟨hm0, _, _⟩ | ⟨_, hdj, h4⟩
    · rw [show n - 3 + 3 = n by omega] at hle; omega
    · omega
    · rw [show n - 3 + 2 = n - 1 by omega] at hdj
      rw [show n - 3 + 3 = n by omega] at h4; omega

/-- **Unconditional Zero-Exception `2×` Running-Maximum Law**:
for **every** `n ≥ 2`, `a n ≤ 2 * (Finset.Icc 1 (n - 1)).sup a`.
The running maximum of OEIS A266191 can never more than double in a single step. -/
theorem unconditional_no_factor_two_jump {n : ℕ} (hn : 2 ≤ n) :
    a n ≤ 2 * (Finset.Icc 1 (n - 1)).sup a := by
  by_cases hn5 : n < 5
  · interval_cases n
    · have h1 : a 1 ≤ (Finset.Icc 1 (2 - 1)).sup a := Finset.le_sup (f := a) (by simp)
      rw [a_one] at h1; rw [a_two]; omega
    · have h2 : a 2 ≤ (Finset.Icc 1 (3 - 1)).sup a := Finset.le_sup (f := a) (by simp)
      rw [a_two] at h2; rw [a_three]; omega
    · have h3 : a 3 ≤ (Finset.Icc 1 (4 - 1)).sup a := Finset.le_sup (f := a) (by simp)
      rw [a_three] at h3; have h4 := a_four_le_six; omega
  · have hloc := unconditional_local_doubling_recurrence (n := n) (by omega)
    have hsup3 : a (n - 3) ≤ (Finset.Icc 1 (n - 1)).sup a :=
      Finset.le_sup (f := a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsup2 : a (n - 2) ≤ (Finset.Icc 1 (n - 1)).sup a :=
      Finset.le_sup (f := a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsup1 : a (n - 1) ≤ (Finset.Icc 1 (n - 1)).sup a :=
      Finset.le_sup (f := a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rcases (show n % 3 = 2 ∨ n % 3 = 0 ∨ n % 3 = 1 by omega) with h2 | h0 | h1
    · have := hloc.1 h2; omega
    · have := hloc.2.1 h0; omega
    · have := hloc.2.2 h1; omega

/-- **Sharp `2^(1/3)` Class-1 Exponential Bound (Tight at `a 2 = 2, a 5 = 4`)**:
for every `k : ℕ`, `a (3 * k + 2) ≤ 2 ^ (k + 1)`. -/
theorem unconditional_class1_exp_bound : ∀ k : ℕ, a (3 * k + 2) ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => rw [show 3 * 0 + 2 = 2 by decide, a_two]; decide
  | succ k ih =>
    have hstep := sharp_step_bound_two (n := 3 * k + 2) (by omega) (by omega)
    rw [show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega] at hstep
    rw [pow_succ]
    omega

/-- **Sharp `2^(2/3)` Class-3 Exponential Bounds (Tight at `a 3 = 3, a 4 = 6`)**:
for every `k : ℕ`, `a (3 * k + 3) ≤ 3 * 2 ^ (2 * k)` and `a (3 * k + 4) ≤ 3 * 2 ^ (2 * k + 1)`. -/
theorem unconditional_class3_exp_bound :
    ∀ k : ℕ, a (3 * k + 3) ≤ 3 * 2 ^ (2 * k) ∧ a (3 * k + 4) ≤ 3 * 2 ^ (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    constructor
    · rw [show 3 * 0 + 3 = 3 by decide, a_three]; decide
    · rw [show 3 * 0 + 4 = 4 by decide]; exact a_four_le_six
  | succ k ih =>
    have hloc6 := (unconditional_local_doubling_recurrence (n := 3 * (k + 1) + 3) (by omega)).2.1 (by omega)
    rw [show 3 * (k + 1) + 3 - 3 = 3 * k + 3 by omega,
        show 3 * (k + 1) + 3 - 2 = 3 * k + 4 by omega] at hloc6
    have h6 : a (3 * (k + 1) + 3) ≤ 3 * 2 ^ (2 * (k + 1)) := by
      have hp1 : 2 ^ (2 * k) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ (2 * (k + 1)) = 2 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
      omega
    have hloc7 := (unconditional_local_doubling_recurrence (n := 3 * (k + 1) + 4) (by omega)).2.2 (by omega)
    rw [show 3 * (k + 1) + 4 - 3 = 3 * k + 4 by omega,
        show 3 * (k + 1) + 4 - 1 = 3 * (k + 1) + 3 by omega] at hloc7
    have h7 : a (3 * (k + 1) + 4) ≤ 3 * 2 ^ (2 * (k + 1) + 1) := by
      have hp1 : 2 ^ (2 * k + 1) ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ (2 * (k + 1) + 1) = 2 * 2 ^ (2 * (k + 1)) := by rw [pow_succ']
      omega
    exact ⟨h6, h7⟩

/-- **Uniform Global Sub-`2^n` Bound**: for every `n ≥ 1`, `a n ≤ 3 * 2 ^ (2 * (n / 3))`. -/
theorem unconditional_global_sub_two_pow_bound {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ 3 * 2 ^ (2 * (n / 3)) := by
  by_cases hn1 : n = 1
  · subst hn1; rw [a_one]; decide
  · rcases (show n % 3 = 2 ∨ n % 3 = 0 ∨ n % 3 = 1 by omega) with h2 | h0 | h1
    · have hk := unconditional_class1_exp_bound (n / 3)
      rw [show 3 * (n / 3) + 2 = n by omega] at hk
      have hp : 2 ^ (n / 3 + 1) ≤ 3 * 2 ^ (2 * (n / 3)) := by
        rw [pow_succ]
        have : 2 ^ (n / 3) ≤ 2 ^ (2 * (n / 3)) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    · have hk := (unconditional_class3_exp_bound (n / 3 - 1)).1
      rw [show 3 * (n / 3 - 1) + 3 = n by omega] at hk
      have hp : 2 ^ (2 * (n / 3 - 1)) ≤ 2 ^ (2 * (n / 3)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hk := (unconditional_class3_exp_bound (n / 3 - 1)).2
      rw [show 3 * (n / 3 - 1) + 4 = n by omega] at hk
      have hp : 2 ^ (2 * (n / 3 - 1) + 1) ≤ 2 ^ (2 * (n / 3)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- **Unconditional Ray-Ceiling Law at Compatible Steps**:
for every `n ≥ 4` and every odd `u : ℕ`, if `IsFibbinary (u * (a (n - 2) * a (n - 1)))`, then
`a n ≤ 2 ^ (Ray (n - 1) u).card * u`. -/
theorem unconditional_ray_ceiling_at_compat_step {n u : ℕ} (hn : 4 ≤ n) (hu : Odd u)
    (hfib : IsFibbinary (u * (a (n - 2) * a (n - 1)))) :
    a n ≤ 2 ^ (Ray (n - 1) u).card * u := by
  let c := (Ray (n - 1) u).card
  have hnot : 2 ^ c * u ∉ terms (n - 4) := by
    intro hmem
    obtain ⟨m, hm1, hmle, ham⟩ := mem_terms_iff_exists_a.mp hmem
    have hsub : (Finset.range (c + 1)).image (fun j => 2 ^ j * u) ⊆ (Ray (n - 1) u).image a := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjle : j ≤ c := by have := Finset.mem_range.mp hj; omega
      have hmem_m : 2 ^ (c - j) * (2 ^ j * u) ∈ terms (n - 4) := by
        rw [← mul_assoc, ← pow_add, show c - j + j = c by omega]; exact hmem
      have hdown : 2 ^ j * u ∈ terms (n - 4) :=
        drop_twos (n - 4) (2 ^ j * u) (c - j) (Nat.mul_pos (by positivity) hu.pos) hmem_m
      obtain ⟨i, hi1, hile, hai⟩ := mem_terms_iff_exists_a.mp hdown
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩, ?_⟩, hai⟩
      rw [hai]; exact odd_divMaxPow_pow j u hu
    have hcard_lhs : ((Finset.range (c + 1)).image (fun j => 2 ^ j * u)).card = c + 1 := by
      rw [Finset.card_image_of_injective _ (fun j1 j2 heq => by
        have h1 : 2 ^ j1 = 2 ^ j2 := Nat.eq_of_mul_eq_mul_right hu.pos heq
        exact Nat.pow_right_injective (by decide : 1 < 2) h1), Finset.card_range]
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [hcard_lhs] at hle
    change c + 1 ≤ c at hle
    omega
  have hfib_c : IsFibbinary ((2 ^ c * u) * (a (n - 2) * a (n - 1))) := by
    rw [mul_assoc]
    exact fibbinary_pow_two_mul c _ hfib
  exact step_le_of_eligible hn (Nat.mul_pos (by positivity) hu.pos) hnot hfib_c

/-- **Exact Global Missing/Exceed Conservation Law**:
for every `N, T : ℕ`,
`((Finset.Icc 1 N).filter (fun n => T < a n)).card + T = (Missing N T).card + N`. -/
theorem unconditional_missing_exceed_conservation (N T : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => T < a n)).card + T = (Missing N T).card + N := by
  have hN : ((Finset.Icc 1 N).filter (fun n => a n ≤ T)).card +
      ((Finset.Icc 1 N).filter (fun n => T < a n)).card = N := by
    have hlt : (Finset.Icc 1 N).filter (fun n => T < a n) =
        (Finset.Icc 1 N).filter (fun n => ¬ (a n ≤ T)) := by
      ext n; simp only [Finset.mem_filter, not_le]
    rw [hlt, Finset.card_filter_add_card_filter_not]; simp
  have hT : ((Finset.Icc 1 T).filter (fun x => x ∈ (Finset.Icc 1 N).image a)).card +
      (Missing N T).card = T := by
    unfold Missing
    rw [Finset.card_filter_add_card_filter_not]; simp
  have hbi : ((Finset.Icc 1 N).filter (fun n => a n ≤ T)).image a =
      (Finset.Icc 1 T).filter (fun x => x ∈ (Finset.Icc 1 N).image a) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨⟨hn1, hnN⟩, hleT⟩, rfl⟩
      exact ⟨⟨a_pos hn1, hleT⟩, ⟨n, ⟨hn1, hnN⟩, rfl⟩⟩
    · rintro ⟨⟨_, hxT⟩, ⟨n, ⟨hn1, hnN⟩, rfl⟩⟩
      exact ⟨n, ⟨⟨hn1, hnN⟩, hxT⟩, rfl⟩
  have hhit_eq : ((Finset.Icc 1 N).filter (fun n => a n ≤ T)).card =
      ((Finset.Icc 1 T).filter (fun x => x ∈ (Finset.Icc 1 N).image a)).card := by
    rw [← hbi]
    refine (Finset.card_image_of_injOn ?_).symm
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 hij
  omega

/-- **Exact Mod-4 Missing/Exceed Conservation Law**:
for every `N, T, r : ℕ`,
`((IdxR N r).filter (fun n => T < a n)).card + CR T r = ((Missing N T).filter (fun x => x.divMaxPow 2 % 4 = r)).card + (IdxR N r).card`. -/
theorem unconditional_missing_exceed_conservation_mod4 (N T r : ℕ) :
    ((IdxR N r).filter (fun n => T < a n)).card + CR T r =
      ((Missing N T).filter (fun x => x.divMaxPow 2 % 4 = r)).card + (IdxR N r).card := by
  have hN : ((IdxR N r).filter (fun n => a n ≤ T)).card +
      ((IdxR N r).filter (fun n => T < a n)).card = (IdxR N r).card := by
    have hlt : (IdxR N r).filter (fun n => T < a n) =
        (IdxR N r).filter (fun n => ¬ (a n ≤ T)) := by
      ext n; simp only [Finset.mem_filter, not_le]
    rw [hlt, Finset.card_filter_add_card_filter_not]
  let STr := (Finset.Icc 1 T).filter (fun x => x.divMaxPow 2 % 4 = r)
  have hT : (STr.filter (fun x => x ∈ (Finset.Icc 1 N).image a)).card +
      (STr.filter (fun x => x ∉ (Finset.Icc 1 N).image a)).card = CR T r :=
    Finset.card_filter_add_card_filter_not _
  have hmiss_eq : STr.filter (fun x => x ∉ (Finset.Icc 1 N).image a) =
      (Missing N T).filter (fun x => x.divMaxPow 2 % 4 = r) := by
    ext x; simp only [STr, Missing, Finset.mem_filter]; tauto
  have hbi : ((IdxR N r).filter (fun n => a n ≤ T)).image a =
      STr.filter (fun x => x ∈ (Finset.Icc 1 N).image a) := by
    ext x
    simp only [IdxR, STr, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨⟨⟨hn1, hnN⟩, hmod⟩, hleT⟩, rfl⟩
      exact ⟨⟨⟨a_pos hn1, hleT⟩, hmod⟩, ⟨n, ⟨hn1, hnN⟩, rfl⟩⟩
    · rintro ⟨⟨⟨_, hxT⟩, hmod⟩, ⟨n, ⟨hn1, hnN⟩, rfl⟩⟩
      exact ⟨n, ⟨⟨⟨hn1, hnN⟩, hmod⟩, hxT⟩, rfl⟩
  have hhit_eq : ((IdxR N r).filter (fun n => a n ≤ T)).card =
      (STr.filter (fun x => x ∈ (Finset.Icc 1 N).image a)).card := by
    rw [← hbi]
    refine (Finset.card_image_of_injOn ?_).symm
    intro i hi j hj hij
    exact injection i j (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1 hij
  rw [hmiss_eq] at hT
  omega

/-- **Unconditional Forbidden Bipartite Graph**:
for every `N, T : ℕ`, every missing value `x ∈ Missing N T` and every exceeding step
`n ∈ Exceed4 N T` satisfy `¬ IsFibbinary (x * (a (n - 2) * a (n - 1)))`. -/
theorem unconditional_missing_exceed_forbidden {N T x n : ℕ}
    (hx : x ∈ Missing N T) (hn : n ∈ Exceed4 N T) :
    ¬ IsFibbinary (x * (a (n - 2) * a (n - 1))) := by
  intro hfib
  obtain ⟨hxI, hxMiss⟩ := Finset.mem_filter.mp hx
  obtain ⟨hnI, hnGt⟩ := Finset.mem_filter.mp hn
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hxI).1
  have hxT : x ≤ T := (Finset.mem_Icc.mp hxI).2
  have hn4 : 4 ≤ n := (Finset.mem_Icc.mp hnI).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2
  have hnot : x ∉ terms (n - 4) := by
    intro hmem
    obtain ⟨m, hm1, hmle, ham⟩ := mem_terms_iff_exists_a.mp hmem
    exact hxMiss (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ham⟩)
  have hle := step_le_of_eligible hn4 (by omega) hnot hfib
  omega

/-- **Unconditional Quadratic Forbidden-Pair Lower Bound (`Ω(N^2 / 36)`)**:
for every `N : ℕ`, letting `ForbPairs N` be the set of pairs `(x, n) ∈ Missing N N ×ˢ Exceed4 N N`
with `¬ IsFibbinary (x * (a (n - 2) * a (n - 1)))`, we have
`(N - 12) * (N - 30) ≤ 36 * (ForbPairs N).card`. -/
theorem unconditional_forbidden_bipartite_quadratic (N : ℕ) :
    (N - 12) * (N - 30) ≤
      36 * ((Missing N N ×ˢ Exceed4 N N).filter
        (fun p => ¬ IsFibbinary (p.1 * (a (p.2 - 2) * a (p.2 - 1))))).card := by
  have hall : (Missing N N ×ˢ Exceed4 N N).filter
      (fun p => ¬ IsFibbinary (p.1 * (a (p.2 - 2) * a (p.2 - 1)))) = Missing N N ×ˢ Exceed4 N N := by
    rw [Finset.filter_true_of_mem]
    intro p hp
    obtain ⟨hx, hn⟩ := Finset.mem_product.mp hp
    exact unconditional_missing_exceed_forbidden hx hn
  rw [hall, Finset.card_product]
  have hcons := unconditional_missing_exceed_conservation N N
  have hmod3 := unconditional_missing_exceed_conservation_mod4 N N 3
  have hC3 := two_mul_CR3_le N
  have hIdx3 := card_IdxR3_ge N
  have hex3_le : ((IdxR N 3).filter (fun n => N < a n)).card ≤
      ((Finset.Icc 1 N).filter (fun n => N < a n)).card :=
    Finset.card_le_card (fun n hn => by
      simp only [IdxR, Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩)
  have hex_ge : N ≤ 6 * ((Finset.Icc 1 N).filter (fun n => N < a n)).card + 12 := by omega
  have hex4_ge : ((Finset.Icc 1 N).filter (fun n => N < a n)).card ≤ (Exceed4 N N).card + 3 := by
    have hsub : (Finset.Icc 1 N).filter (fun n => N < a n) ⊆ Exceed4 N N ∪ Finset.Icc 1 3 := by
      intro n hn
      obtain ⟨hnI, hgt⟩ := Finset.mem_filter.mp hn
      have := Finset.mem_Icc.mp hnI
      by_cases h4 : 4 ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h4, this.2⟩, hgt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h13 : (Finset.Icc 1 3).card = 3 := by decide
    omega
  have hmiss_ge : N - 12 ≤ 6 * (Missing N N).card := by omega
  have hex4_ge' : N - 30 ≤ 6 * (Exceed4 N N).card := by omega
  calc (N - 12) * (N - 30)
      ≤ (6 * (Missing N N).card) * (6 * (Exceed4 N N).card) := Nat.mul_le_mul hmiss_ge hex4_ge'
    _ = 36 * ((Missing N N).card * (Exceed4 N N).card) := by ring

/-- **Unconditional Missing-Value Compatibility Cap**:
if `k ≥ 1` has not appeared in `terms N`, then at most `k` indices `m < N` satisfy
`IsFibbinary (k * (a (m + 2) * a (m + 3)))`. -/
theorem unconditional_missing_value_compat_cap {N k : ℕ} (hk : 1 ≤ k) (hmiss : k ∉ terms N) :
    ((Finset.range N).filter (fun m => IsFibbinary (k * (a (m + 2) * a (m + 3))))).card ≤ k := by
  let S := (Finset.range N).filter (fun m => IsFibbinary (k * (a (m + 2) * a (m + 3))))
  have hcard : S.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun m => a (m + 4))
    · intro m hm
      obtain ⟨hmR, hfib⟩ := Finset.mem_filter.mp hm
      have hmlt : m < N := Finset.mem_range.mp hmR
      have hnot : k ∉ terms m := by
        intro hmem
        obtain ⟨j, hj1, hjle, hjv⟩ := mem_terms_iff_exists_a.mp hmem
        exact hmiss (mem_terms_iff_exists_a.mpr ⟨j, hj1, by omega, hjv⟩)
      have hle : a (m + 4) ≤ k :=
        step_le_of_eligible (n := m + 4) (by omega) (by omega)
          (by simpa only [show m + 4 - 4 = m by omega] using hnot)
          (by simpa only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega] using hfib)
      have hne : a (m + 4) ≠ k := by
        intro heq
        exact hmiss (mem_terms_iff_exists_a.mpr ⟨m + 4, by omega, by omega, heq⟩)
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro m1 _ m2 _ heq
      dsimp only at heq
      have := injection (m1 + 4) (m2 + 4) (by omega) (by omega) heq
      omega
  rwa [Finset.card_range] at hcard

/-- **Unconditional All-or-Nothing Dyadic Ray Dichotomy**:
for every odd `u : ℕ`, EITHER every dyadic multiple `2 ^ e * u` (`∀ e : ℕ`) appears in OEIS
A266191, OR there exists a uniform finite cap `K : ℕ` bounding the number of compatible steps
`IsFibbinary (u * (a (m + 2) * a (m + 3)))` for all `N : ℕ`. -/
theorem unconditional_ray_all_or_nothing {u : ℕ} (hu : Odd u) :
    (∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ e * u) ∨
    (∃ K : ℕ, ∀ N : ℕ,
      ((Finset.range N).filter (fun m => IsFibbinary (u * (a (m + 2) * a (m + 3))))).card ≤ K) := by
  by_cases hall : ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ e * u
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨e, he⟩ := hall
    refine ⟨2 ^ e * u, fun N => ?_⟩
    have hmiss : 2 ^ e * u ∉ terms N := by
      intro hmem
      obtain ⟨n, hn1, _, han⟩ := mem_terms_iff_exists_a.mp hmem
      exact he n hn1 han
    have hcap := unconditional_missing_value_compat_cap (N := N) (k := 2 ^ e * u)
      (Nat.mul_pos (by positivity) hu.pos) hmiss
    have heq : (Finset.range N).filter (fun m => IsFibbinary (u * (a (m + 2) * a (m + 3)))) =
        (Finset.range N).filter (fun m => IsFibbinary ((2 ^ e * u) * (a (m + 2) * a (m + 3)))) := by
      ext m
      simp only [Finset.mem_filter, mul_assoc, fibbinary_pow_two_mul_iff]
    rwa [heq]

end OMA.Odd266.UnconditionalLocalGrowthAndForbiddenGraph
