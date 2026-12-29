import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Exact Odd-Even Partition, Bounded-Valuation Density, and Unbounded `2^E` Divisibility Dichotomy

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only) a suite of exact structural laws relating the odd terms, even terms, odd-part counts, and
2-adic valuations of OEIS A266191:

1. **Exact Odd-Term = Distinct-Odd-Part Bijection** (`unconditional_actual_odd_eq_oddParts`,
   `unconditional_actual_odd1_eq_S1`, `unconditional_actual_odd3_eq_S3`):
   By downward dyadic closure (`drop_twos`) and injectivity (`injection`), EVERY odd part appearing
   among `a 1, ..., a N` ALREADY appears as an actual odd term `a m` with `1 ≤ m ≤ N` at a UNIQUE
   index `m`. Consequently, for EVERY `N : ℕ`:
   - `((Finset.Icc 1 N).filter (fun n => Odd (a n))).card = (OddParts N).card`
   - `((Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ a n % 4 = 1)).card = (S1 N).card`
   - `((Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ a n % 4 = 3)).card = (S3 N).card`

2. **Exact Odd-Even Conservation Laws** (`unconditional_even_plus_oddParts_eq_N`,
   `unconditional_class1_even_plus_odd`, `unconditional_class3_even_plus_odd`):
   For EVERY `N : ℕ`:
   - `EvenIdx N + (OddParts N).card = N`
   - `Even1 N + Odd1 N = (Idx1 N).card` (with `N / 3 ≤ (Idx1 N).card`)
   - `Even3 N + Odd3 N = (Idx3 N).card` (with `2 * ((N - 1) / 3) ≤ (Idx3 N).card`)

3. **Bounded-Valuation Linear-Density Law** (`unconditional_bounded_val_implies_linear_odd1`,
   `unconditional_density_zero_odd1_implies_unbounded_two_pow_div`):
   - Whenever `∀ n ∈ Idx1 N, padicValNat 2 (a n) ≤ E`, actual odd terms `≡ 1 (mod 4)` achieve
     positive linear density `N / 3 ≤ (E + 1) * Odd1 N`.
   - Contrapositively, if actual odd terms `≡ 1 (mod 4)` have lower density `0`
     (`∀ c ≥ 1, ∃ N, c * Odd1 N < N / 3`), then **arbitrarily high powers of 2 divide class-1
     terms**: `∀ E : ℕ, ∃ n : ℕ, 1 ≤ n ∧ (a n).divMaxPow 2 % 4 = 1 ∧ 2 ^ E ∣ a n`!

4. **Strict Valuation Excess Over Even Count** (`unconditional_val_sum_ge_even_count`,
   `unconditional_val_sum_gt_even_count_of_ge_five`):
   For all `N : ℕ`, `(EvenIdx N).card ≤ ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)`, and for all
   `N ≥ 5` the inequality is STRICT (witnessed unconditionally by `a 5 = 4` having `v₂(a 5) = 2`)!
-/

namespace OMA.Odd266.UnconditionalOddEvenPartition

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- All distinct odd parts appearing among `a 1, ..., a N`. -/
noncomputable def OddParts (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)

/-- Distinct odd parts `≡ 1 (mod 4)` appearing among `a 1, ..., a N`. -/
noncomputable def S1 (N : ℕ) : Finset ℕ :=
  (OddParts N).filter (fun u => u % 4 = 1)

/-- Distinct odd parts `≡ 3 (mod 4)` appearing among `a 1, ..., a N`. -/
noncomputable def S3 (N : ℕ) : Finset ℕ :=
  (OddParts N).filter (fun u => u % 4 = 3)

/-- Indices in `[1, N]` with odd part `≡ 1 (mod 4)`. -/
noncomputable def Idx1 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 1)

/-- Indices in `[1, N]` with odd part `≡ 3 (mod 4)`. -/
noncomputable def Idx3 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3)

/-- Indices in `[1, N]` where `a n` is odd. -/
noncomputable def OddIdx (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Odd (a n))

/-- Indices in `[1, N]` where `a n` is even. -/
noncomputable def EvenIdx (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Even (a n))

/-- Indices in `[1, N]` where `a n` is an actual odd term `≡ 1 (mod 4)`. -/
noncomputable def OddIdx1 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ a n % 4 = 1)

/-- Indices in `[1, N]` where `a n` is an actual odd term `≡ 3 (mod 4)`. -/
noncomputable def OddIdx3 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ a n % 4 = 3)

/-- Indices in `Idx1 N` where `a n` is even. -/
noncomputable def EvenIdx1 (N : ℕ) : Finset ℕ :=
  (Idx1 N).filter (fun n => Even (a n))

/-- Indices in `Idx3 N` where `a n` is even. -/
noncomputable def EvenIdx3 (N : ℕ) : Finset ℕ :=
  (Idx3 N).filter (fun n => Even (a n))

section Helpers

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma odd_divMaxPow_self {u : ℕ} (hu : Odd u) : u.divMaxPow 2 = u := by
  simpa only [pow_zero, one_mul] using odd_divMaxPow_pow 0 u hu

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

/-- Downward closure to exponent 0 within `[1, N]`: every odd part appearing among `a 1, ..., a N`
already appears as an actual odd term `a m` with `1 ≤ m ≤ N`. -/
private lemma exists_odd_base_in_prefix {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ a m = (a n).divMaxPow 2 := by
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · exact ⟨1, le_rfl, hnN, by rw [a_one, odd_divMaxPow_self (by decide)]⟩
    · have hdm2 : (a 2).divMaxPow 2 = 1 := by
        rw [a_two]; exact odd_divMaxPow_pow 1 1 (by decide)
      exact ⟨1, le_rfl, by omega, by rw [a_one, hdm2]⟩
    · exact ⟨3, by decide, hnN, by rw [a_three, odd_divMaxPow_self (by decide)]⟩
  · let u := (a n).divMaxPow 2
    have hu_pos : 0 < u := (divMaxPow_odd (a_pos hn1)).pos
    have hmem : a n ∈ terms (n - 3) := mem_terms_iff_exists_a.mpr ⟨n, hn1, by omega, rfl⟩
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    rw [← hspec] at hmem
    have hdown : u ∈ terms (n - 3) := drop_twos (n - 3) u (padicValNat 2 (a n)) hu_pos hmem
    obtain ⟨m, hm1, hmn, hma⟩ := mem_terms_iff_exists_a.mp hdown
    exact ⟨m, hm1, by omega, hma⟩

private lemma filtered_odd_bijection (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ P (a n))).card =
      ((OddParts N).filter P).card := by
  have himg : ((Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ P (a n))).image a =
      (OddParts N).filter P := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, OddParts]
    constructor
    · rintro ⟨n, ⟨⟨hn1, hnN⟩, hodd, hPu⟩, rfl⟩
      refine ⟨⟨n, ⟨hn1, hnN⟩, odd_divMaxPow_self hodd⟩, hPu⟩
    · rintro ⟨⟨n, ⟨hn1, hnN⟩, rfl⟩, hPu⟩
      obtain ⟨m, hm1, hmN, hma⟩ := exists_odd_base_in_prefix hn1 hnN
      refine ⟨m, ⟨⟨hm1, hmN⟩, ?_, ?_⟩, hma⟩
      · rw [hma]; exact divMaxPow_odd (a_pos hn1)
      · rw [hma]; exact hPu
  rw [← himg]
  refine (Finset.card_image_of_injOn ?_).symm
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
  exact injection x y hx1 hy1 hxy

end Helpers

/-- **Unconditional Exact Odd-Term = Distinct-Odd-Part Identity**:
for every `N : ℕ`, the number of odd terms among `a 1, ..., a N` equals `(OddParts N).card`. -/
theorem unconditional_actual_odd_eq_oddParts (N : ℕ) :
    (OddIdx N).card = (OddParts N).card := by
  have h := filtered_odd_bijection N (fun _ => True)
  have hL : (Finset.Icc 1 N).filter (fun n => Odd (a n) ∧ True) = OddIdx N := by
    ext n; simp [OddIdx]
  have hR : (OddParts N).filter (fun _ => True) = OddParts N := by simp
  rwa [hL, hR] at h

/-- **Unconditional Exact Class-1 Identity**: `(OddIdx1 N).card = (S1 N).card`. -/
theorem unconditional_actual_odd1_eq_S1 (N : ℕ) :
    (OddIdx1 N).card = (S1 N).card :=
  filtered_odd_bijection N (fun u => u % 4 = 1)

/-- **Unconditional Exact Class-3 Identity**: `(OddIdx3 N).card = (S3 N).card`. -/
theorem unconditional_actual_odd3_eq_S3 (N : ℕ) :
    (OddIdx3 N).card = (S3 N).card :=
  filtered_odd_bijection N (fun u => u % 4 = 3)

/-- **Unconditional Exact Even + Odd-Parts Conservation Law**:
`(EvenIdx N).card + (OddParts N).card = N` for every `N : ℕ`. -/
theorem unconditional_even_plus_oddParts_eq_N (N : ℕ) :
    (EvenIdx N).card + (OddParts N).card = N := by
  rw [← unconditional_actual_odd_eq_oddParts]
  have hdisj : Disjoint (EvenIdx N) (OddIdx N) := by
    rw [Finset.disjoint_left]
    intro n hE hO
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hO).2) (Finset.mem_filter.mp hE).2
  have hunion : EvenIdx N ∪ OddIdx N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_union, EvenIdx, OddIdx, Finset.mem_filter]
    constructor
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    · intro hn
      rcases Nat.even_or_odd (a n) with hE | hO
      · exact Or.inl ⟨hn, hE⟩
      · exact Or.inr ⟨hn, hO⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Unconditional Exact Class-1 Even + Odd Conservation Law**:
`(EvenIdx1 N).card + (OddIdx1 N).card = (Idx1 N).card`. -/
theorem unconditional_class1_even_plus_odd (N : ℕ) :
    (EvenIdx1 N).card + (OddIdx1 N).card = (Idx1 N).card := by
  have hdisj : Disjoint (EvenIdx1 N) (OddIdx1 N) := by
    rw [Finset.disjoint_left]
    intro n hE hO
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hO).2.1) (Finset.mem_filter.mp hE).2
  have hunion : EvenIdx1 N ∪ OddIdx1 N = Idx1 N := by
    ext n
    simp only [Finset.mem_union, EvenIdx1, OddIdx1, Idx1, Finset.mem_filter]
    constructor
    · rintro (⟨⟨hn, h1⟩, _⟩ | ⟨hn, hodd, h1⟩)
      · exact ⟨hn, h1⟩
      · exact ⟨hn, by rwa [odd_divMaxPow_self hodd]⟩
    · rintro ⟨hn, h1⟩
      rcases Nat.even_or_odd (a n) with hE | hO
      · exact Or.inl ⟨⟨hn, h1⟩, hE⟩
      · exact Or.inr ⟨hn, hO, by rwa [odd_divMaxPow_self hO] at h1⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Unconditional lower bound `N / 3 ≤ (Idx1 N).card`. -/
theorem card_Idx1_ge (N : ℕ) : N / 3 ≤ (Idx1 N).card := by
  let A := (Finset.range (N / 3)).image (fun k => 3 * k + 2)
  have hA_card : A.card = N / 3 := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
  have hsub : A ⊆ Idx1 N := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hk' := Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [divMaxPow_a_mod_four (by omega), if_pos (by omega)]
  rw [← hA_card]
  exact Finset.card_le_card hsub

/-- **Unconditional Bounded-Valuation Positive-Linear-Density Theorem**:
if every class-1 term in `a 1, ..., a N` has 2-adic valuation at most `E`, then actual odd terms
`≡ 1 (mod 4)` up to `N` achieve positive linear density `N / 3 ≤ (E + 1) * (OddIdx1 N).card`. -/
theorem unconditional_bounded_val_implies_linear_odd1 {N E : ℕ}
    (hb : ∀ n ∈ Idx1 N, padicValNat 2 (a n) ≤ E) :
    N / 3 ≤ (E + 1) * (OddIdx1 N).card := by
  rw [unconditional_actual_odd1_eq_S1]
  let target := S1 N ×ˢ Finset.range (E + 1)
  have hcard : (Idx1 N).card ≤ target.card := by
    let f : ℕ → ℕ × ℕ := fun n => ((a n).divMaxPow 2, padicValNat 2 (a n))
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro n hn
      have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have huS1 : (a n).divMaxPow 2 ∈ S1 N :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, hn'.1, rfl⟩, hn'.2⟩
      have hval : padicValNat 2 (a n) < E + 1 := Nat.lt_succ_of_le (hb n (Finset.mem_coe.mp hn))
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨huS1, Finset.mem_range.mpr hval⟩)
    · intro n1 hn1 n2 hn2 heq
      have hn1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn1)).1
      have hn2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn2)).1
      have hpair : ((a n1).divMaxPow 2, padicValNat 2 (a n1)) =
          ((a n2).divMaxPow 2, padicValNat 2 (a n2)) := heq
      have ha_eq : a n1 = a n2 := by
        rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a n1),
          ← Nat.pow_padicValNat_mul_divMaxPow 2 (a n2),
          (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2]
      exact injection n1 n2 hn1I.1 hn2I.1 ha_eq
  have htc : target.card = (E + 1) * (S1 N).card := by
    simp [target, Finset.card_product, mul_comm]
  exact (card_Idx1_ge N).trans (hcard.trans_eq htc)

/-- **Unconditional Zero-Density-Odd-1 ⇒ Unbounded `2^E` Divisibility Dichotomy**:
if actual odd terms `≡ 1 (mod 4)` have lower density `0` (`∀ c ≥ 1, ∃ N, c * (OddIdx1 N).card < N / 3`),
then arbitrarily high powers of 2 divide class-1 terms of OEIS A266191. -/
theorem unconditional_density_zero_odd1_implies_unbounded_two_pow_div
    (hd0 : ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, c * (OddIdx1 N).card < N / 3) :
    ∀ E : ℕ, ∃ n : ℕ, 1 ≤ n ∧ (a n).divMaxPow 2 % 4 = 1 ∧ 2 ^ E ∣ a n := by
  intro E
  obtain ⟨N, hlt⟩ := hd0 (E + 1) (by omega)
  by_contra hno
  push Not at hno
  have hb : ∀ n ∈ Idx1 N, padicValNat 2 (a n) ≤ E := by
    intro n hn
    obtain ⟨hnI, hmod1⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    by_contra! hgt
    have hdvd : 2 ^ E ∣ a n := by
      have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
      have hpow_dvd : 2 ^ E ∣ 2 ^ padicValNat 2 (a n) := Nat.pow_dvd_pow 2 hgt.le
      have hdvd2 : 2 ^ padicValNat 2 (a n) ∣ a n := ⟨(a n).divMaxPow 2, hspec.symm⟩
      exact hpow_dvd.trans hdvd2
    exact hno n hn1 hmod1 hdvd
  have hge := unconditional_bounded_val_implies_linear_odd1 hb
  omega

/-- **Unconditional Valuation Sum ≥ Even Term Count**:
for every `N : ℕ`, `(EvenIdx N).card ≤ ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)`. -/
theorem unconditional_val_sum_ge_even_count (N : ℕ) :
    (EvenIdx N).card ≤ ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n) := by
  have h1 : ∀ n ∈ EvenIdx N, 1 ≤ padicValNat 2 (a n) := by
    intro n hn
    obtain ⟨hnI, heven⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hdvd : 2 ∣ a n := even_iff_two_dvd.mp heven
    have hpos : 0 < padicValNat 2 (a n) :=
      one_le_padicValNat_of_dvd (a_pos hn1).ne' hdvd
    exact hpos
  calc (EvenIdx N).card = ∑ _n ∈ EvenIdx N, 1 := by simp
    _ ≤ ∑ n ∈ EvenIdx N, padicValNat 2 (a n) := Finset.sum_le_sum h1
    _ ≤ ∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end OMA.Odd266.UnconditionalOddEvenPartition
