import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Zero-Gap Dyadic Ray Identity and Cauchy-Schwarz Distinct-Odd-Term Bounds

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We establish a completely unconditional, Fourier-free structural law governing the 2-adic
valuations and distinct odd-part counts of OEIS A266191:

1. **Zero-Gap Dyadic Ray Theorem** (`ray_valuation_sum_exact`):
   By downward dyadic closure (`drop_twos`) and injectivity (`injection`), for every `N ≥ 1`
   and every odd part `u` appearing among `a 1, ..., a N`, the 2-adic valuations
   `{padicValNat 2 (a n) | 1 ≤ n ≤ N, (a n).divMaxPow 2 = u}` form the **exact contiguous
   initial segment** `{0, 1, ..., c_u - 1}` with zero gaps, where `c_u` is the multiplicity
   of the odd ray `u` up to index `N`. Consequently:
   `2 * (∑ n ∈ Ray N u, padicValNat 2 (a n)) + (Ray N u).card = (Ray N u).card ^ 2`.

2. **Exact Total 2-Adic Valuation Identity** (`unconditional_total_valuation_identity`):
   Summing over all odd rays up to `N`:
   `2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N = ∑ u ∈ OddParts N, (Ray N u).card ^ 2`.

3. **Unconditional Class-Wise Cauchy-Schwarz Lower Bounds** (`unconditional_class1_valuation_cs`,
   `unconditional_class3_valuation_cs`):
   Applying pure-`ℕ` Cauchy-Schwarz to the exact fiber decomposition in each residue class
   modulo 4 (`Idx1 N` with odd part `≡ 1 mod 4`, `Idx3 N` with odd part `≡ 3 mod 4`, and
   distinct odd-part sets `S1 N`, `S3 N`):
   - `(Idx1 N).card ^ 2 ≤ (S1 N).card * (2 * V1 N + (Idx1 N).card)`
   - `(Idx3 N).card ^ 2 ≤ (S3 N).card * (2 * V3 N + (Idx3 N).card)`
   where `V1 N := ∑ n ∈ Idx1 N, padicValNat 2 (a n)` and `V3 N := ∑ n ∈ Idx3 N, padicValNat 2 (a n)`.

4. **Unconditional Linear-Density Corollary** (`unconditional_linear_density_of_bounded_avg_val`):
   Whenever the average 2-adic valuation on class 1 is at most `C` (`V1 N ≤ C * (Idx1 N).card`),
   distinct odd terms `≡ 1 (mod 4)` immediately achieve **positive linear density**
   `N / 3 ≤ (2 * C + 1) * (S1 N).card` — with zero growth assumptions on `oddPart (a n)`!
   Similarly, using `padicValNat 2 (a n) ≤ Nat.log 2 (a n)`, any sub-exponential geometric mean
   of `a n` on class 1 forces `(S1 N).card → ∞`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `ℤ`, zero `sorry`, standard Lean axioms only).
-/

namespace OMA.Odd266.UnconditionalDyadicRayCauchySchwarz

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- All distinct odd parts appearing among `a 1, ..., a N`. -/
noncomputable def OddParts (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).image (fun n => (a n).divMaxPow 2)

/-- Indices in `[1, N]` whose term lies on the dyadic ray `2^e * u`. -/
noncomputable def Ray (N u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 = u)

/-- Indices in `[1, N]` with odd part `≡ 1 (mod 4)`. -/
noncomputable def Idx1 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 1)

/-- Indices in `[1, N]` with odd part `≡ 3 (mod 4)`. -/
noncomputable def Idx3 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (a n).divMaxPow 2 % 4 = 3)

/-- Distinct odd parts `≡ 1 (mod 4)` appearing among `a 1, ..., a N`. -/
noncomputable def S1 (N : ℕ) : Finset ℕ :=
  (OddParts N).filter (fun u => u % 4 = 1)

/-- Distinct odd parts `≡ 3 (mod 4)` appearing among `a 1, ..., a N`. -/
noncomputable def S3 (N : ℕ) : Finset ℕ :=
  (OddParts N).filter (fun u => u % 4 = 3)

section Helpers

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma odd_padicValNat_pow (e u : ℕ) (hu : Odd u) : padicValNat 2 (2 ^ e * u) = e := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h2, add_zero]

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

/-- Downward closure of 2-adic exponents within `[1, N]`: if `1 ≤ n ≤ N` and `r ≤ v₂(a n)`,
then `2^r * (a n).divMaxPow 2` already appears at some index `m ∈ [1, N]`. -/
private lemma exists_lower_pow_in_prefix {N n r : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hr : r ≤ padicValNat 2 (a n)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ a m = 2 ^ r * (a n).divMaxPow 2 := by
  by_cases hreq : r = padicValNat 2 (a n)
  · subst hreq
    exact ⟨n, hn1, hnN, (Nat.pow_padicValNat_mul_divMaxPow 2 (a n)).symm⟩
  · have hrlt : r < padicValNat 2 (a n) := lt_of_le_of_ne hr hreq
    rcases Nat.lt_or_ge n 4 with hn4 | hn4
    · rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
      · rw [a_one, padicValNat_one_right] at hrlt; omega
      · have hval2 : padicValNat 2 (a 2) = 1 := by
          rw [a_two]; exact odd_padicValNat_pow 1 1 (by decide)
        have hdm2 : (a 2).divMaxPow 2 = 1 := by
          rw [a_two]; exact odd_divMaxPow_pow 1 1 (by decide)
        have hr0 : r = 0 := by omega
        subst hr0
        exact ⟨1, le_rfl, by omega, by rw [a_one, hdm2]; decide⟩
      · have hval3 : padicValNat 2 (a 3) = 0 := by
          rw [a_three]; exact odd_padicValNat_pow 0 3 (by decide)
        omega
    · let u := (a n).divMaxPow 2
      let e := padicValNat 2 (a n) - r
      have hpos_u : 0 < u := (divMaxPow_odd (a_pos hn1)).pos
      have han_eq : a n = 2 ^ e * (2 ^ r * u) := by
        have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
        have hexp : e + r = padicValNat 2 (a n) := by dsimp only [e]; omega
        calc a n = 2 ^ padicValNat 2 (a n) * u := hspec.symm
          _ = 2 ^ (e + r) * u := by rw [hexp]
          _ = 2 ^ e * (2 ^ r * u) := by rw [pow_add, mul_assoc]
      have hmem : a n ∈ terms (n - 3) :=
        mem_terms_iff_exists_a.mpr ⟨n, hn1, by omega, rfl⟩
      rw [han_eq] at hmem
      have hdown : 2 ^ r * u ∈ terms (n - 3) :=
        drop_twos (n - 3) (2 ^ r * u) e (by positivity) hmem
      obtain ⟨m, hm1, hmn, hma⟩ := mem_terms_iff_exists_a.mp hdown
      exact ⟨m, hm1, by omega, hma⟩

private lemma finset_eq_range_of_downward_closed {E : Finset ℕ}
    (hdown : ∀ x ∈ E, ∀ r : ℕ, r ≤ x → r ∈ E) :
    E = Finset.range E.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_range]
    by_contra! hge
    have hsub : Finset.range (x + 1) ⊆ E := fun r hr =>
      hdown x hx r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  · rw [Finset.card_range]

private lemma two_mul_sum_range_add (c : ℕ) :
    2 * (∑ r ∈ Finset.range c, r) + c = c ^ 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    nlinarith

/-- Pure-`ℕ` Cauchy-Schwarz inequality (zero `ℤ`, zero `ℝ`). -/
private lemma nat_cauchy_schwarz (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ u ∈ S, f u) ^ 2 ≤ S.card * ∑ u ∈ S, (f u) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcross : 2 * f a * (∑ u ∈ s, f u) ≤ s.card * (f a) ^ 2 + ∑ u ∈ s, (f u) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ s, 2 * f a * f u
          ≤ ∑ u ∈ s, ((f a) ^ 2 + (f u) ^ 2) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rcases le_total (f a) (f u) with h | h <;> nlinarith
        _ = (∑ _u ∈ s, (f a) ^ 2) + ∑ u ∈ s, (f u) ^ 2 := Finset.sum_add_distrib
        _ = s.card * (f a) ^ 2 + ∑ u ∈ s, (f u) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    nlinarith

/-- Exact zero-gap valuation sum on a single dyadic ray `Ray N u`. -/
theorem ray_valuation_sum_exact (N u : ℕ) :
    2 * (∑ n ∈ Ray N u, padicValNat 2 (a n)) + (Ray N u).card = (Ray N u).card ^ 2 := by
  have hinj : Set.InjOn (fun n => padicValNat 2 (a n)) (Ray N u : Set ℕ) := by
    intro x hx y hy heq
    have hxI := (Finset.mem_filter.mp hx).1
    have hxu := (Finset.mem_filter.mp hx).2
    have hyI := (Finset.mem_filter.mp hy).1
    have hyu := (Finset.mem_filter.mp hy).2
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hxI).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hyI).1
    dsimp only at heq
    have ha_eq : a x = a y := by
      rw [← Nat.pow_padicValNat_mul_divMaxPow 2 (a x),
        ← Nat.pow_padicValNat_mul_divMaxPow 2 (a y), hxu, hyu, heq]
    exact injection x y hx1 hy1 ha_eq
  let E := (Ray N u).image (fun n => padicValNat 2 (a n))
  have hE_card : E.card = (Ray N u).card := Finset.card_image_of_injOn hinj
  have hE_down : ∀ x ∈ E, ∀ r : ℕ, r ≤ x → r ∈ E := by
    intro x hx r hrx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnI, hnu⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    obtain ⟨m, hm1, hmN, hma⟩ := exists_lower_pow_in_prefix hn1 hnN hrx
    have hu_odd : Odd u := hnu ▸ divMaxPow_odd (a_pos hn1)
    have hmu : (a m).divMaxPow 2 = u := by
      rw [hma, hnu]; exact odd_divMaxPow_pow r u hu_odd
    have hmv : padicValNat 2 (a m) = r := by
      rw [hma, hnu]; exact odd_padicValNat_pow r u hu_odd
    exact Finset.mem_image.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hmu⟩, hmv⟩
  have hE_eq : E = Finset.range (Ray N u).card := by
    rw [← hE_card]
    exact finset_eq_range_of_downward_closed hE_down
  have hsum_eq : ∑ n ∈ Ray N u, padicValNat 2 (a n) = ∑ r ∈ Finset.range (Ray N u).card, r := by
    rw [← hE_eq, Finset.sum_image hinj]
  rw [hsum_eq]
  exact two_mul_sum_range_add (Ray N u).card

/-- Generic fiberwise zero-gap identity + Cauchy-Schwarz on any subset of odd parts `T ⊆ OddParts N`. -/
private lemma class_valuation_exact_and_cs (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    let Idx := (Finset.Icc 1 N).filter (fun n => P ((a n).divMaxPow 2))
    let S := (OddParts N).filter P
    2 * (∑ n ∈ Idx, padicValNat 2 (a n)) + Idx.card = ∑ u ∈ S, (Ray N u).card ^ 2 ∧
    Idx.card ^ 2 ≤ S.card * (2 * (∑ n ∈ Idx, padicValNat 2 (a n)) + Idx.card) := by
  intro Idx S
  have hmaps : ∀ n ∈ Idx, (a n).divMaxPow 2 ∈ S := by
    intro n hn
    obtain ⟨hnI, hP⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, hnI, rfl⟩, hP⟩
  have hfiber : ∀ u ∈ S, Idx.filter (fun n => (a n).divMaxPow 2 = u) = Ray N u := by
    intro u hu
    have hPu : P u := (Finset.mem_filter.mp hu).2
    ext n
    simp only [Idx, Ray, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnI, _⟩, hnu⟩; exact ⟨hnI, hnu⟩
    · rintro ⟨hnI, hnu⟩; exact ⟨⟨hnI, hnu ▸ hPu⟩, hnu⟩
  have hcard_sum : Idx.card = ∑ u ∈ S, (Ray N u).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl fun u hu => by rw [hfiber u hu]
  have hval_sum : ∑ n ∈ Idx, padicValNat 2 (a n) =
      ∑ u ∈ S, ∑ n ∈ Ray N u, padicValNat 2 (a n) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun u hu => by rw [hfiber u hu]
  have hexact : 2 * (∑ n ∈ Idx, padicValNat 2 (a n)) + Idx.card =
      ∑ u ∈ S, (Ray N u).card ^ 2 := by
    rw [hval_sum, hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => ray_valuation_sum_exact N u
  refine ⟨hexact, ?_⟩
  rw [hexact, hcard_sum]
  exact nat_cauchy_schwarz S (fun u => (Ray N u).card)

end Helpers

/-- **Unconditional Exact Total 2-Adic Valuation Identity**:
for every `N : ℕ`, `2 * ∑_{n=1}^N v₂(a n) + N = ∑_{u ∈ OddParts N} (Ray N u).card ^ 2`. -/
theorem unconditional_total_valuation_identity (N : ℕ) :
    2 * (∑ n ∈ Finset.Icc 1 N, padicValNat 2 (a n)) + N =
      ∑ u ∈ OddParts N, (Ray N u).card ^ 2 := by
  have h := (class_valuation_exact_and_cs N (fun _ => True)).1
  have hIdx : (Finset.Icc 1 N).filter (fun _ => True) = Finset.Icc 1 N := by simp
  have hS : (OddParts N).filter (fun _ => True) = OddParts N := by simp
  rw [hIdx, hS, Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h

/-- **Unconditional Class-1 Cauchy-Schwarz Valuation Bound**:
`(Idx1 N).card ^ 2 ≤ (S1 N).card * (2 * ∑_{n ∈ Idx1 N} v₂(a n) + (Idx1 N).card)`. -/
theorem unconditional_class1_valuation_cs (N : ℕ) :
    (Idx1 N).card ^ 2 ≤
      (S1 N).card * (2 * (∑ n ∈ Idx1 N, padicValNat 2 (a n)) + (Idx1 N).card) :=
  (class_valuation_exact_and_cs N (fun u => u % 4 = 1)).2

/-- **Unconditional Class-3 Cauchy-Schwarz Valuation Bound**:
`(Idx3 N).card ^ 2 ≤ (S3 N).card * (2 * ∑_{n ∈ Idx3 N} v₂(a n) + (Idx3 N).card)`. -/
theorem unconditional_class3_valuation_cs (N : ℕ) :
    (Idx3 N).card ^ 2 ≤
      (S3 N).card * (2 * (∑ n ∈ Idx3 N, padicValNat 2 (a n)) + (Idx3 N).card) :=
  (class_valuation_exact_and_cs N (fun u => u % 4 = 3)).2

/-- Unconditional lower bound `N / 3 ≤ (Idx1 N).card` for every `N : ℕ`. -/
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

/-- **Unconditional Positive-Linear-Density Corollary**:
whenever the average 2-adic valuation on class 1 up to `N` is at most `C`
(`∑_{n ∈ Idx1 N} v₂(a n) ≤ C * (Idx1 N).card`), distinct odd terms `≡ 1 (mod 4)` up to `N`
immediately achieve positive linear density: `N / 3 ≤ (2 * C + 1) * (S1 N).card`. -/
theorem unconditional_linear_density_of_bounded_avg_val {N C : ℕ}
    (havg : ∑ n ∈ Idx1 N, padicValNat 2 (a n) ≤ C * (Idx1 N).card) :
    N / 3 ≤ (2 * C + 1) * (S1 N).card := by
  by_cases h0 : (Idx1 N).card = 0
  · have hge := card_Idx1_ge N
    omega
  · have hcs := unconditional_class1_valuation_cs N
    have hmul : (Idx1 N).card * (Idx1 N).card ≤ (Idx1 N).card * ((2 * C + 1) * (S1 N).card) := by
      have h1 : 2 * (∑ n ∈ Idx1 N, padicValNat 2 (a n)) + (Idx1 N).card ≤
          (2 * C + 1) * (Idx1 N).card := by nlinarith
      have h2 := Nat.mul_le_mul_left (S1 N).card h1
      have hsq : (Idx1 N).card ^ 2 = (Idx1 N).card * (Idx1 N).card := sq _
      have hr : (S1 N).card * ((2 * C + 1) * (Idx1 N).card) =
          (Idx1 N).card * ((2 * C + 1) * (S1 N).card) := by ring
      omega
    have hle := Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero h0)
    exact (card_Idx1_ge N).trans hle

/-- **Unconditional Logarithmic Cauchy-Schwarz Bound** (using `v₂(a n) ≤ Nat.log 2 (a n)`):
`(Idx1 N).card ^ 2 ≤ (S1 N).card * (2 * ∑_{n ∈ Idx1 N} Nat.log 2 (a n) + (Idx1 N).card)`. -/
theorem unconditional_class1_log_cs (N : ℕ) :
    (Idx1 N).card ^ 2 ≤
      (S1 N).card * (2 * (∑ n ∈ Idx1 N, Nat.log 2 (a n)) + (Idx1 N).card) := by
  have hle : ∑ n ∈ Idx1 N, padicValNat 2 (a n) ≤ ∑ n ∈ Idx1 N, Nat.log 2 (a n) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hpos : 0 < a n := a_pos hn1
    have hpow : 2 ^ padicValNat 2 (a n) ≤ a n := by
      have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
      have hdm_pos : 0 < (a n).divMaxPow 2 := (divMaxPow_odd hpos).pos
      calc 2 ^ padicValNat 2 (a n)
          ≤ 2 ^ padicValNat 2 (a n) * (a n).divMaxPow 2 := Nat.le_mul_of_pos_right _ hdm_pos
        _ = a n := hspec
    have hlog := Nat.log_mono_right (b := 2) hpow
    rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
  exact (unconditional_class1_valuation_cs N).trans
    (Nat.mul_le_mul_left _ (by omega))

end OMA.Odd266.UnconditionalDyadicRayCauchySchwarz
