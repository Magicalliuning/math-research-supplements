import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Dyadic-Ray Sum Decomposition, Exponential Convexity, and Quadratic Lower Bounds

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We establish a completely unconditional, pure-`ℕ` (zero `ℝ`, zero `ℤ`, zero `sorry`) two-sided
structural barrier connecting the prefix sum `∑_{n=1}^N a n` of OEIS A266191 to the counts of
distinct odd parts `S1 N` (`≡ 1 mod 4`) and `S3 N` (`≡ 3 mod 4`) appearing among `a 1, ..., a N`:

1. **Exact Dyadic-Ray Prefix-Sum Identity** (`ray_sum_exact`,
   `unconditional_prefix_sum_ray_decomp`, `unconditional_class1_sum_ray_decomp`,
   `unconditional_class3_sum_ray_decomp`):
   Because every odd ray `u` occupies the exact contiguous zero-gap exponent block
   `{0, 1, ..., (Ray N u).card - 1}` up to `N`:
   - `∑ n ∈ Ray N u, a n = (2 ^ (Ray N u).card - 1) * u`
   - `∑ n ∈ Finset.Icc 1 N, a n = ∑ u ∈ OddParts N, (2 ^ (Ray N u).card - 1) * u`

2. **Exponential Convexity Lower Bound** (`unconditional_class1_sum_exp_convexity`,
   `unconditional_class3_sum_exp_convexity`):
   Using the pure-`ℕ` integer tangent-line inequality `2^q * (c + 1) ≤ 2^c + 2^q * q`, for ALL
   `N, q : ℕ`:
   - `2 ^ q * ((Idx1 N).card + (S1 N).card) ≤ (∑ n ∈ Idx1 N, a n) + (S1 N).card + 2 ^ q * q * (S1 N).card`
   - `2 ^ q * ((Idx3 N).card + (S3 N).card) ≤ (∑ n ∈ Idx3 N, a n) + (S3 N).card + 2 ^ q * q * (S3 N).card`

3. **Unconditional Odd-Part Density from ANY Prefix-Sum Bound**
   (`unconditional_sum_bound_implies_odd_parts_lower`,
   `unconditional_poly_sum_implies_n_over_log_odd_parts`,
   `unconditional_subexp_sum_implies_infinitely_many_both_classes`):
   - For ALL `N, M : ℕ`, if `∑ n ∈ Finset.Icc 1 N, a n ≤ 2 ^ M`, then BOTH:
     `(Idx1 N).card ≤ (M + 1) * (S1 N).card` AND `(Idx3 N).card ≤ (M + 1) * (S3 N).card`!
   - In particular, any polynomial prefix sum `∑_{n=1}^N a n ≤ N ^ k` (`k ≥ 1`) immediately forces
     `Ω(N / log N)` distinct odd parts in **BOTH** residue classes modulo 4 (`≡ 1` and `≡ 3`),
     and any cofinal sub-exponential prefix sum `∑_{n=1}^N a n ≤ 2 ^ (N / c)` immediately forces
     infinitely many distinct odd parts in BOTH residue classes modulo 4!

4. **Unconditional Quadratic Sum Lower Bounds** (`unconditional_class1_quad_lower`,
   `unconditional_class3_quad_lower`):
   - `2 * (S1 N).card ^ 2 ≤ (∑ n ∈ Idx1 N, a n) + (S1 N).card`
   - `2 * (S3 N).card ^ 2 + (S3 N).card ≤ ∑ n ∈ Idx3 N, a n`
-/

namespace OMA.Odd266.UnconditionalRaySumConvexity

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

private lemma geom_sum_two (c : ℕ) : ∑ r ∈ Finset.range c, 2 ^ r = 2 ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega

/-- Pure-`ℕ` tangent-line convexity inequality for `c ↦ 2 ^ c` at integer slope `q`. -/
private lemma nat_two_pow_tangent (q c : ℕ) : 2 ^ q * (c + 1) ≤ 2 ^ c + 2 ^ q * q := by
  rcases le_or_gt c q with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · have : 2 ^ c * (c + 1) = 2 ^ c + 2 ^ c * c := by ring
      omega
    · have h2 : 2 ^ q * (c + 1) ≤ 2 ^ q * q := Nat.mul_le_mul_left _ hlt
      exact h2.trans (Nat.le_add_left _ _)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
    have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have hmul : 2 ^ q * (k + 1) ≤ 2 ^ q * 2 ^ k := Nat.mul_le_mul_left _ hk
    have hpow : 2 ^ (q + k) = 2 ^ q * 2 ^ k := pow_add 2 q k
    have hlin : 2 ^ q * (q + k + 1) = 2 ^ q * (k + 1) + 2 ^ q * q := by ring
    omega

/-- Every finite set `T ⊆ ℕ` satisfies `T.card ^ 2 ≤ 2 * (∑ x ∈ T, x) + T.card`. -/
private lemma sum_finset_ge_sq (T : Finset ℕ) :
    T.card ^ 2 ≤ 2 * (∑ x ∈ T, x) + T.card := by
  generalize hc : T.card = c
  induction c generalizing T with
  | zero =>
    have h0 : T = ∅ := Finset.card_eq_zero.mp hc
    subst h0; simp
  | succ c ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.max' hne
    have hm : m ∈ T := Finset.max'_mem T hne
    let S := T.erase m
    have hScard : S.card = c := by
      rw [Finset.card_erase_of_mem hm, hc]; omega
    have hSsub : S ⊆ Finset.range m := by
      intro x hx
      have hne_xm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
      have hle : x ≤ m := Finset.le_max' T x hxT
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne_xm)
    have hcm : c ≤ m := by
      have := Finset.card_le_card hSsub
      rw [Finset.card_range, hScard] at this
      exact this
    have hih := ih S hScard
    have hsum : ∑ x ∈ T, x = m + ∑ x ∈ S, x := (Finset.add_sum_erase T _ hm).symm
    rw [hsum]
    nlinarith

/-- Exact ray-sum formula: along any odd ray `u`, the sum of terms in `a 1, ..., a N`
with odd part `u` equals `(2 ^ (Ray N u).card - 1) * u`. -/
theorem ray_sum_exact (N u : ℕ) :
    ∑ n ∈ Ray N u, a n = (2 ^ (Ray N u).card - 1) * u := by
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
  have hpoint : ∑ n ∈ Ray N u, a n = ∑ n ∈ Ray N u, 2 ^ padicValNat 2 (a n) * u := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnu : (a n).divMaxPow 2 = u := (Finset.mem_filter.mp hn).2
    rw [← hnu, Nat.pow_padicValNat_mul_divMaxPow 2 (a n)]
  have hsum_pow : ∑ n ∈ Ray N u, 2 ^ padicValNat 2 (a n) = ∑ r ∈ E, 2 ^ r :=
    (Finset.sum_image (f := fun r => 2 ^ r) hinj).symm
  rw [hpoint, ← Finset.sum_mul, hsum_pow, hE_eq, geom_sum_two]

private lemma class_sum_ray_decomp_and_convexity (N q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    let Idx := (Finset.Icc 1 N).filter (fun n => P ((a n).divMaxPow 2))
    let S := (OddParts N).filter P
    (∑ n ∈ Idx, a n = ∑ u ∈ S, (2 ^ (Ray N u).card - 1) * u) ∧
    (2 ^ q * (Idx.card + S.card) ≤ (∑ n ∈ Idx, a n) + S.card + 2 ^ q * q * S.card) := by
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
  have hsum_decomp : ∑ n ∈ Idx, a n = ∑ u ∈ S, (2 ^ (Ray N u).card - 1) * u := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun u hu => by rw [hfiber u hu, ray_sum_exact]
  refine ⟨hsum_decomp, ?_⟩
  have hpoint : ∀ u ∈ S,
      2 ^ q * ((Ray N u).card + 1) ≤ (2 ^ (Ray N u).card - 1) * u + 1 + 2 ^ q * q := by
    intro u hu
    have huO : u ∈ OddParts N := (Finset.mem_filter.mp hu).1
    obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp huO
    have hu_pos : 1 ≤ (a n).divMaxPow 2 := (divMaxPow_odd (a_pos (Finset.mem_Icc.mp hnI).1)).pos
    have hpow_pos : 1 ≤ 2 ^ (Ray N ((a n).divMaxPow 2)).card := Nat.one_le_two_pow
    have hmul_ge : 2 ^ (Ray N ((a n).divMaxPow 2)).card - 1 ≤
        (2 ^ (Ray N ((a n).divMaxPow 2)).card - 1) * (a n).divMaxPow 2 :=
      Nat.le_mul_of_pos_right _ hu_pos
    have htan := nat_two_pow_tangent q (Ray N ((a n).divMaxPow 2)).card
    omega
  have htot := Finset.sum_le_sum hpoint
  have hlhs : ∑ u ∈ S, 2 ^ q * ((Ray N u).card + 1) = 2 ^ q * (Idx.card + S.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hcard_sum, Finset.sum_const, smul_eq_mul,
      mul_one]
  have hrhs : ∑ u ∈ S, ((2 ^ (Ray N u).card - 1) * u + 1 + 2 ^ q * q) =
      (∑ n ∈ Idx, a n) + S.card + 2 ^ q * q * S.card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsum_decomp,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul, mul_comm S.card]
  omega

private lemma odd_parts_lower_of_class_sum_bound {N M : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hsum : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => P ((a n).divMaxPow 2)), a n ≤ 2 ^ M) :
    ((Finset.Icc 1 N).filter (fun n => P ((a n).divMaxPow 2))).card ≤
      (M + 1) * ((OddParts N).filter P).card := by
  have hconv := (class_sum_ray_decomp_and_convexity N (M + 1) P).2
  set Idx := (Finset.Icc 1 N).filter (fun n => P ((a n).divMaxPow 2))
  set S := (OddParts N).filter P
  by_contra! hgt
  have hge : (M + 1) * S.card + 1 ≤ Idx.card := hgt
  have hstep1 : 2 ^ (M + 1) * ((M + 1) * S.card + 1 + S.card) ≤ 2 ^ (M + 1) * (Idx.card + S.card) :=
    Nat.mul_le_mul_left _ (by omega)
  have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ, mul_comm]
  have hpow_pos : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hlin : 2 ^ (M + 1) * ((M + 1) * S.card + 1 + S.card) =
      2 ^ (M + 1) * (M + 1) * S.card + 2 ^ (M + 1) + 2 ^ (M + 1) * S.card := by ring
  have hSge : S.card ≤ 2 ^ (M + 1) * S.card :=
    Nat.le_mul_of_pos_left S.card (by positivity)
  omega

end Helpers

/-- **Unconditional Exact Prefix-Sum Dyadic-Ray Decomposition**:
`∑_{n=1}^N a n = ∑_{u ∈ OddParts N} (2 ^ (Ray N u).card - 1) * u`. -/
theorem unconditional_prefix_sum_ray_decomp (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n = ∑ u ∈ OddParts N, (2 ^ (Ray N u).card - 1) * u := by
  have h := (class_sum_ray_decomp_and_convexity N 0 (fun _ => True)).1
  have hIdx : (Finset.Icc 1 N).filter (fun _ => True) = Finset.Icc 1 N := by simp
  have hS : (OddParts N).filter (fun _ => True) = OddParts N := by simp
  simpa only [hIdx, hS] using h

/-- Exact dyadic-ray sum decomposition on class 1 (`oddPart ≡ 1 mod 4`). -/
theorem unconditional_class1_sum_ray_decomp (N : ℕ) :
    ∑ n ∈ Idx1 N, a n = ∑ u ∈ S1 N, (2 ^ (Ray N u).card - 1) * u :=
  (class_sum_ray_decomp_and_convexity N 0 (fun u => u % 4 = 1)).1

/-- Exact dyadic-ray sum decomposition on class 3 (`oddPart ≡ 3 mod 4`). -/
theorem unconditional_class3_sum_ray_decomp (N : ℕ) :
    ∑ n ∈ Idx3 N, a n = ∑ u ∈ S3 N, (2 ^ (Ray N u).card - 1) * u :=
  (class_sum_ray_decomp_and_convexity N 0 (fun u => u % 4 = 3)).1

/-- **Unconditional Class-1 Exponential Convexity Bound** for all `N, q : ℕ`. -/
theorem unconditional_class1_sum_exp_convexity (N q : ℕ) :
    2 ^ q * ((Idx1 N).card + (S1 N).card) ≤
      (∑ n ∈ Idx1 N, a n) + (S1 N).card + 2 ^ q * q * (S1 N).card :=
  (class_sum_ray_decomp_and_convexity N q (fun u => u % 4 = 1)).2

/-- **Unconditional Class-3 Exponential Convexity Bound** for all `N, q : ℕ`. -/
theorem unconditional_class3_sum_exp_convexity (N q : ℕ) :
    2 ^ q * ((Idx3 N).card + (S3 N).card) ≤
      (∑ n ∈ Idx3 N, a n) + (S3 N).card + 2 ^ q * q * (S3 N).card :=
  (class_sum_ray_decomp_and_convexity N q (fun u => u % 4 = 3)).2

/-- **Unconditional Odd-Part Density from ANY Prefix-Sum Bound**:
for ALL `N, M : ℕ`, `∑_{n=1}^N a n ≤ 2 ^ M` immediately forces BOTH
`(Idx1 N).card ≤ (M + 1) * (S1 N).card` AND `(Idx3 N).card ≤ (M + 1) * (S3 N).card`. -/
theorem unconditional_sum_bound_implies_odd_parts_lower {N M : ℕ}
    (hsum : ∑ n ∈ Finset.Icc 1 N, a n ≤ 2 ^ M) :
    (Idx1 N).card ≤ (M + 1) * (S1 N).card ∧ (Idx3 N).card ≤ (M + 1) * (S3 N).card := by
  have h1 : ∑ n ∈ Idx1 N, a n ≤ 2 ^ M :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum
  have h3 : ∑ n ∈ Idx3 N, a n ≤ 2 ^ M :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum
  exact ⟨odd_parts_lower_of_class_sum_bound (fun u => u % 4 = 1) h1,
    odd_parts_lower_of_class_sum_bound (fun u => u % 4 = 3) h3⟩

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

/-- Unconditional lower bound `2 * ((N - 1) / 3) ≤ (Idx3 N).card` for every `N : ℕ`. -/
theorem card_Idx3_ge (N : ℕ) : 2 * ((N - 1) / 3) ≤ (Idx3 N).card := by
  let m := (N - 1) / 3
  let A := (Finset.range m).image (fun k => 3 * k + 3)
  let B := (Finset.range m).image (fun k => 3 * k + 4)
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
  have hB_card : B.card = m := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨k2, _, h⟩ := Finset.mem_image.mp hxB
    omega
  have hsub : A ∪ B ⊆ Idx3 N := by
    intro n hn
    rcases Finset.mem_union.mp hn with hA | hB
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hA
      have hk' := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)]
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB
      have hk' := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [divMaxPow_a_mod_four (by omega), if_neg (by omega)]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hcard
  omega

/-- **Unconditional `Ω(N / log N)` Distinct Odd Parts in BOTH Classes from ANY Polynomial Prefix Sum**:
if `∑_{n=1}^N a n ≤ N ^ k` (`k ≥ 1`), then
`N / 3 ≤ (k * (Nat.log 2 N + 1) + 1) * (S1 N).card` AND
`2 * ((N - 1) / 3) ≤ (k * (Nat.log 2 N + 1) + 1) * (S3 N).card`. -/
theorem unconditional_poly_sum_implies_n_over_log_odd_parts {N k : ℕ}
    (hsum : ∑ n ∈ Finset.Icc 1 N, a n ≤ N ^ k) :
    N / 3 ≤ (k * (Nat.log 2 N + 1) + 1) * (S1 N).card ∧
    2 * ((N - 1) / 3) ≤ (k * (Nat.log 2 N + 1) + 1) * (S3 N).card := by
  let M := k * (Nat.log 2 N + 1)
  have hNlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hNk : N ^ k ≤ 2 ^ M := by
    calc N ^ k ≤ (2 ^ (Nat.log 2 N + 1)) ^ k := Nat.pow_le_pow_left hNlt.le k
      _ = 2 ^ ((Nat.log 2 N + 1) * k) := (pow_mul 2 _ _).symm
      _ = 2 ^ M := by dsimp only [M]; rw [mul_comm]
  obtain ⟨h1, h3⟩ := unconditional_sum_bound_implies_odd_parts_lower (hsum.trans hNk)
  exact ⟨(card_Idx1_ge N).trans h1, (card_Idx3_ge N).trans h3⟩

/-- **Unconditional Sub-Exponential Sum Implies Infinitely Many Odd Parts in BOTH Classes**:
if for every `c ≥ 1` there exists `N ≥ 3 * c + 1` with `∑_{n=1}^N a n ≤ 2 ^ (N / c)`, then
both `(S1 N).card` and `(S3 N).card` are unbounded. -/
theorem unconditional_subexp_sum_implies_infinitely_many_both_classes
    (hsub : ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 3 * c + 1 ≤ N ∧ ∑ n ∈ Finset.Icc 1 N, a n ≤ 2 ^ (N / c)) :
    ∀ B : ℕ, ∃ N : ℕ, B ≤ (S1 N).card ∧ B ≤ (S3 N).card := by
  intro B
  let c := 6 * (B + 1)
  obtain ⟨N, hN, hsum⟩ := hsub c (by dsimp only [c]; omega)
  obtain ⟨h1, h3⟩ := unconditional_sum_bound_implies_odd_parts_lower hsum
  have hi1 := card_Idx1_ge N
  have hi3 := card_Idx3_ge N
  have hq_pos : 1 ≤ N / c := by
    have : c ≤ N := by dsimp only [c]; omega
    exact Nat.div_pos this (by dsimp only [c]; omega)
  have hN_ge : c * (N / c) ≤ N := Nat.mul_div_le N c
  have hB1 : B ≤ (S1 N).card := by
    by_contra! hlt
    have hle1 : (N / c + 1) * (S1 N).card ≤ (N / c + 1) * B := Nat.mul_le_mul_left _ (by omega)
    have h3q : 2 * (B + 1) * (N / c) ≤ N / 3 := by
      have : 3 * (2 * (B + 1) * (N / c)) = c * (N / c) := by dsimp only [c]; ring
      omega
    have hstrict : (N / c + 1) * B < 2 * (B + 1) * (N / c) := by nlinarith
    omega
  have hB3 : B ≤ (S3 N).card := by
    by_contra! hlt
    have hle3 : (N / c + 1) * (S3 N).card ≤ (N / c + 1) * B := Nat.mul_le_mul_left _ (by omega)
    have h3q : 2 * (B + 1) * (N / c) ≤ 2 * ((N - 1) / 3) := by
      have h1' : 6 * (B + 1) * (N / c) ≤ N := by simpa only [c] using hN_ge
      have hdiv : (B + 1) * (N / c) ≤ (N - 1) / 3 := by
        have h3le : 3 * ((B + 1) * (N / c)) + 1 ≤ N := by nlinarith
        omega
      have h2eq : 2 * (B + 1) * (N / c) = 2 * ((B + 1) * (N / c)) := by ring
      omega
    have hstrict : (N / c + 1) * B < 2 * (B + 1) * (N / c) := by nlinarith
    omega
  exact ⟨N, hB1, hB3⟩

/-- **Unconditional Class-1 Quadratic Prefix-Sum Lower Bound**:
`2 * (S1 N).card ^ 2 ≤ (∑ n ∈ Idx1 N, a n) + (S1 N).card`. -/
theorem unconditional_class1_quad_lower (N : ℕ) :
    2 * (S1 N).card ^ 2 ≤ (∑ n ∈ Idx1 N, a n) + (S1 N).card := by
  have hinj : Set.InjOn (fun u => u / 4) (S1 N : Set ℕ) := by
    intro x hx y hy hxy
    have hx1 : x % 4 = 1 := (Finset.mem_filter.mp hx).2
    have hy1 : y % 4 = 1 := (Finset.mem_filter.mp hy).2
    dsimp only at hxy
    omega
  let Q := (S1 N).image (fun u => u / 4)
  have hQcard : Q.card = (S1 N).card := Finset.card_image_of_injOn hinj
  have hQsq : (S1 N).card ^ 2 ≤ 2 * (∑ q ∈ Q, q) + (S1 N).card := by
    rw [← hQcard]
    exact sum_finset_ge_sq Q
  have hQsum : ∑ q ∈ Q, q = ∑ u ∈ S1 N, u / 4 := Finset.sum_image hinj
  have hUsum : ∑ u ∈ S1 N, u = 4 * (∑ u ∈ S1 N, u / 4) + (S1 N).card := by
    calc ∑ u ∈ S1 N, u = ∑ u ∈ S1 N, (4 * (u / 4) + 1) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu1 : u % 4 = 1 := (Finset.mem_filter.mp hu).2
          omega
      _ = (∑ u ∈ S1 N, 4 * (u / 4)) + ∑ _u ∈ S1 N, 1 := Finset.sum_add_distrib
      _ = 4 * (∑ u ∈ S1 N, u / 4) + (S1 N).card := by
          rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  have hle_sum : ∑ u ∈ S1 N, u ≤ ∑ n ∈ Idx1 N, a n := by
    rw [unconditional_class1_sum_ray_decomp]
    refine Finset.sum_le_sum fun u hu => ?_
    have huO : u ∈ OddParts N := (Finset.mem_filter.mp hu).1
    obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp huO
    have hmem_ray : n ∈ Ray N ((a n).divMaxPow 2) := Finset.mem_filter.mpr ⟨hnI, rfl⟩
    have hcard_pos : 1 ≤ (Ray N ((a n).divMaxPow 2)).card := Finset.card_pos.mpr ⟨n, hmem_ray⟩
    have hpow2 : 2 ≤ 2 ^ (Ray N ((a n).divMaxPow 2)).card := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (Ray N ((a n).divMaxPow 2)).card := Nat.pow_le_pow_right (by decide) hcard_pos
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **Unconditional Class-3 Quadratic Prefix-Sum Lower Bound**:
`2 * (S3 N).card ^ 2 + (S3 N).card ≤ ∑ n ∈ Idx3 N, a n`. -/
theorem unconditional_class3_quad_lower (N : ℕ) :
    2 * (S3 N).card ^ 2 + (S3 N).card ≤ ∑ n ∈ Idx3 N, a n := by
  have hinj : Set.InjOn (fun u => u / 4) (S3 N : Set ℕ) := by
    intro x hx y hy hxy
    have hx3 : x % 4 = 3 := (Finset.mem_filter.mp hx).2
    have hy3 : y % 4 = 3 := (Finset.mem_filter.mp hy).2
    dsimp only at hxy
    omega
  let Q := (S3 N).image (fun u => u / 4)
  have hQcard : Q.card = (S3 N).card := Finset.card_image_of_injOn hinj
  have hQsq : (S3 N).card ^ 2 ≤ 2 * (∑ q ∈ Q, q) + (S3 N).card := by
    rw [← hQcard]
    exact sum_finset_ge_sq Q
  have hQsum : ∑ q ∈ Q, q = ∑ u ∈ S3 N, u / 4 := Finset.sum_image hinj
  have hUsum : ∑ u ∈ S3 N, u = 4 * (∑ u ∈ S3 N, u / 4) + 3 * (S3 N).card := by
    calc ∑ u ∈ S3 N, u = ∑ u ∈ S3 N, (4 * (u / 4) + 3) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu3 : u % 4 = 3 := (Finset.mem_filter.mp hu).2
          omega
      _ = (∑ u ∈ S3 N, 4 * (u / 4)) + ∑ _u ∈ S3 N, 3 := Finset.sum_add_distrib
      _ = 4 * (∑ u ∈ S3 N, u / 4) + 3 * (S3 N).card := by
          rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm (S3 N).card 3]
  have hle_sum : ∑ u ∈ S3 N, u ≤ ∑ n ∈ Idx3 N, a n := by
    rw [unconditional_class3_sum_ray_decomp]
    refine Finset.sum_le_sum fun u hu => ?_
    have huO : u ∈ OddParts N := (Finset.mem_filter.mp hu).1
    obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp huO
    have hmem_ray : n ∈ Ray N ((a n).divMaxPow 2) := Finset.mem_filter.mpr ⟨hnI, rfl⟩
    have hcard_pos : 1 ≤ (Ray N ((a n).divMaxPow 2)).card := Finset.card_pos.mpr ⟨n, hmem_ray⟩
    have hpow2 : 2 ≤ 2 ^ (Ray N ((a n).divMaxPow 2)).card := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (Ray N ((a n).divMaxPow 2)).card := Nat.pow_le_pow_right (by decide) hcard_pos
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

end OMA.Odd266.UnconditionalRaySumConvexity
