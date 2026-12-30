import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Fibbinary 2-Adic Coset Counting, Mod-16 Obstruction, Bit-Weight Cap, and Golden-Floor Prefix Bounds

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only):

1. **Exact Fibonacci Counting of Fibbinary Integers (`unconditional_card_fibbinary_lt_two_pow`,
   `unconditional_card_odd_fibbinary_lt_two_pow`)**:
   - `|{x < 2 ^ r : IsFibbinary x}| = Nat.fib (r + 2)` for every `r : ℕ`.
   - `|{x < 2 ^ r : Odd x ∧ IsFibbinary x}| = Nat.fib r` for every `r ≥ 1`.

2. **Exact Top-Bit Split & Golden-Floor Inequalities (`unconditional_card_odd_fibbinary_top_bit_one`,
   `unconditional_card_odd_fibbinary_top_bit_zero`, `unconditional_uniform_fibbinary_golden_bounds`)**:
   - Among the `Nat.fib r` odd Fibbinary residues `< 2 ^ r`, exactly `Nat.fib (r - 2)` have bit
     `r - 1 = 1` (`r ≥ 3`) and exactly `Nat.fib (r - 1)` have bit `r - 1 = 0` (`r ≥ 2`).
   - For every `r ≥ 6`, `100 * Nat.fib (r - 2) ≤ 39 * Nat.fib r` (matching `39/100 > 1/φ² ≈ 0.3820`),
     and for every `r ≥ 4`, `5 * Nat.fib (r - 2) ≤ 2 * Nat.fib r` (matching the uniform `11`-collision
     rate `1/(2φ²) ≈ 0.1910 < 1/5` of our golden-floor `6^d`-base reductions `R23`/`R24`).

3. **Unconditional Binary Hamming-Weight Cap (`unconditional_fibbinary_bitweight_le`,
   `unconditional_triple_product_bitweight_le`)**:
   Every Fibbinary integer `< 2 ^ L` — in particular every triple product
   `a (n + 1) * a (n + 2) * a (n + 3) < 2 ^ L` (`n ≥ 1`) — has at most `(L + 1) / 2` set bits.

4. **Unconditional Mod-16 Triple Obstruction (`unconditional_mod16_triple_obstruction`)**:
   For every `n ≥ 1`, the odd part of `a (n + 1) * a (n + 2) * a (n + 3)` satisfies
   `((a (n + 1) * a (n + 2) * a (n + 3)).divMaxPow 2) % 16 ∈ ({1, 5, 9} : Finset ℕ)`
   — in particular it NEVER equals `13 (mod 16)`.

5. **Exact 2-Adic Coset Confinement & Forbidden Residue Count
   (`unconditional_2adic_coset_confinement`, `unconditional_2adic_forbidden_class_count`)**:
   At every step `n ≥ 1` and every bit-width `r ≥ 1`, the next odd part `(a (n + 3)).divMaxPow 2 % 2 ^ r`
   is confined to a multiplicative Fibbinary coset of exact size `Nat.fib r`, leaving exactly
   `2 ^ (r - 2) - Nat.fib r` strictly forbidden odd residues modulo `2 ^ r` inside its own
   forced mod-4 residue class (`r ≥ 2`).

6. **Unconditional Distinctness of Consecutive Triple Products
   (`unconditional_consecutive_triple_products_ne`)**:
   For every `n ≥ 1`, `a (n + 1) * a (n + 2) * a (n + 3) ≠ a (n + 2) * a (n + 3) * a (n + 4)`.
-/

namespace OMA.Odd266.UnconditionalFibbinaryCosetsAndMod16Obstruction

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Set of legal odd residues `z < 2 ^ r` whose product with `(u (n+1) * u (n+2))` is Fibbinary
modulo `2 ^ r`, where `u k = (a k).divMaxPow 2`. -/
noncomputable def LegalCoset (n r : ℕ) : Finset ℕ :=
  let p := (a (n + 1)).divMaxPow 2 * (a (n + 2)).divMaxPow 2
  (Finset.range (2 ^ r)).filter (fun z => Odd z ∧ IsFibbinary (z * p % 2 ^ r))

/-- Set of forbidden odd residues `z < 2 ^ r` in the same mod-4 class as `(a (n + 3)).divMaxPow 2`
whose product with `(u (n+1) * u (n+2))` is NOT Fibbinary modulo `2 ^ r`. -/
noncomputable def ForbiddenClassCoset (n r : ℕ) : Finset ℕ :=
  let p := (a (n + 1)).divMaxPow 2 * (a (n + 2)).divMaxPow 2
  let c := (a (n + 3)).divMaxPow 2 % 4
  (Finset.range (2 ^ r)).filter (fun z => Odd z ∧ z % 4 = c ∧ ¬ IsFibbinary (z * p % 2 ^ r))

section Helpers

private lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i + 1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

private lemma fib_scale (x r : ℕ) : IsFibbinary (x * 2 ^ r) ↔ IsFibbinary x := by
  rw [mul_comm]
  exact fibbinary_pow_two_mul_iff r x

private lemma fib_mod_pow {x r : ℕ} (hx : IsFibbinary x) : IsFibbinary (x % 2 ^ r) := by
  apply (fib_bits _).mpr
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i + 1 < r
  · have hi0 : i < r := by omega
    simp only [hi, hi0, decide_true, Bool.true_and]
    exact (fib_bits x).mp hx i
  · have hfalse : decide (i + 1 < r) = false := decide_eq_false hi
    simp [hfalse]

private lemma fib_join {x y r : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hg : 2 * x < 2 ^ r) : IsFibbinary (x + 2 ^ r * y) := by
  have hlt : x < 2 ^ r := by omega
  have low (i : ℕ) (hi : i < r) : (x + 2 ^ r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2 ^ r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2 ^ r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  apply (fib_bits _).mpr
  intro i
  rcases lt_trichotomy (i + 1) r with h | h | h
  · rw [low i (by omega), low (i + 1) h]
    exact (fib_bits x).mp hx i
  · have htop : x.testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (by
        have hp : 2 ^ r = 2 * 2 ^ i := by rw [← h, pow_succ, mul_comm]
        omega)
      simp [hdiv]
    rw [low i (by omega), htop]
    rfl
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [hj, show j + r + 1 = j + 1 + r by omega, high j, high (j + 1)]
    exact (fib_bits y).mp hy j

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

private lemma divMaxPow_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x * y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  have hox := divMaxPow_odd hx
  have hoy := divMaxPow_odd hy
  have hoxy : Odd (x.divMaxPow 2 * y.divMaxPow 2) := hox.mul hoy
  have hsx := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hsy := Nat.pow_padicValNat_mul_divMaxPow 2 y
  have hmul : x * y = 2 ^ (padicValNat 2 x + padicValNat 2 y) * (x.divMaxPow 2 * y.divMaxPow 2) := by
    rw [pow_add]
    calc x * y = (2 ^ padicValNat 2 x * x.divMaxPow 2) * (2 ^ padicValNat 2 y * y.divMaxPow 2) := by
          rw [hsx, hsy]
      _ = 2 ^ padicValNat 2 x * 2 ^ padicValNat 2 y * (x.divMaxPow 2 * y.divMaxPow 2) := by ring
  rw [hmul]
  exact odd_divMaxPow_pow _ _ hoxy

private lemma odd_fib_mod_four {x : ℕ} (ho : Odd x) (hf : IsFibbinary x) : x % 4 = 1 := by
  have h0 := (fib_bits x).mp hf 0
  have hmod : x % 4 = 1 ∨ x % 4 = 3 := by have := Nat.odd_iff.mp ho; omega
  rcases hmod with h1 | h3
  · exact h1
  · exfalso
    have hb0 : x.testBit 0 = true := by
      rw [Nat.testBit_zero]
      have : x % 2 = 1 := by omega
      simp [this]
    have hb1 : x.testBit 1 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one, Nat.and_comm, Nat.and_one_is_mod]
      have : (x / 2) % 2 = 1 := by omega
      simp [this]
    rw [hb0, hb1] at h0
    exact Bool.noConfusion h0

private lemma fib_four_mul_add_one_iff (y : ℕ) :
    IsFibbinary (4 * y + 1) ↔ IsFibbinary y := by
  constructor
  · intro hf
    apply (fib_bits _).mpr
    intro i
    have h := (fib_bits _).mp hf (i + 2)
    have hbit : ∀ j : ℕ, (4 * y + 1).testBit (j + 2) = y.testBit j := by
      intro j
      rw [Nat.testBit_add, show 4 * y + 1 = 1 + 2 ^ 2 * y by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 2), Nat.div_eq_of_lt (by decide : 1 < 2 ^ 2),
        zero_add]
    rw [hbit i, show i + 2 + 1 = (i + 1) + 2 by omega, hbit (i + 1)] at h
    exact h
  · intro hy
    rw [add_comm]
    exact fib_join (r := 2) (x := 1) (by unfold IsFibbinary; decide) hy (by decide)

private lemma testBit_top_iff {x r : ℕ} (hx : x < 2 ^ (r + 1)) :
    x.testBit r = true ↔ 2 ^ r ≤ x := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hdiv_lt : x / 2 ^ r < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ, mul_comm] using hx
  constructor
  · intro h
    have hmod : (x / 2 ^ r) % 2 ≠ 0 := by simpa using h
    have h1 : x / 2 ^ r = 1 := by
      generalize x / 2 ^ r = q at hdiv_lt hmod
      omega
    have := Nat.div_mul_le_self x (2 ^ r)
    rw [h1, one_mul] at this
    exact this
  · intro hle
    have hge : 1 ≤ x / 2 ^ r := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hle)
    have h1 : x / 2 ^ r = 1 := by
      generalize x / 2 ^ r = q at hdiv_lt hge
      omega
    simp [h1]

private lemma fib_upper_half_iff {r y : ℕ} (hy : y < 2 ^ r) :
    IsFibbinary (2 ^ (r + 1) + y) ↔ IsFibbinary y := by
  constructor
  · intro hf
    have hmod := fib_mod_pow (r := r) hf
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
    rw [hpow, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hy] at hmod
    exact hmod
  · intro hyf
    rw [add_comm]
    have h1 : IsFibbinary 1 := by unfold IsFibbinary; decide
    have hgap : 2 * y < 2 ^ (r + 1) := by rw [pow_succ]; omega
    simpa only [mul_one] using fib_join hyf h1 hgap

private lemma fib_upper_half_gap {r x : ℕ} (hx_lt : x < 2 ^ (r + 2)) (hx_ge : 2 ^ (r + 1) ≤ x)
    (hxf : IsFibbinary x) : x < 2 ^ (r + 1) + 2 ^ r := by
  have hb_top : x.testBit (r + 1) = true := (testBit_top_iff hx_lt).mpr hx_ge
  have hno := (fib_bits x).mp hxf r
  rw [hb_top, Bool.and_true] at hno
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hno
  have hdiv_even : (x / 2 ^ r) % 2 = 0 := by
    have : decide ((x / 2 ^ r) % 2 = 1) = false := by
      simpa [Nat.and_one_is_mod] using hno
    have hne : (x / 2 ^ r) % 2 ≠ 1 := of_decide_eq_false this
    omega
  have hdiv_ge : 2 ≤ x / 2 ^ r := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    simpa [pow_succ, mul_comm] using hx_ge
  have hdiv_lt : x / 2 ^ r < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
    omega
  have hdiv_eq : x / 2 ^ r = 2 := by omega
  have hlt : x < (x / 2 ^ r + 1) * 2 ^ r := by
    have := Nat.lt_mul_div_succ x (by positivity : 0 < 2 ^ r)
    linarith
  rw [hdiv_eq] at hlt
  have heq : 3 * 2 ^ r = 2 ^ (r + 1) + 2 ^ r := by rw [pow_succ]; ring
  omega

end Helpers

/-- **Theorem 1a (Exact Fibonacci Counting of Fibbinary Integers)**:
`((Finset.range (2 ^ r)).filter IsFibbinary).card = Nat.fib (r + 2)` for every `r : ℕ`. -/
theorem unconditional_card_fibbinary_lt_two_pow (r : ℕ) :
    ((Finset.range (2 ^ r)).filter IsFibbinary).card = Nat.fib (r + 2) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      have hset : (Finset.range 1).filter IsFibbinary = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hx, _⟩; omega
        · rintro rfl; exact ⟨by decide, by unfold IsFibbinary; decide⟩
      rw [pow_zero, hset]; decide
    | 1 =>
      have hset : (Finset.range 2).filter IsFibbinary = {0, 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hx, _⟩; omega
        · rintro (rfl | rfl)
          · exact ⟨by decide, by unfold IsFibbinary; decide⟩
          · exact ⟨by decide, by unfold IsFibbinary; decide⟩
      rw [pow_one, hset]; decide
    | r + 2 =>
      let S := (Finset.range (2 ^ (r + 2))).filter IsFibbinary
      have hsplit := (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun x => x < 2 ^ (r + 1))).symm
      have hlo : S.filter (fun x => x < 2 ^ (r + 1)) =
          (Finset.range (2 ^ (r + 1))).filter IsFibbinary := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hf⟩, hlt⟩; exact ⟨hlt, hf⟩
        · rintro ⟨hlt, hf⟩
          have h2 : 2 ^ (r + 1) ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          exact ⟨⟨by omega, hf⟩, hlt⟩
      have hhi : S.filter (fun x => ¬ x < 2 ^ (r + 1)) =
          ((Finset.range (2 ^ r)).filter IsFibbinary).image (fun y => 2 ^ (r + 1) + y) := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨⟨hlt, hf⟩, hge⟩
          have hgap := fib_upper_half_gap hlt (by omega) hf
          refine ⟨x - 2 ^ (r + 1), ⟨by omega, ?_⟩, by omega⟩
          have hx_eq : 2 ^ (r + 1) + (x - 2 ^ (r + 1)) = x := by omega
          rw [← hx_eq] at hf
          exact (fib_upper_half_iff (by omega)).mp hf
        · rintro ⟨y, ⟨hy_lt, hyf⟩, rfl⟩
          have h2 : 2 ^ (r + 1) + 2 ^ r < 2 ^ (r + 2) := by
            have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [pow_succ]; ring
            have : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          exact ⟨⟨by omega, (fib_upper_half_iff hy_lt).mpr hyf⟩, by omega⟩
      have hcard_hi : (S.filter (fun x => ¬ x < 2 ^ (r + 1))).card =
          ((Finset.range (2 ^ r)).filter IsFibbinary).card := by
        rw [hhi, Finset.card_image_of_injective _ (fun a b h => by omega)]
      have hc1 := ih (r + 1) (by omega)
      have hc0 := ih r (by omega)
      rw [hlo, hcard_hi, hc1, hc0] at hsplit
      have hfib : Nat.fib (r + 2 + 2) = Nat.fib (r + 2) + Nat.fib (r + 1 + 2) := by
        rw [show r + 2 + 2 = (r + 2) + 2 by omega, Nat.fib_add_two]
      change S.card = Nat.fib (r + 2 + 2)
      omega

/-- **Theorem 1b (Exact Fibonacci Counting of Odd Fibbinary Residues `< 2 ^ r`)**:
`((Finset.range (2 ^ r)).filter (fun x => Odd x ∧ IsFibbinary x)).card = Nat.fib r` for `r ≥ 1`. -/
theorem unconditional_card_odd_fibbinary_lt_two_pow (r : ℕ) (hr : 1 ≤ r) :
    ((Finset.range (2 ^ r)).filter (fun x => Odd x ∧ IsFibbinary x)).card = Nat.fib r := by
  by_cases hr1 : r = 1
  · subst hr1
    have hset : (Finset.range 2).filter (fun x => Odd x ∧ IsFibbinary x) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, ho, _⟩; obtain ⟨k, rfl⟩ := ho; omega
      · rintro rfl; exact ⟨by decide, ⟨0, by ring⟩, by unfold IsFibbinary; decide⟩
    simp [hset]
  · have hr2 : 2 ≤ r := by omega
    have hbi : ((Finset.range (2 ^ (r - 2))).filter IsFibbinary).image (fun y => 4 * y + 1) =
        (Finset.range (2 ^ r)).filter (fun x => Odd x ∧ IsFibbinary x) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨y, ⟨hy_lt, hyf⟩, rfl⟩
        have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
          conv_lhs => rw [show r = (r - 2) + 2 by omega]
          rw [pow_add]; ring
        exact ⟨by omega, ⟨2 * y, by ring⟩, (fib_four_mul_add_one_iff y).mpr hyf⟩
      · rintro ⟨hx_lt, hxo, hxf⟩
        have hmod4 := odd_fib_mod_four hxo hxf
        have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
          conv_lhs => rw [show r = (r - 2) + 2 by omega]
          rw [pow_add]; ring
        refine ⟨x / 4, ⟨by omega, ?_⟩, by omega⟩
        have hx_eq : 4 * (x / 4) + 1 = x := by omega
        rw [← hx_eq] at hxf
        exact (fib_four_mul_add_one_iff (x / 4)).mp hxf
    rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega),
      unconditional_card_fibbinary_lt_two_pow (r - 2), Nat.sub_add_cancel hr2]

/-- **Theorem 2a (Exact `1`-Ending Odd Fibbinary Prefix Count)**:
For every `r ≥ 3`, exactly `Nat.fib (r - 2)` odd Fibbinary integers `< 2 ^ r` have bit `r - 1 = 1`. -/
theorem unconditional_card_odd_fibbinary_top_bit_one (r : ℕ) (hr : 3 ≤ r) :
    ((Finset.range (2 ^ r)).filter
      (fun x => Odd x ∧ IsFibbinary x ∧ x.testBit (r - 1) = true)).card = Nat.fib (r - 2) := by
  have hbi : ((Finset.range (2 ^ (r - 2))).filter (fun y => Odd y ∧ IsFibbinary y)).image
      (fun y => 2 ^ (r - 1) + y) =
      (Finset.range (2 ^ r)).filter
        (fun x => Odd x ∧ IsFibbinary x ∧ x.testBit (r - 1) = true) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨y, ⟨hy_lt, hyo, hyf⟩, rfl⟩
      have hpow1 : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hpow2 : 2 ^ (r - 2) < 2 ^ (r - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hlt : 2 ^ (r - 1) + y < 2 ^ r := by omega
      have hodd : Odd (2 ^ (r - 1) + y) := by
        have hev : Even (2 ^ (r - 1)) := by
          rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
          exact ⟨2 ^ (r - 2), by ring⟩
        exact hev.add_odd hyo
      have hfib : IsFibbinary (2 ^ (r - 1) + y) := by
        rw [show r - 1 = (r - 2) + 1 by omega]
        exact (fib_upper_half_iff hy_lt).mpr hyf
      have hbit : (2 ^ (r - 1) + y).testBit (r - 1) = true :=
        (testBit_top_iff (r := r - 1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)])).mpr (by omega)
      exact ⟨hlt, hodd, hfib, hbit⟩
    · rintro ⟨hx_lt, hxo, hxf, hbit⟩
      have hx_ge : 2 ^ (r - 1) ≤ x :=
        (testBit_top_iff (r := r - 1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)])).mp hbit
      have hgap : x < 2 ^ (r - 1) + 2 ^ (r - 2) := by
        have h := fib_upper_half_gap (r := r - 2)
          (by rwa [show (r - 2) + 2 = r by omega])
          (by rwa [show (r - 2) + 1 = r - 1 by omega]) hxf
        rwa [show (r - 2) + 1 = r - 1 by omega] at h
      refine ⟨x - 2 ^ (r - 1), ⟨by omega, ?_, ?_⟩, by omega⟩
      · have hev : 2 ∣ 2 ^ (r - 1) := dvd_pow_self 2 (by omega)
        obtain ⟨k, hk⟩ := hev
        obtain ⟨m, hm⟩ := hxo
        exact Nat.odd_iff.mpr (by omega)
      · have hx_eq : 2 ^ ((r - 2) + 1) + (x - 2 ^ (r - 1)) = x := by
          rw [show (r - 2) + 1 = r - 1 by omega]; omega
        rw [← hx_eq] at hxf
        exact (fib_upper_half_iff (r := r - 2) (by omega)).mp hxf
  rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega),
    unconditional_card_odd_fibbinary_lt_two_pow (r - 2) (by omega)]

/-- **Theorem 2b (Exact `0`-Ending Odd Fibbinary Prefix Count)**:
For every `r ≥ 2`, exactly `Nat.fib (r - 1)` odd Fibbinary integers `< 2 ^ r` have bit `r - 1 = 0`. -/
theorem unconditional_card_odd_fibbinary_top_bit_zero (r : ℕ) (hr : 2 ≤ r) :
    ((Finset.range (2 ^ r)).filter
      (fun x => Odd x ∧ IsFibbinary x ∧ x.testBit (r - 1) = false)).card = Nat.fib (r - 1) := by
  have heq : (Finset.range (2 ^ r)).filter
      (fun x => Odd x ∧ IsFibbinary x ∧ x.testBit (r - 1) = false) =
      (Finset.range (2 ^ (r - 1))).filter (fun x => Odd x ∧ IsFibbinary x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx_lt, hxo, hxf, hbit⟩
      have hnot : ¬ 2 ^ (r - 1) ≤ x := by
        intro hge
        have ht := (testBit_top_iff (r := r - 1)
          (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)])).mpr hge
        rw [ht] at hbit; exact Bool.noConfusion hbit
      exact ⟨by omega, hxo, hxf⟩
    · rintro ⟨hx_lt, hxo, hxf⟩
      have hlt : x < 2 ^ r := lt_trans hx_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      refine ⟨hlt, hxo, hxf, ?_⟩
      cases hb : x.testBit (r - 1)
      · rfl
      · exfalso
        have hge := (testBit_top_iff (r := r - 1)
          (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)])).mp hb
        omega
  rw [heq]
  exact unconditional_card_odd_fibbinary_lt_two_pow (r - 1) (by omega)

/-- **Theorem 2c (Exact Golden-Floor Uniform Prefix & Collision Bounds)**:
For every `r ≥ 6`, `100 * Nat.fib (r - 2) ≤ 39 * Nat.fib r` (`39/100 > 1/φ²`), and for every
`r ≥ 4`, `5 * Nat.fib (r - 2) ≤ 2 * Nat.fib r` (uniform `11`-collision rate `≤ 1/5`). -/
theorem unconditional_uniform_fibbinary_golden_bounds :
    (∀ r : ℕ, 6 ≤ r → 100 * Nat.fib (r - 2) ≤ 39 * Nat.fib r) ∧
    (∀ r : ℕ, 4 ≤ r → 5 * Nat.fib (r - 2) ≤ 2 * Nat.fib r) := by
  constructor
  · intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      by_cases h6 : r = 6
      · subst h6; decide
      by_cases h7 : r = 7
      · subst h7; decide
      have h1 := ih (r - 1) (by omega) (by omega)
      have h2 := ih (r - 2) (by omega) (by omega)
      have hfa : Nat.fib (r - 2) = Nat.fib (r - 4) + Nat.fib (r - 3) := by
        rw [show r - 2 = (r - 4) + 2 by omega, Nat.fib_add_two, show r - 4 + 1 = r - 3 by omega]
      have hfb : Nat.fib r = Nat.fib (r - 2) + Nat.fib (r - 1) := by
        conv_lhs => rw [show r = (r - 2) + 2 by omega]
        rw [Nat.fib_add_two, show r - 2 + 1 = r - 1 by omega]
      rw [show r - 1 - 2 = r - 3 by omega] at h1
      rw [show r - 2 - 2 = r - 4 by omega] at h2
      omega
  · intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      by_cases h4 : r = 4
      · subst h4; decide
      by_cases h5 : r = 5
      · subst h5; decide
      have h1 := ih (r - 1) (by omega) (by omega)
      have h2 := ih (r - 2) (by omega) (by omega)
      have hfa : Nat.fib (r - 2) = Nat.fib (r - 4) + Nat.fib (r - 3) := by
        rw [show r - 2 = (r - 4) + 2 by omega, Nat.fib_add_two, show r - 4 + 1 = r - 3 by omega]
      have hfb : Nat.fib r = Nat.fib (r - 2) + Nat.fib (r - 1) := by
        conv_lhs => rw [show r = (r - 2) + 2 by omega]
        rw [Nat.fib_add_two, show r - 2 + 1 = r - 1 by omega]
      rw [show r - 1 - 2 = r - 3 by omega] at h1
      rw [show r - 2 - 2 = r - 4 by omega] at h2
      omega

/-- **Theorem 3a (Unconditional Binary Hamming-Weight Cap for Fibbinary Integers)**:
Any Fibbinary integer `x` has at most `(L + 1) / 2` set bits among `{0, ..., L - 1}`. -/
theorem unconditional_fibbinary_bitweight_le {x : ℕ} (hx : IsFibbinary x) (L : ℕ) :
    ((Finset.range L).filter (fun i => x.testBit i = true)).card ≤ (L + 1) / 2 := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    match L with
    | 0 => simp
    | 1 =>
      have hle : ((Finset.range 1).filter (fun i => x.testBit i = true)).card ≤
          (Finset.range 1).card := Finset.card_filter_le _ _
      simp at hle ⊢; omega
    | L + 2 =>
      have hstep : (Finset.range (L + 2)).filter (fun i => x.testBit i = true) =
          ((Finset.range L).filter (fun i => x.testBit i = true)) ∪
          (({L, L + 1} : Finset ℕ).filter (fun i => x.testBit i = true)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hb⟩
          by_cases hL : i < L
          · exact Or.inl ⟨hL, hb⟩
          · exact Or.inr ⟨by omega, hb⟩
        · rintro (⟨hi, hb⟩ | ⟨hi, hb⟩)
          · exact ⟨by omega, hb⟩
          · exact ⟨by omega, hb⟩
      have hpair : (({L, L + 1} : Finset ℕ).filter (fun i => x.testBit i = true)).card ≤ 1 := by
        have hno := (fib_bits x).mp hx L
        cases h0 : x.testBit L <;> cases h1 : x.testBit (L + 1)
        · have hempty : ({L, L + 1} : Finset ℕ).filter (fun i => x.testBit i = true) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) <;> simp [h0, h1]
          simp [hempty]
        · have hsub : ({L, L + 1} : Finset ℕ).filter (fun i => x.testBit i = true) ⊆ {L + 1} := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi.1 with rfl | rfl
            · rw [h0] at hi; exact Bool.noConfusion hi.2
            · rfl
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : ({L, L + 1} : Finset ℕ).filter (fun i => x.testBit i = true) ⊆ {L} := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi.1 with rfl | rfl
            · rfl
            · rw [h1] at hi; exact Bool.noConfusion hi.2
          exact (Finset.card_le_card hsub).trans (by simp)
        · rw [h0, h1] at hno; exact Bool.noConfusion hno
      have hu := Finset.card_union_le ((Finset.range L).filter (fun i => x.testBit i = true))
        (({L, L + 1} : Finset ℕ).filter (fun i => x.testBit i = true))
      have hih := ih L (by omega)
      rw [hstep]
      omega

/-- **Theorem 3b (Unconditional Triple-Product Bit-Weight Cap in A266191)**:
For every `n ≥ 1` and `L : ℕ`, the triple product `a (n + 1) * a (n + 2) * a (n + 3)` has at most
`(L + 1) / 2` set bits in `{0, ..., L - 1}`. -/
theorem unconditional_triple_product_bitweight_le {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    ((Finset.range L).filter
      (fun i => (a (n + 1) * a (n + 2) * a (n + 3)).testBit i = true)).card ≤ (L + 1) / 2 := by
  have hf := triple_fibbinary hn
  have hcomm : a (n + 1) * a (n + 2) * a (n + 3) = a (n + 3) * a (n + 2) * a (n + 1) := by ring
  rw [hcomm]
  exact unconditional_fibbinary_bitweight_le hf L

/-- **Theorem 4 (Unconditional Mod-16 Triple-Product Obstruction)**:
For every `n ≥ 1`, the odd part of `a (n + 1) * a (n + 2) * a (n + 3)` lies in `{1, 5, 9} (mod 16)`
and NEVER equals `13 (mod 16)`. -/
theorem unconditional_mod16_triple_obstruction {n : ℕ} (hn : 1 ≤ n) :
    ((a (n + 1) * a (n + 2) * a (n + 3)).divMaxPow 2) % 16 ∈ ({1, 5, 9} : Finset ℕ) ∧
    ((a (n + 1) * a (n + 2) * a (n + 3)).divMaxPow 2) % 16 ≠ 13 := by
  let P := a (n + 1) * a (n + 2) * a (n + 3)
  have hP_pos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (a_pos (by omega)) (a_pos (by omega))) (a_pos (by omega))
  have hP_fib : IsFibbinary P := by
    have hf := triple_fibbinary hn
    have hcomm : P = a (n + 3) * a (n + 2) * a (n + 1) := by dsimp [P]; ring
    rwa [hcomm]
  let u := P.divMaxPow 2
  have hu_odd : Odd u := divMaxPow_odd hP_pos
  have hu_fib : IsFibbinary u := by
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 P
    rw [← hspec, mul_comm, fib_scale] at hP_fib
    exact hP_fib
  have hmod16_fib : IsFibbinary (u % 16) := by
    simpa only [show (2 : ℕ) ^ 4 = 16 by decide] using fib_mod_pow (r := 4) hu_fib
  have hmod4 : u % 4 = 1 := odd_fib_mod_four hu_odd hu_fib
  have hlt16 : u % 16 < 16 := Nat.mod_lt u (by decide)
  have hcases : u % 16 = 1 ∨ u % 16 = 5 ∨ u % 16 = 9 ∨ u % 16 = 13 := by omega
  change u % 16 ∈ ({1, 5, 9} : Finset ℕ) ∧ u % 16 ≠ 13
  rcases hcases with h1 | h5 | h9 | h13
  · exact ⟨by simp [h1], by omega⟩
  · exact ⟨by simp [h5], by omega⟩
  · exact ⟨by simp [h9], by omega⟩
  · exfalso
    rw [h13] at hmod16_fib
    exact absurd hmod16_fib (by unfold IsFibbinary; decide)

/-- **Theorem 5a (Exact 2-Adic Fibbinary Coset Confinement)**:
For every `n ≥ 1` and `r ≥ 1`, `(a (n + 3)).divMaxPow 2 % 2 ^ r ∈ LegalCoset n r` and
`(LegalCoset n r).card = Nat.fib r`. -/
theorem unconditional_2adic_coset_confinement {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ((a (n + 3)).divMaxPow 2 % 2 ^ r) ∈ LegalCoset n r ∧
    (LegalCoset n r).card = Nat.fib r := by
  let u1 := (a (n + 1)).divMaxPow 2
  let u2 := (a (n + 2)).divMaxPow 2
  let u3 := (a (n + 3)).divMaxPow 2
  let p := u1 * u2
  have hu1 : Odd u1 := divMaxPow_odd (a_pos (by omega))
  have hu2 : Odd u2 := divMaxPow_odd (a_pos (by omega))
  have hu3 : Odd u3 := divMaxPow_odd (a_pos (by omega))
  have hp_odd : Odd p := hu1.mul hu2
  constructor
  · unfold LegalCoset
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
    · have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      have hmod2 : (u3 % 2 ^ r) % 2 = u3 % 2 := Nat.mod_mod_of_dvd u3 h2dvd
      exact Nat.odd_iff.mpr (by rw [hmod2]; exact Nat.odd_iff.mp hu3)
    · have hP_fib : IsFibbinary (a (n + 1) * a (n + 2) * a (n + 3)) := by
        have hf := triple_fibbinary hn
        have hcomm : a (n + 1) * a (n + 2) * a (n + 3) = a (n + 3) * a (n + 2) * a (n + 1) := by ring
        rwa [hcomm]
      have hdm : (a (n + 1) * a (n + 2) * a (n + 3)).divMaxPow 2 = u3 * p := by
        rw [divMaxPow_mul (Nat.mul_pos (a_pos (by omega)) (a_pos (by omega))) (a_pos (by omega)),
          divMaxPow_mul (a_pos (by omega)) (a_pos (by omega))]
        dsimp [u1, u2, u3, p]; ring
      have hu3p_fib : IsFibbinary (u3 * p) := by
        have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a (n + 1) * a (n + 2) * a (n + 3))
        rw [hdm] at hspec
        rw [← hspec, mul_comm, fib_scale] at hP_fib
        exact hP_fib
      have hmod_eq : u3 % 2 ^ r * p % 2 ^ r = u3 * p % 2 ^ r := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      change IsFibbinary (u3 % 2 ^ r * p % 2 ^ r)
      rw [hmod_eq]
      exact fib_mod_pow hu3p_fib
  · have hcop : Nat.Coprime p (2 ^ r) :=
      Nat.Coprime.pow_right r (Nat.coprime_two_right.mpr hp_odd)
    let f : ℕ → ℕ := fun z => z * p % 2 ^ r
    have hbij : Finset.image f (LegalCoset n r) =
        (Finset.range (2 ^ r)).filter (fun w => Odd w ∧ IsFibbinary w) := by
      ext w
      simp only [Finset.mem_image, LegalCoset, Finset.mem_filter, Finset.mem_range, f]
      constructor
      · rintro ⟨z, ⟨_, hzo, hzf⟩, rfl⟩
        have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
        have hodd_zp : Odd (z * p) := hzo.mul hp_odd
        have hmod2 : (z * p % 2 ^ r) % 2 = (z * p) % 2 := Nat.mod_mod_of_dvd (z * p) h2dvd
        exact ⟨Nat.mod_lt _ (by positivity),
          Nat.odd_iff.mpr (by rw [hmod2]; exact Nat.odd_iff.mp hodd_zp), hzf⟩
      · rintro ⟨hw_lt, hwo, hwf⟩
        let d := Nat.totient (2 ^ r)
        have hd_pos : 1 ≤ d := Nat.totient_pos.mpr (by positivity)
        have hpow : p ^ d ≡ 1 [MOD 2 ^ r] := Nat.ModEq.pow_totient hcop
        let inv := p ^ (d - 1)
        let z := w * inv % 2 ^ r
        have hinv_odd : Odd inv := hp_odd.pow
        have hz_odd : Odd z := by
          have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
          have hmod2 : (w * inv % 2 ^ r) % 2 = (w * inv) % 2 := Nat.mod_mod_of_dvd _ h2dvd
          exact Nat.odd_iff.mpr (by rw [hmod2]; exact Nat.odd_iff.mp (hwo.mul hinv_odd))
        have hzp_eq : z * p % 2 ^ r = w := by
          have h1 : z * p ≡ w * (inv * p) [MOD 2 ^ r] := by
            calc z * p ≡ (w * inv) * p [MOD 2 ^ r] :=
                  Nat.ModEq.mul_right p (Nat.mod_modEq (w * inv) (2 ^ r))
              _ = w * (inv * p) := by ring
          have h2 : inv * p = p ^ d := by
            dsimp [inv]; rw [← pow_succ, Nat.sub_add_cancel hd_pos]
          have h3 : w * (inv * p) ≡ w * 1 [MOD 2 ^ r] := by
            rw [h2]; exact Nat.ModEq.mul_left w hpow
          have h4 : z * p ≡ w [MOD 2 ^ r] := by simpa only [mul_one] using h1.trans h3
          rw [Nat.ModEq, Nat.mod_eq_of_lt hw_lt] at h4
          exact h4
        refine ⟨z, ⟨Nat.mod_lt _ (by positivity), hz_odd, ?_⟩, hzp_eq⟩
        change IsFibbinary (z * p % 2 ^ r)
        rw [hzp_eq]
        exact hwf
    have hinj : Set.InjOn f (LegalCoset n r : Set ℕ) := by
      intro x hx y hy hxy
      have hx_lt : x < 2 ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hy_lt : y < 2 ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hmod : x * p ≡ y * p [MOD 2 ^ r] := hxy
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hcancel
      exact hcancel
    rw [← Finset.card_image_of_injOn hinj, hbij]
    exact unconditional_card_odd_fibbinary_lt_two_pow r hr

/-- **Theorem 5b (Exact 2-Adic Forbidden Residue Count Within the Forced Mod-4 Class)**:
For every `n ≥ 1` and `r ≥ 2`, within the forced mod-4 residue class of `(a (n + 3)).divMaxPow 2`,
exactly `2 ^ (r - 2) - Nat.fib r` residues modulo `2 ^ r` are strictly forbidden at step `n`
(equivalently, `(ForbiddenClassCoset n r).card + Nat.fib r = 2 ^ (r - 2)`). -/
theorem unconditional_2adic_forbidden_class_count {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    (ForbiddenClassCoset n r).card + Nat.fib r = 2 ^ (r - 2) := by
  let u1 := (a (n + 1)).divMaxPow 2
  let u2 := (a (n + 2)).divMaxPow 2
  let u3 := (a (n + 3)).divMaxPow 2
  let p := u1 * u2
  let c := u3 % 4
  have hu1 : Odd u1 := divMaxPow_odd (a_pos (by omega))
  have hu2 : Odd u2 := divMaxPow_odd (a_pos (by omega))
  have hu3 : Odd u3 := divMaxPow_odd (a_pos (by omega))
  have hp_odd : Odd p := hu1.mul hu2
  have hc_odd : c = 1 ∨ c = 3 := by have := Nat.odd_iff.mp hu3; dsimp [c]; omega
  have hP_mod4 : (u3 * p) % 4 = 1 := by
    have hP_fib : IsFibbinary (a (n + 1) * a (n + 2) * a (n + 3)) := by
      have hf := triple_fibbinary hn
      have hcomm : a (n + 1) * a (n + 2) * a (n + 3) = a (n + 3) * a (n + 2) * a (n + 1) := by ring
      rwa [hcomm]
    have hdm : (a (n + 1) * a (n + 2) * a (n + 3)).divMaxPow 2 = u3 * p := by
      rw [divMaxPow_mul (Nat.mul_pos (a_pos (by omega)) (a_pos (by omega))) (a_pos (by omega)),
        divMaxPow_mul (a_pos (by omega)) (a_pos (by omega))]
      dsimp [u1, u2, u3, p]; ring
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a (n + 1) * a (n + 2) * a (n + 3))
    rw [hdm] at hspec
    rw [← hspec, mul_comm, fib_scale] at hP_fib
    exact odd_fib_mod_four (hu3.mul hp_odd) hP_fib
  let ClassAll := (Finset.range (2 ^ r)).filter (fun z => Odd z ∧ z % 4 = c)
  have hcard_all : ClassAll.card = 2 ^ (r - 2) := by
    have hbi : (Finset.range (2 ^ (r - 2))).image (fun k => 4 * k + c) = ClassAll := by
      ext z
      simp only [Finset.mem_image, Finset.mem_range, ClassAll, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
          conv_lhs => rw [show r = (r - 2) + 2 by omega]
          rw [pow_add]; ring
        exact ⟨by omega, Nat.odd_iff.mpr (by omega), by omega⟩
      · rintro ⟨hz_lt, _, hz_mod⟩
        have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
          conv_lhs => rw [show r = (r - 2) + 2 by omega]
          rw [pow_add]; ring
        exact ⟨z / 4, by omega, by omega⟩
    rw [← hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hlegal_eq : ClassAll.filter (fun z => IsFibbinary (z * p % 2 ^ r)) = LegalCoset n r := by
    ext z
    simp only [ClassAll, LegalCoset, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hz_lt, hzo, _⟩, hzf⟩; exact ⟨hz_lt, hzo, hzf⟩
    · rintro ⟨hz_lt, hzo, hzf⟩
      refine ⟨⟨hz_lt, hzo, ?_⟩, hzf⟩
      have h4dvd : 4 ∣ 2 ^ r := by
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using Nat.pow_dvd_pow 2 hr
      have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      have hzp_odd : Odd (z * p % 2 ^ r) := by
        have hmod2 : (z * p % 2 ^ r) % 2 = (z * p) % 2 := Nat.mod_mod_of_dvd _ h2dvd
        exact Nat.odd_iff.mpr (by rw [hmod2]; exact Nat.odd_iff.mp (hzo.mul hp_odd))
      have hmod4_zp : (z * p) % 4 = 1 := by
        have h := odd_fib_mod_four hzp_odd hzf
        rwa [Nat.mod_mod_of_dvd _ h4dvd] at h
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
      have hz_mod4 : z % 4 = 1 ∨ z % 4 = 3 := by have := Nat.odd_iff.mp hzo; omega
      rw [Nat.mul_mod] at hmod4_zp hP_mod4
      change z % 4 = c
      dsimp [c] at hc_odd ⊢
      rcases hp_mod4 with hp1 | hp3 <;> rcases hc_odd with hc1 | hc3 <;> rcases hz_mod4 with hz1 | hz3 <;>
        simp_all
  have hforb_eq : ClassAll.filter (fun z => ¬ IsFibbinary (z * p % 2 ^ r)) =
      ForbiddenClassCoset n r := by
    ext z
    dsimp only [ClassAll, ForbiddenClassCoset, c, p, u1, u2, u3]
    simp only [Finset.mem_filter, Finset.mem_range, and_assoc]
  have hsplit := Finset.card_filter_add_card_filter_not (s := ClassAll)
    (p := fun z => IsFibbinary (z * p % 2 ^ r))
  rw [hlegal_eq, hforb_eq, hcard_all, (unconditional_2adic_coset_confinement hn (by omega)).2] at hsplit
  omega

/-- **Theorem 6 (Unconditional Distinctness of Consecutive Triple Products)**:
For every `n ≥ 1`, consecutive triple products in OEIS A266191 are strictly distinct. -/
theorem unconditional_consecutive_triple_products_ne {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) * a (n + 2) * a (n + 3) ≠ a (n + 2) * a (n + 3) * a (n + 4) := by
  intro heq
  have hpos : 0 < a (n + 2) * a (n + 3) := Nat.mul_pos (a_pos (by omega)) (a_pos (by omega))
  have hrew : a (n + 1) * (a (n + 2) * a (n + 3)) = a (n + 4) * (a (n + 2) * a (n + 3)) := by
    linarith
  have ha_eq : a (n + 1) = a (n + 4) := Nat.eq_of_mul_eq_mul_right hpos hrew
  have hidx := injection (n + 1) (n + 4) (by omega) (by omega) ha_eq
  omega

end OMA.Odd266.UnconditionalFibbinaryCosetsAndMod16Obstruction
