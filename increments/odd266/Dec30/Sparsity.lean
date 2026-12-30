import Bound

/-!
# A266191. Fixed-multiplier sparsity and residue exclusions

Liuning Peng (@Magicalliuning), original results and proofs with Antigravity.
Adaptation, proof repairs and verification with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 . Apache 2.0.
Reuses the exact binary word count from
UnconditionalFibbinaryCosetsAndMod16Obstruction.lean (Liuning Peng with
Antigravity, supplement commit 2df6d199303c41ca83cfacdd235ed31b952c8c67).
The auxiliary results use the halving and period laws in Bound.lean.
The growth proof proceeds by strong induction in blocks of eight.
-/

namespace Odd266.Sparsity
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier
open Classical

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


private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := posit hn
private lemma a_one : a 1 = 1 := rfl
private lemma injection (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i = a j) : i = j := by
  have hne (k : ℕ) : a (k+2) ≠ 1 := by
    match k with
    | 0 => rw [two]; decide
    | 1 => rw [three]; decide
    | k+2 =>
      intro h
      apply (choice_spec k).2.1
      change a (k+2+2) ∈ terms k
      rw [h]
      exact (stable (Nat.zero_le k)).subset (by simp [terms])
  rcases (show i=1 ∨ 2 ≤ i by omega) with h|h <;>
    rcases (show j=1 ∨ 2 ≤ j by omega) with g|g
  · omega
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' g
    rw [h,a_one] at he
    exact (hne m he.symm).elim
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [g,a_one] at he
    exact (hne m he).elim
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' g
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    have hh : n=m := injective_shift he
    omega

private lemma fibbinary_pow_two_mul_iff (e x : ℕ) : IsFibbinary (2^e*x) ↔ IsFibbinary x := by
  rw [mul_comm,fib_scale]

private lemma divMaxPow_a_mod_four {n : ℕ} (hn : 2 ≤ n) :
    (a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [(pattern m).1]
  split_ifs <;> omega

private lemma odd_fib_mod_four {x : ℕ} (ho : Odd x) (hf : IsFibbinary x) : x % 4 = 1 := by
  have h0 := (fib_bits x).mp hf 0
  have h1 := Nat.odd_iff.mp ho
  rw [Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq] at h0
  simp [h1] at h0
  omega

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u :=
  core_unique (e:=e) rfl hu

private lemma divMaxPow_odd {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) := core_odd hx

/-- **Theorem 1a (Positive Fibbinary Integers Have Odd Part `≡ 1 mod 4`)**: -/
theorem unconditional_fibbinary_divMaxPow_mod4 {x : ℕ} (hx : 0 < x) (hf : IsFibbinary x) :
    x.divMaxPow 2 % 4 = 1 := by
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hfu : IsFibbinary (x.divMaxPow 2) := by
    rw [← hspec, fibbinary_pow_two_mul_iff] at hf
    exact hf
  exact odd_fib_mod_four (divMaxPow_odd hx) hfu

/-- **Theorem 1b (`IsFibbinary (3 * x)` Forces Odd Part `≡ 3 mod 4`)**: -/
theorem unconditional_three_mul_fibbinary_divMaxPow_mod4 {x : ℕ} (hx : 0 < x)
    (hf : IsFibbinary (3 * x)) : x.divMaxPow 2 % 4 = 3 := by
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hmul : 3 * x = 2 ^ padicValNat 2 x * (3 * x.divMaxPow 2) := by
    calc 3 * x = 3 * (2 ^ padicValNat 2 x * x.divMaxPow 2) := by rw [hspec]
      _ = 2 ^ padicValNat 2 x * (3 * x.divMaxPow 2) := by ring
  rw [hmul, fibbinary_pow_two_mul_iff] at hf
  have ho : Odd (x.divMaxPow 2) := divMaxPow_odd hx
  have h3o : Odd (3 * x.divMaxPow 2) := Odd.mul (by decide : Odd (3:ℕ)) ho
  have hmod1 : (3 * x.divMaxPow 2) % 4 = 1 := odd_fib_mod_four h3o hf
  have hu_mod : x.divMaxPow 2 % 4 = 1 ∨ x.divMaxPow 2 % 4 = 3 := by
    have := Nat.odd_iff.mp ho; omega
  rw [Nat.mul_mod] at hmod1
  rcases hu_mod with h1 | h3
  · rw [h1] at hmod1; omega
  · exact h3

/-- **Theorem 1c (Class-3 Terms Are Never Fibbinary)**:
For every `n ≥ 2` with `n % 3 ≠ 2`, `¬ IsFibbinary (a n)`. -/
theorem unconditional_class3_terms_never_fibbinary {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 ≠ 2) :
    ¬ IsFibbinary (a n) := by
  intro hf
  have h1 := unconditional_fibbinary_divMaxPow_mod4 (a_pos (by omega)) hf
  have h3 := divMaxPow_a_mod_four hn
  rw [if_neg hmod] at h3
  omega

/-- **Theorem 1d (Class-1 Terms Never Satisfy `IsFibbinary (3 * a n)`)**:
For every `n ≥ 1` with `n = 1 ∨ n % 3 = 2`, `¬ IsFibbinary (3 * a n)`. -/
theorem unconditional_class1_terms_never_three_mul_fibbinary {n : ℕ} (hn : 1 ≤ n)
    (hc1 : n = 1 ∨ n % 3 = 2) : ¬ IsFibbinary (3 * a n) := by
  intro hf
  have h3 := unconditional_three_mul_fibbinary_divMaxPow_mod4 (a_pos hn) hf
  rcases hc1 with rfl | hmod2
  · rw [a_one] at h3
    have h1 : (1 : ℕ).divMaxPow 2 = 1 := core_unique (e:=0) (by decide) (by decide)
    rw [h1] at h3; omega
  · have hn2 : 2 ≤ n := by omega
    have h1 := divMaxPow_a_mod_four hn2
    rw [if_pos hmod2] at h1
    omega

/-- **Theorem 1e (Unconditional Linear Lower Bounds on Non-Fibbinary and Non-`3`-Fibbinary Terms)**: -/
theorem unconditional_nonfibbinary_density_lower_bounds (N : ℕ) :
    2 * ((N - 1) / 3) ≤ ((Finset.Icc 1 N).filter (fun n => ¬ IsFibbinary (a n))).card ∧
    (N + 1) / 3 ≤ ((Finset.Icc 1 N).filter (fun n => ¬ IsFibbinary (3 * a n))).card := by
  constructor
  · let A := (Finset.range ((N - 1) / 3)).image (fun k => 3 * k + 3)
    let B := (Finset.range ((N - 1) / 3)).image (fun k => 3 * k + 4)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp hxB
      omega
    have hsub : A ∪ B ⊆ (Finset.Icc 1 N).filter (fun n => ¬ IsFibbinary (a n)) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxA
        have hklt : k < (N - 1) / 3 := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          unconditional_class3_terms_never_fibbinary (by omega) (by omega)⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxB
        have hklt : k < (N - 1) / 3 := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          unconditional_class3_terms_never_fibbinary (by omega) (by omega)⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun x y h => by change 3*x+3=3*y+3 at h;omega),
      Finset.card_image_of_injective _ (fun x y h => by change 3*x+4=3*y+4 at h;omega),
      Finset.card_range] at hcard
    omega
  · let C := (Finset.range ((N + 1) / 3)).image (fun k => 3 * k + 2)
    have hsub : C ⊆ (Finset.Icc 1 N).filter (fun n => ¬ IsFibbinary (3 * a n)) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hklt : k < (N + 1) / 3 := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        unconditional_class1_terms_never_three_mul_fibbinary (by omega) (Or.inr (by omega))⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun x y h => by change 3*x+2=3*y+2 at h;omega), Finset.card_range] at hcard
    exact hcard

/-- **Theorem 2a (Exact 8-Step Fibonacci Bound `F_{n+8} ≤ 48 * F_n` for `n ≥ 3`)**: -/
theorem unconditional_fib_step8_le_48 (n : ℕ) (hn : 3 ≤ n) :
    Nat.fib (n + 8) ≤ 48 * Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n = 3
    · subst h3; decide
    by_cases h4 : n = 4
    · subst h4; decide
    have h1 := ih (n - 1) (by omega) (by omega)
    have h2 := ih (n - 2) (by omega) (by omega)
    have hfa : Nat.fib (n + 8) = Nat.fib (n - 2 + 8) + Nat.fib (n - 1 + 8) := by
      conv_lhs => rw [show n + 8 = (n - 2 + 8) + 2 by omega]
      rw [Nat.fib_add_two, show n - 2 + 8 + 1 = n - 1 + 8 by omega]
    have hfb : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega]
      rw [Nat.fib_add_two, show n - 2 + 1 = n - 1 by omega]
    omega

/-- **Theorem 2b (Pure-`ℕ` `0.7`-Exponent Cap on Fibonacci Numbers)**:
For every `r : ℕ`, `(Nat.fib (r + 2)) ^ 10 ≤ 2 ^ 52 * 2 ^ (7 * r)`. -/
theorem unconditional_fib_tenth_pow_le (r : ℕ) :
    (Nat.fib (r + 2)) ^ 10 ≤ 2 ^ 52 * 2 ^ (7 * r) := by

  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r ≤ 8
    · interval_cases r <;> decide +kernel
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ r by omega)
    have hh := ih n (by omega)
    have hs := unconditional_fib_step8_le_48 (n+2) (by omega)
    rw [show n+8+2=n+2+8 by omega]
    calc
      _ ≤ (48*Nat.fib (n+2))^10 := Nat.pow_le_pow_left hs _
      _ ≤ 2^56*(2^52*2^(7*n)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul (by decide) hh
      _ = _ := by rw [show 7*(n+8)=7*n+56 by omega,pow_add];ring

/-- **Theorem 3a (Exact Fibonacci Count Cap for Any Fixed Multiplier `t ≥ 1`)**:
For every `t ≥ 1`, `N : ℕ`, and `r : ℕ`,
`((Finset.Icc 1 N).filter (fun n => t * a n < 2 ^ r ∧ IsFibbinary (t * a n))).card + 1 ≤ Nat.fib (r + 2)`. -/
theorem unconditional_multiplier_fibbinary_count_le_fib {t : ℕ} (ht : 1 ≤ t) (N r : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => t * a n < 2 ^ r ∧ IsFibbinary (t * a n))).card + 1 ≤
      Nat.fib (r + 2) := by
  let S := (Finset.Icc 1 N).filter (fun n => t * a n < 2 ^ r ∧ IsFibbinary (t * a n))
  let f : ℕ → ℕ := fun n => t * a n
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).1
    have ha_eq : a i = a j := Nat.mul_left_cancel (by omega : 0 < t) hij
    exact injection i j hi1 hj1 ha_eq
  have h0_mem : 0 ∈ (Finset.range (2 ^ r)).filter IsFibbinary :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by positivity), by unfold IsFibbinary; decide⟩
  have hsub : S.image f ⊆ ((Finset.range (2 ^ r)).filter IsFibbinary).erase 0 := by
    intro y hy
    obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hnI, hlt, hfib⟩ := Finset.mem_filter.mp hnS
    have hpos : 0 < t * a n := Nat.mul_pos (by omega) (a_pos (Finset.mem_Icc.mp hnI).1)
    exact Finset.mem_erase.mpr ⟨hpos.ne', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hfib⟩⟩
  have hcard : S.card ≤ (((Finset.range (2 ^ r)).filter IsFibbinary).erase 0).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h0_mem, unconditional_card_fibbinary_lt_two_pow r] at hcard
  have hpos_fib : 1 ≤ Nat.fib (r + 2) := by
    have := Nat.fib_mono (show 2 ≤ r + 2 by omega)
    simpa using this
  change S.card + 1 ≤ Nat.fib (r+2)
  omega

/-- **Theorem 3b (Unconditional `M^{7/10}` Sparsity Cap for Every Fixed Multiplier `t ≥ 1`)**:
For every `t ≥ 1`, `N : ℕ`, and `M ≥ 1`,
`(((Finset.Icc 1 N).filter (fun n => t * a n ≤ M ∧ IsFibbinary (t * a n))).card) ^ 10 ≤ 2 ^ 59 * M ^ 7`. -/
theorem unconditional_multiplier_fibbinary_seven_tenths_cap {t M : ℕ} (ht : 1 ≤ t) (hM : 1 ≤ M)
    (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n => t * a n ≤ M ∧ IsFibbinary (t * a n))).card) ^ 10 ≤
      2 ^ 59 * M ^ 7 := by
  let r := Nat.log 2 M + 1
  have hM_lt : M < 2 ^ r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hpow_le : 2 ^ r ≤ 2 * M := by
    dsimp [r]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hsub : (Finset.Icc 1 N).filter (fun n => t * a n ≤ M ∧ IsFibbinary (t * a n)) ⊆
      (Finset.Icc 1 N).filter (fun n => t * a n < 2 ^ r ∧ IsFibbinary (t * a n)) := by
    intro n hn
    obtain ⟨hnI, hle, hfib⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnI, lt_of_le_of_lt hle hM_lt, hfib⟩
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := unconditional_multiplier_fibbinary_count_le_fib ht N r
  have hcard_le : ((Finset.Icc 1 N).filter (fun n => t * a n ≤ M ∧ IsFibbinary (t * a n))).card ≤
      Nat.fib (r + 2) := by omega
  have hp10 : (((Finset.Icc 1 N).filter (fun n => t * a n ≤ M ∧ IsFibbinary (t * a n))).card) ^ 10 ≤
      2 ^ 52 * 2 ^ (7 * r) :=
    (Nat.pow_le_pow_left hcard_le 10).trans (unconditional_fib_tenth_pow_le r)
  have h2r7 : 2 ^ (7 * r) ≤ 2 ^ 7 * M ^ 7 := by
    rw [show 7 * r = r * 7 by ring, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hpow_le 7
  calc (((Finset.Icc 1 N).filter (fun n => t * a n ≤ M ∧ IsFibbinary (t * a n))).card) ^ 10
      ≤ 2 ^ 52 * 2 ^ (7 * r) := hp10
    _ ≤ 2 ^ 52 * (2 ^ 7 * M ^ 7) := Nat.mul_le_mul_left _ h2r7
    _ = 2 ^ 59 * M ^ 7 := by ring

end Odd266.Sparsity

#print axioms Odd266.Sparsity.unconditional_card_fibbinary_lt_two_pow
#print axioms Odd266.Sparsity.unconditional_fibbinary_divMaxPow_mod4
#print axioms Odd266.Sparsity.unconditional_three_mul_fibbinary_divMaxPow_mod4
#print axioms Odd266.Sparsity.unconditional_class3_terms_never_fibbinary
#print axioms Odd266.Sparsity.unconditional_class1_terms_never_three_mul_fibbinary
#print axioms Odd266.Sparsity.unconditional_nonfibbinary_density_lower_bounds
#print axioms Odd266.Sparsity.unconditional_fib_step8_le_48
#print axioms Odd266.Sparsity.unconditional_fib_tenth_pow_le
#print axioms Odd266.Sparsity.unconditional_multiplier_fibbinary_count_le_fib
#print axioms Odd266.Sparsity.unconditional_multiplier_fibbinary_seven_tenths_cap
