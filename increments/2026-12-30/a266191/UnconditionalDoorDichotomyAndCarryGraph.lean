import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Unconditional Carry-Graph Connectivity, Fibbinary Multipliers, Ray Equivalences, and One-Step Door Dichotomy

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

We prove completely unconditionally (zero hypotheses, zero `sorry`, pure `ℕ`, standard Lean axioms
only):

1. **Unconditional Fibbinary Multiplier Theorem (`unconditional_fibbinary_multiplier_exists`)**:
   For every odd `u : ℕ`, there exists an odd `t : ℕ` with `t % 4 = u % 4` and
   `IsFibbinary (t * u)`.

2. **Exact Two-Component Connectivity of the Carry-Free Graph `Edge8`
   (`unconditional_edge8_two_component_connectivity`)**:
   `Edge8` is symmetric on odd integers, admits zero cross-class edges modulo 4, and connects
   any two odd integers `u, v` if and only if `u % 4 = v % 4`.

3. **Unconditional Multiplier-to-Doors Theorem
   (`unconditional_unbounded_fibbinary_gives_all_dyadic_doors`)**:
   If `0 < t`, `IsFibbinary (y * t)`, and `IsFibbinary (t * a n)` holds for infinitely many `n`,
   then EVERY dyadic multiple `2 ^ e * y` unconditionally admits arbitrarily late legal one-step
   doors `(m, w)`.

4. **Unconditional Dyadic Ray Equivalences
   (`unconditional_infinite_ray_equiv`, `unconditional_infinite_ray_iff_inf_oddPart`)**:
   For every odd `u : ℕ`, having a complete dyadic ray (`∀ e, ∃ n ≥ 1, a n = 2 ^ e * u`),
   having infinitely many dyadic multiples (`∀ B, ∃ n e, B ≤ n ∧ a n = 2 ^ e * u`), and
   appearing infinitely often as an odd part (`∀ B, ∃ n ≥ 1, B ≤ n ∧ (a n).divMaxPow 2 = u`)
   are unconditionally equivalent.

5. **Unconditional Ray-to-Neighbor Doors (`unconditional_ray_to_neighbor_doors`)**:
   If an odd `u` has infinitely many dyadic multiples in A266191 and `Edge8 u v`, then every
   dyadic multiple `2 ^ e * v` unconditionally admits arbitrarily late legal one-step doors.

6. **Unconditional Class-1 Infinitude-or-Ray-Doors Dichotomy
   (`unconditional_class1_infinitude_or_infinite_ray_doors`)**:
   EITHER infinitely many distinct actual odd terms `u ≡ 1 (mod 4)` occur in A266191, OR some
   odd `u ≡ 1 (mod 4)` has a complete infinite dyadic ray AND every `Edge8`-neighbor `v` of `u`
   unconditionally admits arbitrarily late legal one-step doors for all `2 ^ e * v`.

7. **One-Step Legal Doors Alone Force Infinitely Many Actual Class-1 Odd Terms
   (`unconditional_one_step_doors_imply_infinitely_many_class1_actual_odds`)**:
   Assuming ONLY the 1-variable one-step legal-door occurrence principle (zero supply, growth,
   or collision hypotheses), infinitely many distinct actual odd integers `u ≡ 1 (mod 4)` appear
   as terms of A266191.

8. **Classwise Completeness from a Single Multiplier or Single Infinite Ray
   (`unconditional_one_step_doors_class_completeness`,
    `unconditional_one_step_doors_single_ray_class_completeness`)**:
   Under the 1-variable one-step legal-door occurrence principle, a single multiplier `t ≡ r (mod 4)`
   with infinitely many `IsFibbinary (t * a n)` (or a single odd `u ≡ r (mod 4)` with infinitely
   many dyadic multiples) forces ALL positive integers with odd part `≡ r (mod 4)` to occur.
-/

namespace OMA.Odd266.UnconditionalDoorDichotomyAndCarryGraph

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Carry-free radius-8 compatibility graph on positive odd integers. -/
def Edge8 (x y : ℕ) : Prop :=
  Odd x ∧ Odd y ∧ x % 4 = y % 4 ∧ x ≤ y + 8 ∧ y ≤ x + 8 ∧
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (x * t) ∧ IsFibbinary (y * t)

/-- Arbitrarily late legal one-step doors `(m, w)` for `k`. -/
def HasLateDoors (k : ℕ) : Prop :=
  ∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
    IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
    IsFibbinary (k * (a (m + 3) * w))

/-- Complete infinite dyadic ray for `u`: every `2 ^ e * u` occurs in A266191. -/
def CompleteRay (u : ℕ) : Prop :=
  ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ e * u

/-- Arbitrarily late compatibility of `u` with consecutive products `a (m + 2) * a (m + 3)`. -/
def Late (u : ℕ) : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (a (m + 2) * a (m + 3)))

/-- The 1-variable one-step legal-door occurrence principle. -/
def OneStepDoorPrinciple : Prop :=
  ∀ k : ℕ, 1 ≤ k → HasLateDoors k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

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

private lemma divMaxPow_a_mod_four {n : ℕ} (hn : 2 ≤ n) :
    (a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3 := by
  have hpos := a_pos (n := n) (by omega)
  obtain ⟨e, he⟩ := eq_pow_two_mul_oddPart hpos
  have ho := oddPart_odd hpos
  have hdm := (congrArg (fun z : ℕ => z.divMaxPow 2) he).trans (odd_divMaxPow_pow e _ ho)
  rw [hdm]
  exact oddPart_a_mod_four hn

private lemma unbounded_of_inf {P : ℕ → Prop} (hinf : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ P n) :
    ∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ B < a i ∧ P i := by
  intro B
  let M := 1 + ∑ v ∈ Finset.range (B + 1),
    (if h : ∃ j : ℕ, 1 ≤ j ∧ a j = v then Classical.choose h else 0)
  obtain ⟨i, hiM, hPi⟩ := hinf M
  have hi1 : 1 ≤ i := by omega
  refine ⟨i, hi1, ?_, hPi⟩
  by_contra! hle
  have hmem : a i ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  have hex : ∃ j : ℕ, 1 ≤ j ∧ a j = a i := ⟨i, hi1, rfl⟩
  let j₀ := Classical.choose hex
  have hj₀ : 1 ≤ j₀ ∧ a j₀ = a i := Classical.choose_spec hex
  have heq : j₀ = i := injection j₀ i hj₀.1 hi1 hj₀.2
  have hle_sum : (if h : ∃ j : ℕ, 1 ≤ j ∧ a j = a i then Classical.choose h else 0) ≤
      ∑ v ∈ Finset.range (B + 1),
        (if h : ∃ j : ℕ, 1 ≤ j ∧ a j = v then Classical.choose h else 0) :=
    Finset.single_le_sum (f := fun v =>
      if h : ∃ j : ℕ, 1 ≤ j ∧ a j = v then Classical.choose h else 0)
      (fun _ _ => Nat.zero_le _) hmem
  rw [dif_pos hex] at hle_sum
  change j₀ ≤ _ at hle_sum
  omega

private lemma mulFour {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (4 * x) :=
  (fib_scale x 2).mpr hx |> fun h => by rwa [show x * 2 ^ 2 = 4 * x by ring] at h

private lemma mulFourAdd {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (4 * x + 1) := by
  rw [add_comm]
  exact fib_join (r := 2) (x := 1) (by unfold IsFibbinary; decide) hx (by decide)

private def CarryP (n m : ℕ) (c : ℤ) : Prop :=
  ∃ x y : ℕ, IsFibbinary x ∧ IsFibbinary y ∧ (n : ℤ) * x + c = (m : ℤ) * y

section Carry

variable {n m : ℕ} {c : ℤ}

private lemma twice (h : CarryP n m c) : CarryP n m (2 * c) := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  refine ⟨2 * x, 2 * y, fibbinary_double hx, fibbinary_double hy, ?_⟩
  push_cast
  linear_combination 2 * e

private lemma leftOne (h : CarryP n m c) : CarryP n m (4 * c - n) := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  refine ⟨4 * x + 1, 4 * y, mulFourAdd hx, mulFour hy, ?_⟩
  push_cast
  linear_combination 4 * e

private lemma rightOne (h : CarryP n m c) : CarryP n m (4 * c + m) := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  refine ⟨4 * x, 4 * y + 1, mulFour hx, mulFourAdd hy, ?_⟩
  push_cast
  linear_combination 4 * e

private lemma bothOne (eq : n = m + 4) (h : CarryP n m (c + 1)) : CarryP n m (4 * c) := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  refine ⟨4 * x + 1, 4 * y + 1, mulFourAdd hx, mulFourAdd hy, ?_⟩
  subst n
  push_cast at e ⊢
  linear_combination 4 * e

private def turn (n m : ℕ) (z : ℤ) : ℤ :=
  if 3 * z + 8 = n then ((n : ℤ) + 1) / 6
  else if z % 2 = 0 then z / 2
  else if (z - m) % 4 = 0 then (z - m) / 4 else (z + n) / 4

private def Inside (n m : ℕ) (z : ℤ) : Prop :=
  -(m : ℤ) ≤ 3 * z ∧ 3 * z ≤ n ∧ 3 * z + 2 ≠ n

private lemma turn_back (eq : n = m + 4) (odd : m % 2 = 1)
    (h : CarryP n m (turn n m c)) : CarryP n m c := by
  unfold turn at h
  split_ifs at h
  · obtain ⟨x, y, hx, hy, e⟩ := h
    refine ⟨2 * (4 * x + 1), 4 * (2 * y) + 1, fibbinary_double (mulFourAdd hx),
      mulFourAdd (fibbinary_double hy), ?_⟩
    have he : 2 * (n : ℤ) + c = 8 * (((n : ℤ) + 1) / 6) + m := by omega
    push_cast
    linear_combination 8 * e + he
  · have := twice h
    rwa [show 2 * (c / 2) = c by omega] at this
  · have := rightOne h
    rwa [show 4 * ((c - m) / 4) + m = c by omega] at this
  · have := leftOne h
    rwa [show 4 * ((c + n) / 4) - n = c by omega] at this

private lemma turn_in (eq : n = m + 4) (odd : m % 2 = 1)
    (hi : Inside n m c) : Inside n m (turn n m c) := by
  unfold turn Inside at *
  split_ifs <;> omega

private lemma turn_inj (eq : n = m + 4) (odd : m % 2 = 1)
    {x y : ℤ} (hx : Inside n m x) (hy : Inside n m y)
    (h : turn n m x = turn n m y) : x = y := by
  unfold Inside at hx hy
  unfold turn at h
  split_ifs at h <;> omega

private lemma turn_fwd (eq : n = m + 4) (odd : m % 2 = 1)
    (hi : Inside n m c) (hp : CarryP n m c) : CarryP n m (turn n m c) := by
  let bad := {z : ℤ | Inside n m z ∧ ¬ CarryP n m z}
  have finite : bad.Finite := by
    refine (Set.finite_Icc (-(m : ℤ)) (n : ℤ)).subset ?_
    intro z hz
    have h : Inside n m z := hz.1
    unfold Inside at h
    exact ⟨by omega, by omega⟩
  have maps : Set.MapsTo (turn n m) bad bad := fun _ hz =>
    ⟨turn_in eq odd hz.1, fun h => hz.2 (turn_back eq odd h)⟩
  have inj : Set.InjOn (turn n m) bad :=
    fun _ hx _ hy h => turn_inj eq odd hx.1 hy.1 h
  have onto := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
  by_contra badc
  obtain ⟨z, hz, h⟩ := onto (show turn n m c ∈ bad from ⟨turn_in eq odd hi, badc⟩)
  exact hz.2 ((turn_inj eq odd hz.1 hi h).symm ▸ hp)

private lemma decrement (eq : n = m + 4) (odd : m % 2 = 1)
    (lo : -(m : ℤ) ≤ 12 * c) (hi : 12 * c ≤ n) (h : CarryP n m (c + 1)) : CarryP n m c := by
  have h₂ := turn_fwd eq odd (by unfold Inside; omega) (bothOne eq h)
  rw [show turn n m (4 * c) = 2 * c by unfold turn; split_ifs <;> omega] at h₂
  have h₁ := turn_fwd eq odd (by unfold Inside; omega) h₂
  rwa [show turn n m (2 * c) = c by unfold turn; split_ifs <;> omega] at h₁

private lemma retreat (eq : n = m + 4) (odd : m % 2 = 1)
    (h : CarryP n m c) (hi : 12 * c ≤ n) (k : ℕ) (lo : -(m : ℤ) ≤ 12 * (c - k)) :
    CarryP n m (c - k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply decrement eq odd lo (by omega)
    rw [show c - (k.succ : ℤ) + 1 = c - (k : ℤ) by omega]
    exact ih (by omega)

private lemma carry_one (eq : n = m + 4) (hm : 200 < m) (odd : m % 2 = 1) :
    CarryP n m 1 := by
  have h₀ : CarryP n m 0 := by
    have z : IsFibbinary 0 := by unfold IsFibbinary; decide
    exact ⟨0, 0, z, z, by simp⟩
  have h := retreat eq odd h₀ (by omega) (m / 16) (by omega)
  have t := rightOne (twice (twice h))
  rw [show 4 * (2 * (2 * (0 - ((m / 16 : ℕ) : ℤ)))) + (m : ℤ) = ((m % 16 : ℕ) : ℤ) by omega] at t
  have ht := retreat eq odd t (by omega) (m % 16 - 1) (by omega)
  rwa [show ((m % 16 : ℕ) : ℤ) - ((m % 16 - 1 : ℕ) : ℤ) = 1 by omega] at ht

private theorem shared_large {n m : ℕ} (eq : n = m + 4) (hm : 200 < m)
    (odd : m % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (m * t) ∧ IsFibbinary (n * t) := by
  obtain ⟨x, y, hx, hy, e⟩ := carry_one eq hm odd
  have rel : n * x + 1 = m * y := by exact_mod_cast e
  have lt : x < y := by
    by_contra! ge
    have hle := Nat.mul_le_mul (show m ≤ n by omega) ge
    omega
  have l : m * (y - x) = 4 * x + 1 := by
    rw [Nat.mul_sub, ← rel, eq, add_mul]
    omega
  have r : n * (y - x) = 4 * y + 1 := by
    rw [eq, add_mul, l, Nat.mul_sub]
    omega
  exact ⟨y - x, by omega, l.symm ▸ mulFourAdd hx, r.symm ▸ mulFourAdd hy⟩

end Carry

private def small : List ℕ := [
  1, 3, 1, 3, 0, 0, 5, 71, 1, 7,
  13, 3, 41, 11, 5, 75, 1, 119, 1, 15,
  13, 3151, 53, 187, 97, 1491, 45, 159, 9, 4767,
  9, 279, 1, 131, 1, 495, 57, 111, 57, 7,
  1, 51, 13, 3, 29, 1823, 5749, 11, 2801, 343,
  13, 51, 25, 79, 313, 187, 145, 147, 45, 355,
  2237, 43, 21, 1323, 1, 323, 1, 19, 249, 303,
  121, 231, 1, 7, 141, 451, 861, 15, 53, 1675,
  1, 227, 1, 51, 1753, 15, 949, 59, 1681, 1479,
  3645, 23843, 809, 1599, 361, 27, 97, 3, 3037, 47]

private def checkTable : ℕ → List ℕ → Bool
  | _, [] => true
  | m, z :: rest =>
    (m == 9 || m == 11 || (decide (0 < z) && ((m * z &&& ((m * z) >>> 1)) == 0) &&
      (((m + 4) * z &&& (((m + 4) * z) >>> 1)) == 0))) &&
    checkTable (m + 2) rest

private lemma checkTable_ok : checkTable 1 small = true := by decide +kernel

private lemma checkTable_spec :
    ∀ (L : List ℕ) (m j : ℕ), checkTable m L = true → (hj : j < L.length) →
      m + 2 * j ≠ 9 → m + 2 * j ≠ 11 →
      let z := L[j]'hj
      0 < z ∧ IsFibbinary ((m + 2 * j) * z) ∧ IsFibbinary ((m + 2 * j + 4) * z)
  | [], _, _, _, hj, _, _ => by simp at hj
  | z :: rest, m, 0, hc, _, h9, h11 => by
    simp only [checkTable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    simp only [Nat.mul_zero, Nat.add_zero] at h9 h11 ⊢
    rcases hc.1 with (rfl | rfl) | ⟨⟨hz, h1⟩, h2⟩
    · exact (h9 rfl).elim
    · exact (h11 rfl).elim
    · exact ⟨hz, h1, h2⟩
  | _ :: rest, m, j + 1, hc, hj, h9, h11 => by
    simp only [checkTable, Bool.and_eq_true] at hc
    have hstep := checkTable_spec rest (m + 2) j hc.2 (by simp at hj; omega) (by omega) (by omega)
    simpa only [show m + 2 + 2 * j = m + 2 * (j + 1) by omega,
      List.getElem_cons_succ] using hstep

private lemma neighbors (m : ℕ) (ho : Odd m) (h9 : m ≠ 9) (h11 : m ≠ 11) :
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (m * t) ∧ IsFibbinary ((m + 4) * t) := by
  have hm := Nat.odd_iff.mp ho
  by_cases hbig : 200 < m
  · exact shared_large rfl hbig hm
  · have hj : m / 2 < small.length := by
      have hlen : small.length = 100 := by decide
      omega
    have hm_eq : 1 + 2 * (m / 2) = m := by omega
    have h := checkTable_spec small 1 (m / 2) checkTable_ok hj (by omega) (by omega)
    rw [hm_eq] at h
    exact ⟨small[m / 2], h⟩

private lemma descent {y : ℕ} (hy : Odd y) (h : 3 < y) :
    ∃ x : ℕ, x < y ∧ Edge8 x y := by
  by_cases h13 : y = 13
  · subst y
    exact ⟨5, by decide, by decide, by decide, rfl, by decide, by decide,
      13, by decide, by unfold IsFibbinary; decide, by unfold IsFibbinary; decide⟩
  by_cases h15 : y = 15
  · subst y
    exact ⟨7, by decide, by decide, by decide, rfl, by decide, by decide,
      39, by decide, by unfold IsFibbinary; decide, by unfold IsFibbinary; decide⟩
  have ho : Odd (y - 4) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hy; omega)
  refine ⟨y - 4, by omega, ho, hy, by omega, by omega, by omega, ?_⟩
  have ht := neighbors (y - 4) ho (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 4 ≤ y)] at ht

private lemma reach_from_seed (u : ℕ) (hu : Odd u) :
    Relation.ReflTransGen Edge8 (u % 4) u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hl : 3 < u
    · obtain ⟨v, hv, he⟩ := descent hu hl
      rw [← he.2.2.1]
      exact (ih v hv he.1).tail he
    · rw [Nat.mod_eq_of_lt (by omega : u < 4)]

private lemma geom_fib_and_bound {c M : ℕ} (hgap : 2 * c < 2 ^ M) (hfib : IsFibbinary c) :
    ∀ k : ℕ, 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) < 2 ^ (k * M) ∧
      IsFibbinary ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero, pow_zero]
    exact ⟨by decide, by unfold IsFibbinary; decide⟩
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    refine ⟨?_, ?_⟩
    · calc 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c + 2 ^ (k * M) * c)
          = 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) + 2 ^ (k * M) * (2 * c) := by ring
        _ < 2 ^ (k * M) + 2 ^ (k * M) * (2 * c) := by omega
        _ ≤ 2 ^ (k * M) * (2 * c + 1) := by linarith
        _ ≤ 2 ^ (k * M) * 2 ^ M := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ ((k + 1) * M) := by rw [← pow_add, show k * M + M = (k + 1) * M by ring]
    · exact fib_join ih.2 hfib ih.1

private lemma geom_dvd_of_odd {b M : ℕ} (hb : Odd b) :
    let d := Nat.totient b
    1 ≤ d ∧ b ∣ ∑ j ∈ Finset.range b, 2 ^ (j * (M * d)) := by
  intro d
  have hb_pos : 0 < b := hb.pos
  have hd_pos : 1 ≤ d := Nat.totient_pos.mpr hb_pos
  have hcop : Nat.Coprime (2 ^ M) b := Nat.Coprime.pow_left M (Nat.coprime_two_left.mpr hb)
  have hpow : (2 ^ M) ^ d ≡ 1 [MOD b] := Nat.ModEq.pow_totient hcop
  have hstep : ∀ j : ℕ, 2 ^ (j * (M * d)) ≡ 1 [MOD b] := by
    intro j
    rw [show j * (M * d) = (M * d) * j by ring, pow_mul, pow_mul]
    simpa only [one_pow] using hpow.pow j
  have hsum : (∑ j ∈ Finset.range b, 2 ^ (j * (M * d))) ≡ ∑ _j ∈ Finset.range b, 1 [MOD b] :=
    Nat.ModEq.sum fun j _ => hstep j
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hmod0 : (∑ j ∈ Finset.range b, 2 ^ (j * (M * d))) % b = 0 := by
    rw [Nat.ModEq] at hsum
    simpa only [Nat.mod_self] using hsum
  exact ⟨hd_pos, Nat.dvd_of_mod_eq_zero hmod0⟩

private lemma door_of_unbounded_joint {t y : ℕ} (ht : 0 < t)
    (hunb : ∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ B < a i ∧ IsFibbinary (a i * t))
    (hfy : IsFibbinary (y * t)) : HasLateDoors y := by
  intro B
  obtain ⟨i, hi1, hgt, hfx⟩ := hunb (terms (B + 2)).sum
  have hi_ge : B + 2 ≤ i := by
    by_contra! hlt
    have hmem : a i ∈ terms (B + 2) :=
      mem_terms_iff_exists_a.mpr ⟨i, hi1, by omega, rfl⟩
    exact hgt.not_ge (List.le_sum_of_mem hmem)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  have hmB : B ≤ m := by omega
  let x := a (m + 2)
  have ha3_pos : 0 < a (m + 3) := a_pos (by omega)
  let b := (a (m + 3)).divMaxPow 2
  let v := padicValNat 2 (a (m + 3))
  have hb_spec : 2 ^ v * b = a (m + 3) := Nat.pow_padicValNat_mul_divMaxPow 2 (a (m + 3))
  have hb_odd : Odd b := divMaxPow_odd ha3_pos
  let L := Nat.log 2 (max (x * t) (y * t)) + 2
  have hgap_max : 2 * max (x * t) (y * t) < 2 ^ L := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max (x * t) (y * t))
    rw [show L = (Nat.log 2 (max (x * t) (y * t)) + 1) + 1 by unfold L; omega, pow_succ]
    omega
  obtain ⟨hd_pos, hdvd⟩ := geom_dvd_of_odd hb_odd (M := L)
  let d := Nat.totient b
  let M := L * d
  have hLM : L ≤ M := Nat.le_mul_of_pos_right L hd_pos
  have hpowLM : 2 ^ L ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hLM
  have hgap_x : 2 * (x * t) < 2 ^ M := lt_of_le_of_lt (by omega) (lt_of_lt_of_le hgap_max hpowLM)
  have hgap_y : 2 * (y * t) < 2 ^ M := lt_of_le_of_lt (by omega) (lt_of_lt_of_le hgap_max hpowLM)
  let Q := ∑ j ∈ Finset.range b, 2 ^ (j * M)
  have hQ_pos : 0 < Q := by
    have h0 : 0 ∈ Finset.range b := Finset.mem_range.mpr hb_odd.pos
    have hle : 2 ^ (0 * M) ≤ Q :=
      Finset.single_le_sum (f := fun j => 2 ^ (j * M)) (fun _ _ => Nat.zero_le _) h0
    have h1 : 1 ≤ Q := by simpa using hle
    omega
  obtain ⟨q, hq⟩ := hdvd
  change Q = b * q at hq
  have hq_pos : 0 < q := by
    by_contra! h0
    have hq0 : q = 0 := by omega
    have hQ0 : Q = 0 := by rw [hq, hq0, mul_zero]
    omega
  have hQx : IsFibbinary (Q * (x * t)) := (geom_fib_and_bound hgap_x hfx b).2
  have hQy : IsFibbinary (Q * (y * t)) := (geom_fib_and_bound hgap_y hfy b).2
  let w₀ := q * t
  have hw₀_pos : 0 < w₀ := Nat.mul_pos hq_pos ht
  let e' := (terms m).sum + 1
  let w := 2 ^ e' * w₀
  have hw_pos : 0 < w := by positivity
  have hw_not : w ∉ terms m := by
    intro hmem
    have hbig : (terms m).sum < w := by
      have hp : e' < 2 ^ e' := Nat.lt_two_pow_self
      have hle : 2 ^ e' ≤ 2 ^ e' * w₀ := Nat.le_mul_of_pos_right _ hw₀_pos
      unfold w e' at *
      omega
    exact hbig.not_ge (List.le_sum_of_mem hmem)
  have hw_x : IsFibbinary (w * (a (m + 2) * a (m + 3))) := by
    have heq : w * (a (m + 2) * a (m + 3)) = (Q * (x * t)) * 2 ^ (e' + v) := by
      rw [← hb_spec]
      unfold w w₀ x
      calc 2 ^ e' * (q * t) * (a (m + 2) * (2 ^ v * b))
          = ((b * q) * (a (m + 2) * t)) * (2 ^ e' * 2 ^ v) := by ring
        _ = (Q * (a (m + 2) * t)) * 2 ^ (e' + v) := by rw [← hq, ← pow_add]
    rw [heq, fib_scale]
    exact hQx
  have hw_y : IsFibbinary (y * (a (m + 3) * w)) := by
    have heq : y * (a (m + 3) * w) = (Q * (y * t)) * 2 ^ (e' + v) := by
      rw [← hb_spec]
      unfold w w₀
      calc y * (2 ^ v * b * (2 ^ e' * (q * t)))
          = ((b * q) * (y * t)) * (2 ^ e' * 2 ^ v) := by ring
        _ = (Q * (y * t)) * 2 ^ (e' + v) := by rw [← hq, ← pow_add]
    rw [heq, fib_scale]
    exact hQy
  exact ⟨m, w, hmB, hw_pos, hw_not, hw_x, hw_y⟩

private lemma doors_scale {y : ℕ} (h : HasLateDoors y) (e : ℕ) : HasLateDoors (2 ^ e * y) := by
  intro B
  obtain ⟨m, w, hmB, hw_pos, hw_not, hwx, hwy⟩ := h B
  refine ⟨m, w, hmB, hw_pos, hw_not, hwx, ?_⟩
  rw [show 2 ^ e * y * (a (m + 3) * w) = y * (a (m + 3) * w) * 2 ^ e by ring, fib_scale]
  exact hwy

end Helpers

/-- **Theorem 1 (Unconditional Fibbinary Multiplier Existence)**: Every odd `u` admits an odd
multiplier `t ≡ u (mod 4)` such that `t * u` is Fibbinary. -/
theorem unconditional_fibbinary_multiplier_exists {u : ℕ} (hu : Odd u) :
    ∃ t : ℕ, Odd t ∧ t % 4 = u % 4 ∧ IsFibbinary (t * u) := by
  obtain ⟨hd_pos, hdvd⟩ := geom_dvd_of_odd hu (M := 2)
  let d := Nat.totient u
  let M := 2 * d
  let Q := ∑ j ∈ Finset.range u, 2 ^ (j * M)
  have hgap : 2 * 1 < 2 ^ M := by
    have h2M : 2 ≤ M := by dsimp [M]; omega
    have hpow : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) h2M
    omega
  have hQ_fib : IsFibbinary Q := by
    have h := (geom_fib_and_bound (c := 1) (M := M) hgap (by unfold IsFibbinary; decide) u).2
    simpa only [mul_one] using h
  have hu_pos : 0 < u := hu.pos
  have hQ_mod4 : Q % 4 = 1 := by
    have hsplit : Q = (∑ j ∈ Finset.range (u - 1), 2 ^ ((j + 1) * M)) + 2 ^ (0 * M) := by
      dsimp [Q]
      conv_lhs => rw [show u = (u - 1) + 1 by omega, Finset.sum_range_succ']
    have hdvd4 : 4 ∣ ∑ j ∈ Finset.range (u - 1), 2 ^ ((j + 1) * M) := by
      apply Finset.dvd_sum
      intro j _
      have hexp : 2 ≤ (j + 1) * M := by
        have h2M : 2 ≤ M := by dsimp [M]; omega
        have h1 : 1 ≤ j + 1 := by omega
        nlinarith
      have hpow : 2 ^ 2 ∣ 2 ^ ((j + 1) * M) := Nat.pow_dvd_pow 2 hexp
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hpow
    obtain ⟨s, hs⟩ := hdvd4
    rw [hsplit, hs, zero_mul, pow_zero]
    omega
  obtain ⟨t, ht⟩ := hdvd
  change Q = u * t at ht
  have hmod_ut : (u * t) % 4 = 1 := by rw [← ht]; exact hQ_mod4
  have hu_mod : u % 4 = 1 ∨ u % 4 = 3 := by have := Nat.odd_iff.mp hu; omega
  have ht_mod : t % 4 = u % 4 := by
    rw [Nat.mul_mod] at hmod_ut
    rcases hu_mod with h1 | h3
    · rw [h1] at hmod_ut ⊢; omega
    · rw [h3] at hmod_ut ⊢; omega
  have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
  refine ⟨t, ht_odd, ht_mod, ?_⟩
  rwa [mul_comm, ← ht]

/-- **Theorem 2a (Symmetry of `Edge8`)**: `Edge8` is symmetric. -/
theorem unconditional_edge8_symm {x y : ℕ} (h : Edge8 x y) : Edge8 y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.1,
    let ⟨t, ht, hfx, hfy⟩ := h.2.2.2.2.2; ⟨t, ht, hfy, hfx⟩⟩

private lemma edge8_path_symm {x y : ℕ} (h : Relation.ReflTransGen Edge8 x y) :
    Relation.ReflTransGen Edge8 y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hab ih => exact Relation.ReflTransGen.head (unconditional_edge8_symm hab) ih

/-- **Theorem 2b (Exact Two-Component Connectivity of `Edge8`)**: Two odd integers are connected
in the carry-free radius-8 compatibility graph `Edge8` if and only if they are congruent mod 4. -/
theorem unconditional_edge8_two_component_connectivity {u v : ℕ} (hu : Odd u) (hv : Odd v) :
    Relation.ReflTransGen Edge8 u v ↔ u % 4 = v % 4 := by
  constructor
  · intro hpath
    induction hpath with
    | refl => rfl
    | @tail _ _ _ hab ih => exact (ih hab.1).trans hab.2.2.1
  · intro hmod
    have hto : Relation.ReflTransGen Edge8 u (u % 4) := edge8_path_symm (reach_from_seed u hu)
    have hfrom : Relation.ReflTransGen Edge8 (v % 4) v := reach_from_seed v hv
    rw [← hmod] at hfrom
    exact hto.trans hfrom

/-- **Theorem 3 (Unconditional Multiplier-to-Doors)**: If `t > 0`, `IsFibbinary (y * t)`, and
`IsFibbinary (t * a n)` holds for infinitely many `n`, then every dyadic multiple `2 ^ e * y`
unconditionally admits arbitrarily late legal one-step doors. -/
theorem unconditional_unbounded_fibbinary_gives_all_dyadic_doors {t y : ℕ} (ht : 0 < t)
    (hyt : IsFibbinary (y * t)) (hinf : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ IsFibbinary (t * a n)) :
    ∀ e : ℕ, HasLateDoors (2 ^ e * y) := by
  have hunb : ∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ B < a i ∧ IsFibbinary (a i * t) := by
    intro B
    obtain ⟨i, hi1, hgt, hf⟩ := unbounded_of_inf hinf B
    exact ⟨i, hi1, hgt, by rwa [mul_comm]⟩
  intro e
  exact doors_scale (door_of_unbounded_joint ht hunb hyt) e

/-- **Theorem 4a (Unconditional Dyadic Downward Closure)**: If `a n = 2 ^ e * u` (`n ≥ 1`, `u ≥ 1`)
and `k ≤ e`, then `2 ^ k * u` already appears in `a` at some index `m ≤ n + 2`. -/
theorem unconditional_ray_drop_twos {n e k u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hke : k ≤ e)
    (han : a n = 2 ^ e * u) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 2 ∧ a m = 2 ^ k * u := by
  have hmem : 2 ^ e * u ∈ terms (n - 1) :=
    mem_terms_iff_exists_a.mpr ⟨n, hn, by omega, han⟩
  have hrew : 2 ^ e * u = 2 ^ (e - k) * (2 ^ k * u) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hke]
  rw [hrew] at hmem
  have hdrop : 2 ^ k * u ∈ terms (n - 1) :=
    drop_twos (n - 1) (2 ^ k * u) (e - k) (Nat.mul_pos (by positivity) hu) hmem
  obtain ⟨m, hm1, hmn, ham⟩ := mem_terms_iff_exists_a.mp hdrop
  exact ⟨m, hm1, by omega, ham⟩

/-- **Theorem 4b (Unconditional Dyadic Ray Equivalence)**: For every odd `u`, having a complete
dyadic ray is unconditionally equivalent to having infinitely many dyadic multiples in A266191. -/
theorem unconditional_infinite_ray_equiv {u : ℕ} (hu : Odd u) :
    CompleteRay u ↔ ∀ B : ℕ, ∃ n e : ℕ, B ≤ n ∧ a n = 2 ^ e * u := by
  constructor
  · intro hray B
    let M := 1 + ∑ v ∈ Finset.range (B + 1), a v
    obtain ⟨n, hn1, han⟩ := hray (M + 1)
    have hgt : M < a n := by
      have hp : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
      have hle : 2 ^ (M + 1) ≤ 2 ^ (M + 1) * u := Nat.le_mul_of_pos_right _ hu.pos
      omega
    have hBn : B ≤ n := by
      by_contra! hlt
      have hmem : n ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
      have hle_sum : a n ≤ ∑ v ∈ Finset.range (B + 1), a v :=
        Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hmem
      omega
    exact ⟨n, M + 1, hBn, han⟩
  · intro hinf e
    obtain ⟨n, hn1, hgt, ⟨e', he'⟩⟩ :=
      unbounded_of_inf (P := fun n => ∃ e' : ℕ, a n = 2 ^ e' * u)
        (fun B => let ⟨n, e', hBn, han⟩ := hinf B; ⟨n, hBn, e', han⟩) (2 ^ e * u)
    have hle : e ≤ e' := by
      by_contra! hlt
      have hpow : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 2 ^ e' * u ≤ 2 ^ e * u := Nat.mul_le_mul_right u hpow
      omega
    obtain ⟨m, hm1, _, ham⟩ := unconditional_ray_drop_twos hn1 hu.pos hle he'
    exact ⟨m, hm1, ham⟩

/-- **Theorem 4c (Unconditional Odd-Part Recurrence Equivalence)**: For every odd `u`, having a
complete dyadic ray is unconditionally equivalent to appearing infinitely often as `(a n).divMaxPow 2`. -/
theorem unconditional_infinite_ray_iff_inf_oddPart {u : ℕ} (hu : Odd u) :
    CompleteRay u ↔ ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B ≤ n ∧ (a n).divMaxPow 2 = u := by
  rw [unconditional_infinite_ray_equiv hu]
  constructor
  · intro h B
    obtain ⟨n, e, hBn, han⟩ := h (B + 1)
    refine ⟨n, by omega, by omega, ?_⟩
    rw [han]
    exact odd_divMaxPow_pow e u hu
  · intro h B
    obtain ⟨n, _, hBn, hdm⟩ := h B
    refine ⟨n, padicValNat 2 (a n), hBn, ?_⟩
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    rw [hdm] at hspec
    exact hspec.symm

/-- **Theorem 4d (Unconditional Four-Way Equivalence: Complete Dyadic Ray ↔ Arbitrarily Late
Compatibility)**: For every odd `u`, having a complete dyadic ray is unconditionally equivalent
to `Late u` (`∀ B, ∃ m ≥ B, IsFibbinary (u * (a (m + 2) * a (m + 3)))`). -/
theorem unconditional_complete_ray_iff_late {u : ℕ} (hu : Odd u) :
    CompleteRay u ↔ Late u := by
  constructor
  · intro hray B
    let e := (terms (B + 2)).sum + 1
    obtain ⟨n, hn1, han⟩ := hray e
    have hgt : (terms (B + 2)).sum < a n := by
      have hp : e < 2 ^ e := Nat.lt_two_pow_self
      have hle : 2 ^ e ≤ 2 ^ e * u := Nat.le_mul_of_pos_right _ hu.pos
      omega
    have hn_ge : B + 4 ≤ n := by
      by_contra! hlt
      have hmem : a n ∈ terms (B + 2) :=
        mem_terms_iff_exists_a.mpr ⟨n, hn1, by omega, rfl⟩
      exact hgt.not_ge (List.le_sum_of_mem hmem)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    refine ⟨m, by omega, ?_⟩
    have hfib := triple_fibbinary (n := m + 1) (by omega)
    rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, han] at hfib
    have heq : 2 ^ e * u * a (m + 3) * a (m + 2) = (u * (a (m + 2) * a (m + 3))) * 2 ^ e := by ring
    rw [heq, fib_scale] at hfib
    exact hfib
  · intro hl e
    let k := 2 ^ e * u
    have hk : 0 < k := Nat.mul_pos (by positivity) hu.pos
    let ok : ℕ → Prop := fun i => IsFibbinary (k * (a (i + 2) * a (i + 3)))
    have hmany : ∀ t : ℕ, ∃ N : ℕ, t ≤ ((Finset.range N).filter ok).card := by
      intro t
      induction t with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ t ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨i, hi, hf⟩ := hl N
        have hv : ok i := by
          unfold ok k
          rw [show 2 ^ e * u * (a (i + 2) * a (i + 3)) =
            u * (a (i + 2) * a (i + 3)) * 2 ^ e by ring, fib_scale]
          exact hf
        have hsub : insert i ((Finset.range N).filter ok) ⊆ (Finset.range (i + 1)).filter ok := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩
          · obtain ⟨hj, hg⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (by omega)), hg⟩
        have hh := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by
          intro hm
          have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          omega)] at hh
        exact ⟨i + 1, by omega⟩
    obtain ⟨N, hN⟩ := hmany (k + 1)
    have hk_mem : k ∈ terms N := by
      by_contra hnot
      let G := (Finset.range N).filter ok
      have hinj : Set.InjOn (fun i => a (i + 4)) (G : Set ℕ) := by
        intro i _ j _ h
        have := injection (i + 4) (j + 4) (by omega) (by omega) h
        omega
      have hsub : G.image (fun i => a (i + 4)) ⊆ (Finset.range (k + 1)).erase 0 := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hir, hfib⟩ := Finset.mem_filter.mp hi
        have hir_lt : i < N := Finset.mem_range.mp hir
        have hnot_i : k ∉ terms i := by
          intro hm
          obtain ⟨j, hj1, hji, haj⟩ := mem_terms_iff_exists_a.mp hm
          exact hnot (mem_terms_iff_exists_a.mpr ⟨j, hj1, by omega, haj⟩)
        have hle : a (i + 4) ≤ k := by
          rw [a_eq_next (by omega), show i + 4 - 4 = i by omega]
          unfold next
          refine Nat.sInf_le ⟨hk, hnot_i, ?_⟩
          rw [terms_getLastD, terms_dropLast_getLastD]
          have hrew : k * a (i + 3) * a (i + 2) = k * (a (i + 2) * a (i + 3)) := by ring
          rw [hrew]; exact hfib
        have hpos : 0 < a (i + 4) := a_pos (by omega)
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have hcard : G.card ≤ ((Finset.range (k + 1)).erase 0).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hcard
      change k + 1 ≤ G.card at hN
      omega
    obtain ⟨n, hn1, _, han⟩ := mem_terms_iff_exists_a.mp hk_mem
    exact ⟨n, hn1, han⟩

/-- **Theorem 5 (Unconditional Ray-to-Neighbor Doors)**: If an odd `u` has infinitely many dyadic
multiples in A266191 and `Edge8 u v`, then every `2 ^ e * v` unconditionally admits arbitrarily
late legal one-step doors. -/
theorem unconditional_ray_to_neighbor_doors {u v : ℕ} (huv : Edge8 u v)
    (hinf : ∀ B : ℕ, ∃ n e : ℕ, B ≤ n ∧ a n = 2 ^ e * u) :
    ∀ e : ℕ, HasLateDoors (2 ^ e * v) := by
  obtain ⟨_, _, _, _, _, ⟨t, ht, hfu, hfv⟩⟩ := huv
  apply unconditional_unbounded_fibbinary_gives_all_dyadic_doors ht hfv
  intro B
  obtain ⟨n, e, hBn, han⟩ := hinf B
  refine ⟨n, hBn, ?_⟩
  rw [han, show t * (2 ^ e * u) = (u * t) * 2 ^ e by ring, fib_scale]
  exact hfu

/-- **Theorem 6 (Unconditional Class-1 Infinitude-or-Infinite-Ray-Doors Dichotomy)**:
EITHER infinitely many distinct actual odd integers `u ≡ 1 (mod 4)` occur as terms of A266191,
OR some odd `u ≡ 1 (mod 4)` has a complete infinite dyadic ray AND every `Edge8`-neighbor `v`
of `u` unconditionally admits arbitrarily late legal one-step doors for all `2 ^ e * v`. -/
theorem unconditional_class1_infinitude_or_infinite_ray_doors :
    (∀ K : ℕ, ∃ S : Finset ℕ, K ≤ S.card ∧
        ∀ u ∈ S, Odd u ∧ u % 4 = 1 ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = u) ∨
    (∃ u : ℕ, Odd u ∧ u % 4 = 1 ∧ CompleteRay u ∧
        ∀ v : ℕ, Edge8 u v → ∀ e : ℕ, HasLateDoors (2 ^ e * v)) := by
  let f : ℕ → ℕ := fun k => (a (3 * k + 2)).divMaxPow 2
  have hf_prop : ∀ k : ℕ, Odd (f k) ∧ f k % 4 = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ a m = f k := by
    intro k
    have hpos : 0 < a (3 * k + 2) := a_pos (by omega)
    have hodd : Odd (f k) := divMaxPow_odd hpos
    have hmod : f k % 4 = 1 := by
      have h := divMaxPow_a_mod_four (n := 3 * k + 2) (by omega)
      have hrem : (3 * k + 2) % 3 = 2 := by omega
      rw [if_pos hrem] at h
      exact h
    have hspec : 2 ^ padicValNat 2 (a (3 * k + 2)) * f k = a (3 * k + 2) :=
      Nat.pow_padicValNat_mul_divMaxPow 2 (a (3 * k + 2))
    obtain ⟨m, hm1, _, ham⟩ := unconditional_ray_drop_twos (n := 3 * k + 2)
      (e := padicValNat 2 (a (3 * k + 2))) (k := 0) (u := f k)
      (by omega) hodd.pos (Nat.zero_le _) hspec.symm
    simp only [pow_zero, one_mul] at ham
    exact ⟨hodd, hmod, m, hm1, ham⟩
  by_cases hunb : ∀ B : ℕ, ∃ k : ℕ, B < f k
  · left
    intro K
    induction K with
    | zero => exact ⟨∅, Nat.zero_le _, fun _ h => by simp at h⟩
    | succ K ih =>
      obtain ⟨S, hKS, hS⟩ := ih
      let B := S.sum id
      obtain ⟨k, hk⟩ := hunb B
      have hnot : f k ∉ S := by
        intro hmem
        have hle : f k ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
        omega
      refine ⟨insert (f k) S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot]; omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hf_prop k
        · exact hS u huS
  · right
    push Not at hunb
    obtain ⟨M, hM⟩ := hunb
    have hinf_some : ∃ u ∈ Finset.range (M + 1), ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧ f k = u := by
      by_contra! hfin
      let g : ℕ → ℕ := fun u => if h : u ∈ Finset.range (M + 1) then Classical.choose (hfin u h) else 0
      let B₀ := 1 + ∑ u ∈ Finset.range (M + 1), g u
      have hmem : f B₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by have := hM B₀; omega)
      have hle : g (f B₀) ≤ ∑ u ∈ Finset.range (M + 1), g u :=
        Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
      have hspec := Classical.choose_spec (hfin (f B₀) hmem)
      have hg_eq : g (f B₀) = Classical.choose (hfin (f B₀) hmem) := dif_pos hmem
      exact hspec B₀ (by omega) rfl
    obtain ⟨u, _, hu_inf⟩ := hinf_some
    obtain ⟨k₀, _, rfl⟩ := hu_inf 0
    have hodd : Odd (f k₀) := (hf_prop k₀).1
    have hmod : f k₀ % 4 = 1 := (hf_prop k₀).2.1
    have hinf_dm : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B ≤ n ∧ (a n).divMaxPow 2 = f k₀ := by
      intro B
      obtain ⟨k, hBk, hfk⟩ := hu_inf B
      exact ⟨3 * k + 2, by omega, by omega, hfk⟩
    have hray : CompleteRay (f k₀) := (unconditional_infinite_ray_iff_inf_oddPart hodd).mpr hinf_dm
    have hinf_ray : ∀ B : ℕ, ∃ n e : ℕ, B ≤ n ∧ a n = 2 ^ e * f k₀ :=
      (unconditional_infinite_ray_equiv hodd).mp hray
    refine ⟨f k₀, hodd, hmod, hray, fun v huv e => ?_⟩
    exact unconditional_ray_to_neighbor_doors huv hinf_ray e

/-- **Theorem 7 (One-Step Legal Doors Alone Force Class-1 Completeness from Any Single Seed
or Multiplier)**: Under `OneStepDoorPrinciple`, a single multiplier `t ≡ r (mod 4)` (`r ∈ {1, 3}`)
making `t * a n` Fibbinary infinitely often forces EVERY positive integer with odd part `≡ r (mod 4)`
to occur in A266191. -/
theorem unconditional_one_step_doors_class_completeness (hdoor : OneStepDoorPrinciple)
    {r t : ℕ} (hr : r = 1 ∨ r = 3) (ht_mod : t % 4 = r)
    (hinf : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ IsFibbinary (t * a n)) :
    ∀ k : ℕ, 1 ≤ k → k.divMaxPow 2 % 4 = r → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨y, hy_odd, hy_mod, hyt⟩ := unconditional_fibbinary_multiplier_exists ht_odd
  have hray_y : CompleteRay y := by
    intro e
    have hk : 1 ≤ 2 ^ e * y := Nat.mul_pos (by positivity) hy_odd.pos
    exact hdoor (2 ^ e * y) hk
      (unconditional_unbounded_fibbinary_gives_all_dyadic_doors ht_odd.pos hyt hinf e)
  have hstep : ∀ {a' b' : ℕ}, Edge8 a' b' → CompleteRay a' → CompleteRay b' := by
    intro a' b' hab hra e
    have hinf_a : ∀ B : ℕ, ∃ n e' : ℕ, B ≤ n ∧ a n = 2 ^ e' * a' :=
      (unconditional_infinite_ray_equiv hab.1).mp hra
    have hk : 1 ≤ 2 ^ e * b' := Nat.mul_pos (by positivity) hab.2.1.pos
    exact hdoor (2 ^ e * b') hk (unconditional_ray_to_neighbor_doors hab hinf_a e)
  have hpath_ray : ∀ {u v : ℕ}, Relation.ReflTransGen Edge8 u v → CompleteRay u → CompleteRay v := by
    intro u v hp hu
    induction hp with
    | refl => exact hu
    | @tail _ _ _ hab ih => exact hstep hab ih
  intro k hk hkmod
  let u := k.divMaxPow 2
  have hu_odd : Odd u := divMaxPow_odd (by omega)
  have hyu : y % 4 = u % 4 := by dsimp [u]; omega
  have hpath : Relation.ReflTransGen Edge8 y u :=
    (unconditional_edge8_two_component_connectivity hy_odd hu_odd).mpr hyu
  obtain ⟨n, hn1, han⟩ := hpath_ray hpath hray_y (padicValNat 2 k)
  rw [Nat.pow_padicValNat_mul_divMaxPow 2 k] at han
  exact ⟨n, hn1, han⟩

/-- **Theorem 8 (Single Infinite Ray + One-Step Doors Force Entire Mod-4 Class)**:
Under `OneStepDoorPrinciple`, if ANY single odd `u ≡ r (mod 4)` (`r ∈ {1, 3}`) has infinitely
many dyadic multiples in A266191, then EVERY positive integer with odd part `≡ r (mod 4)` occurs. -/
theorem unconditional_one_step_doors_single_ray_class_completeness (hdoor : OneStepDoorPrinciple)
    {r u : ℕ} (hr : r = 1 ∨ r = 3) (hu_mod : u % 4 = r)
    (hinf : ∀ B : ℕ, ∃ n e : ℕ, B ≤ n ∧ a n = 2 ^ e * u) :
    ∀ k : ℕ, 1 ≤ k → k.divMaxPow 2 % 4 = r → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
  obtain ⟨t, _, ht_mod, htu⟩ := unconditional_fibbinary_multiplier_exists hu_odd
  apply unconditional_one_step_doors_class_completeness hdoor hr (ht_mod.trans hu_mod)
  intro B
  obtain ⟨n, e, hBn, han⟩ := hinf B
  refine ⟨n, hBn, ?_⟩
  rw [han, show t * (2 ^ e * u) = (t * u) * 2 ^ e by ring, fib_scale]
  exact htu

/-- **Theorem 9 (One-Step Legal Doors Alone Force Infinitely Many Actual Class-1 Odd Terms)**:
Assuming ONLY `OneStepDoorPrinciple` (zero supply, growth, or collision hypotheses), infinitely
many distinct actual odd integers `u ≡ 1 (mod 4)` appear as terms `a n = u` of OEIS A266191. -/
theorem unconditional_one_step_doors_imply_infinitely_many_class1_actual_odds
    (hdoor : OneStepDoorPrinciple) :
    ∀ K : ℕ, ∃ S : Finset ℕ, K ≤ S.card ∧
      ∀ u ∈ S, Odd u ∧ u % 4 = 1 ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = u := by
  rcases unconditional_class1_infinitude_or_infinite_ray_doors with hinf | ⟨u, hu_odd, hu_mod, hray, _⟩
  · exact hinf
  · have hinf_u : ∀ B : ℕ, ∃ n e : ℕ, B ≤ n ∧ a n = 2 ^ e * u :=
      (unconditional_infinite_ray_equiv hu_odd).mp hray
    have hall := unconditional_one_step_doors_single_ray_class_completeness hdoor
      (Or.inl rfl) hu_mod hinf_u
    intro K
    refine ⟨(Finset.range K).image (fun j => 4 * j + 1), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    · intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hv_odd : Odd (4 * j + 1) := ⟨2 * j, by ring⟩
      have hdm : (4 * j + 1).divMaxPow 2 = 4 * j + 1 := by
        simpa using odd_divMaxPow_pow 0 (4 * j + 1) hv_odd
      refine ⟨hv_odd, by omega, hall (4 * j + 1) (by omega) ?_⟩
      rw [hdm]; omega

/-- **Theorem 10 (Unconditional Equivalence of Dyadic-Hit and Exact-Hit One-Step Door Principles)**:
By greedy half-precedence (`drop_twos`), requiring one-step legal doors for `k` to force merely
SOME dyadic multiple `2 ^ j * k` to occur is unconditionally equivalent to forcing `k` itself. -/
theorem unconditional_weak_dyadic_doors_iff_strong_doors :
    (∀ k : ℕ, 1 ≤ k → HasLateDoors k → ∃ j n : ℕ, 1 ≤ n ∧ a n = 2 ^ j * k) ↔
    OneStepDoorPrinciple := by
  constructor
  · intro hweak k hk hdoors
    obtain ⟨j, n, hn1, han⟩ := hweak k hk hdoors
    obtain ⟨m, hm1, _, ham⟩ := unconditional_ray_drop_twos hn1 hk (Nat.zero_le j) han
    simp only [pow_zero, one_mul] at ham
    exact ⟨m, hm1, ham⟩
  · intro hstrong k hk hdoors
    obtain ⟨n, hn1, han⟩ := hstrong k hk hdoors
    exact ⟨0, n, hn1, by simpa using han⟩

end OMA.Odd266.UnconditionalDoorDichotomyAndCarryGraph
