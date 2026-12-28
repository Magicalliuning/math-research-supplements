import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

namespace BealFifthPowerTrace

abbrev F := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- A quadratic character evaluated in the prime field, with integer output. -/
private def chi (x : F) : ℤ := if x = 0 then 0 else if x ^ 5 = 1 then 1 else -1

/-- The character-sum trace of a short Weierstrass equation. -/
def trace (a b : F) : ℤ :=
  -((List.finRange 11).map (fun i => chi ((i.val : F) ^ 3 + a * i.val + b))).sum

/-- The seven curves of FNS Lemma 2.3 have these j-invariants modulo 11.
The two CM curves contribute 0 and 1. The remaining five contribute
4, 2, 4, 3, 7 in the order 54a1, 96a1, 864a1, 864b1, 864c1. -/
abbrev modelJ (j : F) : Prop := j ∈ ([0, 1, 4, 2, 4, 3, 7] : List F)

abbrev nonCMJ (j : F) : Prop := j ∈ ([4, 2, 4, 3, 7] : List F)

private def discFactor (a b : F) := 4*a^3 + 27*b^2

/-- 1728 is 1 modulo 11, so this is the usual j-invariant whenever
the Weierstrass model has nonzero discriminant. -/
def jInvariant (a b : F) : F := 4*a^3 * (discFactor a b)^9

theorem ninth_is_inverse {x : F} (hx : x ≠ 0) : x ^ 9 = x⁻¹ := by
  apply (mul_right_cancel₀ hx)
  rw [inv_mul_cancel₀ hx, ← pow_succ]
  exact ZMod.pow_card_sub_one_eq_one hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem character_table : ∀ a b : F, discFactor a b ≠ 0 →
    (modelJ (jInvariant a b) →
      trace a b ∈ ([0, -6, -4, -3, -2, 2, 3, 4, 6] : List ℤ)) ∧
    (nonCMJ (jInvariant a b) → trace a b ≠ 0) ∧
    (jInvariant a b = 0 ∨ jInvariant a b = 1 → trace a b = 0) ∧
    (jInvariant a b = 6 → trace a b = 1 ∨ trace a b = -1) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem fifth_cases : ∀ u v w : F, w ≠ 0 → w = u^10 + v^15 →
    (u = 0 ∧ v^15 * w^9 = 1) ∨ (v = 0 ∧ v^15 * w^9 = 0) ∨ v^15 * w^9 = 6 := by
  decide

/-- Apply trace equality at good reduction to a square/cube Frey model
whose square and cube terms are both fifth powers. -/
theorem forced_cm_at_eleven {u v w a b A B : F}
    (wn : w ≠ 0) (eqn : w = u^10 + v^15)
    (good : discFactor a b ≠ 0) (goodModel : discFactor A B ≠ 0)
    (freyJ : jInvariant a b = v^15 * w^9)
    (target : modelJ (jInvariant A B)) (sameTrace : trace a b = trace A B) :
    (u = 0 ∨ v = 0) ∧ ¬ nonCMJ (jInvariant A B) := by
  obtain ⟨_, _, special, generic⟩ := character_table a b good
  obtain ⟨values, nz, _, _⟩ := character_table A B goodModel
  have h := values target
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases fifth_cases u v w wn eqn with ⟨hu, h1⟩ | ⟨hv, h0⟩ | h6
  · exact ⟨Or.inl hu, fun nc => nz nc (sameTrace ▸ special (Or.inr (freyJ.trans h1)))⟩
  · exact ⟨Or.inr hv, fun nc => nz nc (sameTrace ▸ special (Or.inl (freyJ.trans h0)))⟩
  · have ht := generic (freyJ.trans h6)
    omega

/-- Multiplicative reduction would require a model trace congruent to
±12 modulo `p`. None of the model traces does, for any prime `p ≥ 13`. -/
theorem good_at_eleven {p : ℕ} {A B : F} (hp : p.Prime) (large : 13 ≤ p)
    (good : discFactor A B ≠ 0) (target : modelJ (jInvariant A B)) :
    ¬ ((p : ℤ) ∣ 12 - trace A B ∨ (p : ℤ) ∣ 12 + trace A B) := by
  have h := (character_table A B good).1 target
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have bound (k : ℕ) (hk : k ∈ ([6,8,9,10,12,14,15,16,18] : List ℕ)) :
      ¬ p ∣ k := by
    intro hd
    have kn : 0 < k ∧ k ≤ 18 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    have pp := Nat.le_of_dvd kn.1 hd
    have p18 : p ≤ 18 := le_trans pp kn.2
    have pcase : p = 13 ∨ p = 17 := by
      interval_cases p <;> norm_num at *
    rcases pcase with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega
  rw [not_or]
  rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] <;> constructor <;>
    norm_num <;>
    first | exact_mod_cast bound 6 (by decide) | exact_mod_cast bound 8 (by decide)
          | exact_mod_cast bound 9 (by decide) | exact_mod_cast bound 10 (by decide)
          | exact_mod_cast bound 12 (by decide) | exact_mod_cast bound 14 (by decide)
          | exact_mod_cast bound 15 (by decide) | exact_mod_cast bound 16 (by decide)
          | exact_mod_cast bound 18 (by decide)

#print axioms forced_cm_at_eleven
#print axioms good_at_eleven

/-- Jaswal's four special-parameter residues cannot be fifth powers of
units mod 25. Of the seven residues in Theorem 6.25(a), only 18 survives. -/
theorem fifth_unit_mod_25 : ∀ x : ZMod 25, x.val % 5 ≠ 0 →
    x^5 ∉ ([3, 8, 13, 23] : List (ZMod 25)) ∧
    (x^5 ∈ ([2, 3, 4, 8, 13, 18, 23] : List (ZMod 25)) → x^5 = 18) := by
  decide

/-- Common sign for the fifth-power sum and the linear factor yields
this identity in any residue ring, including the ring modulo p². -/
theorem fifth_factor_obstruction {R : Type*} [CommRing R] {a b : R}
    (same : (a + b)^5 = a^5 + b^5) :
    5 * a * b * (a+b) * (a^2+a*b+b^2) = 0 := by
  linear_combination same

/-- At a prime 2 mod 3 there are no nontrivial cubic roots of unity.
Consequently the common-sign condition forces a zero coordinate. -/
theorem exponent_divides_input {p : ℕ} [Fact p.Prime] (large : 5 < p)
    (residue : p % 3 = 2) {a b : ZMod p} (sum_ne : a+b ≠ 0)
    (same : (a+b)^5 = a^5+b^5) : a = 0 ∨ b = 0 := by
  by_contra! units
  have not_five : (5 : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_eq_zero_iff 5 p).mp h)
  have not_three : (3 : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p)) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have quadratic : a^2+a*b+b^2 = 0 :=
    (mul_eq_zero.mp (fifth_factor_obstruction same)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero not_five units.1) units.2) sum_ne)
  have cubes : a^3 = b^3 := by linear_combination (a-b)*quadratic
  let k := 2*(p/3)+1
  have ek : 3*k = (p-1)+(p-1)+1 := by dsimp [k]; omega
  have recover (x : ZMod p) (hx : x ≠ 0) : (x^3)^k = x := by
    rw [← pow_mul, ek, pow_succ, pow_add, ZMod.pow_card_sub_one_eq_one hx, one_mul, one_mul]
  have ab : a = b := (recover a units.1).symm.trans ((congrArg (·^k) cubes).trans (recover b units.2))
  subst b
  have h : 3 * a^2 = 0 := by linear_combination quadratic
  exact (mul_ne_zero not_three (pow_ne_zero _ units.1)) h

#print axioms fifth_unit_mod_25
#print axioms fifth_factor_obstruction
#print axioms exponent_divides_input

/-- When the second summand is already a cube, the nonzero case actually
requires a ninth root of unity of exact order nine. -/
theorem ninth_root_at_exponent {p : ℕ} [Fact p.Prime] (large : 5 < p)
    {a v s : ZMod p} (ha : a ≠ 0) (hv : v ≠ 0) (hs : s^2 = 1)
    (sum : a+v^3 = s) (same : (a+v^3)^5 = a^5+(v^3)^5) :
    orderOf (-s*v) = 9 ∧ 9 ∣ p-1 := by
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  have n5 : (5 : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_eq_zero_iff 5 p).mp h)
  have n3 : (3 : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p)) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have quad := (mul_eq_zero.mp (fifth_factor_obstruction same)).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero n5 ha) (pow_ne_zero _ hv)) (sum ▸ sn))
  have ab : a*v^3 = 1 := by
    rw [← sum] at hs
    linear_combination hs-quad
  let z := -s*v
  have cube : z^3 = -s*v^3 := by dsimp [z]; rw [mul_pow]; linear_combination s*v^3*(-hs)
  have tri : (z^3)^2+z^3+1=0 := by
    rw [cube]
    linear_combination v^6*hs - v^3*(sum.symm) - ab
  have ne : z^3 ≠ 1 := by
    intro e
    rw [e] at tri
    exact n3 (by linear_combination tri)
  have ninth : z^9 = 1 := by linear_combination (z^3-1)*tri
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ord : orderOf z = 3^(1+1) :=
    orderOf_eq_prime_pow (p := 3) (n := 1) (by simpa using ne) (by simpa using ninth)
  have ord' : orderOf z = 9 := ord
  exact ⟨ord', ord' ▸ ZMod.orderOf_dvd_card_sub_one (mul_ne_zero (neg_ne_zero.mpr sn) hv)⟩

#print axioms ninth_root_at_exponent

/-- The generic j-invariant for every auxiliary prime in the
Chebotarev construction, before any modularity or trace comparison. -/
theorem auxiliary_generic_j {q m : ℕ} [Fact q.Prime] (multiple : q-1 ∣ 2*m)
    {u v j : ZMod q} (hu : u ≠ 0) (hv : v ≠ 0)
    (good : u^(2*m)+v^(3*m) ≠ 0)
    (frey : j*(u^(2*m)+v^(3*m)) = 1728*v^(3*m)) :
    2*j = 1728 := by
  have power (x : ZMod q) (hx : x ≠ 0) : x^(2*m) = 1 := by
    obtain ⟨k,hk⟩ := multiple
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  have cubeSquare : (v^(3*m))^2 = 1 := by
    rw [← pow_mul, show 3*m*2 = (2*m)*3 by omega, pow_mul, power v hv, one_pow]
  have sq : (v^(3*m)-1)*(v^(3*m)+1) = 0 := by linear_combination cubeSquare
  have first : v^(3*m)-1=0 := (mul_eq_zero.mp sq).resolve_right (by
    rw [power u hu, add_comm] at good
    exact good)
  have vp : v^(3*m)=1 := sub_eq_zero.mp first
  rw [power u hu, vp] at frey
  linear_combination frey

/-- Two finite sets of exceptional output exponents suffice for any
number of output primes if the two explicitly computed sets are disjoint. -/
theorem two_auxiliary_primes {p : ℕ} {exceptions₁ exceptions₂ : Finset ℕ} {cm : Prop}
    (separate : Disjoint exceptions₁ exceptions₂)
    (first : p ∉ exceptions₁ → cm) (second : p ∉ exceptions₂ → cm) : cm := by
  by_cases h : p ∈ exceptions₁
  · exact second (fun h₂ => Finset.disjoint_left.mp separate h h₂)
  · exact first h

#print axioms auxiliary_generic_j
#print axioms two_auxiliary_primes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The four ordinary trace-six residue strata force the signed output
root to be a square mod 23, by Euler's criterion and w^23 = w mod 23. -/
theorem ordinary_output_square : ∀ s b : ZMod 23, b ≠ 0 →
    (s^2 = 3*b^3 ∨ s^2 = 14*b^3 ∨ s^2 = 19*b^3 ∨ s^2 = 21*b^3) →
    (s^2+b^3)^11 = 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordinary_excludes_22_33 : ∀ u v : ZMod 23, u ≠ 0 → v ≠ 0 →
    ¬(u^22 = 3*v^33 ∨ u^22 = 14*v^33 ∨ u^22 = 19*v^33 ∨ u^22 = 21*v^33) := by
  decide

#print axioms ordinary_output_square
#print axioms ordinary_excludes_22_33

/-- After imposing the conductor and positive root-number rows of Rizzo's
table on either fixed twist, the square and the output are 1 modulo 9.
Here `v` in the integral equation is divisible by 3. -/
theorem fixed_twist_at_three : ∀ u w : ZMod 9,
    (u^2 = 1 ∨ u^2 = 7) →
    ((-u^2 ∈ ([4, 7, 8] : List (ZMod 9))) ∨
      (u^2 ∈ ([1, 2] : List (ZMod 9)))) →
    u^4 = w^23 → u^2 = 1 ∧ w = 1 := by decide

/-- Removing an arbitrary fourth power from an admissible output
preserves its residue modulo 5. -/
theorem fourth_factor_at_five : ∀ c h : ZMod 5,
    (c*h^4 = 2 ∨ c*h^4 = 4) → c = 2 ∨ c = 4 := by decide

#print axioms fixed_twist_at_three
#print axioms fourth_factor_at_five

/-- For the quartic/cubic Frey model there is no good reduction at 7
with trace -1. Count the seven fibers over each x directly. -/
private def chi7 (x : ZMod 7) : ℤ :=
  if x = 0 then 0 else if x^3 = 1 then 1 else -1

private def quarticTrace7 (u v : ZMod 7) : ℤ :=
  -((List.finRange 7).map (fun i =>
    chi7 ((i.val : ZMod 7)^3 + 3*v*i.val - 2*u^2))).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem quartic_traces_at_seven : ∀ u v : ZMod 7, u^4+v^3 ≠ 0 →
    quarticTrace7 u v ∈ ([-5,-3,0,1,2,4] : List ℤ) := by decide

theorem seven_obstruction {p : ℕ} (hp : Nat.Prime p) (large : 11 ≤ p) :
    ¬p ∣ 15120 := by
  intro h
  have small : p ∈ [2, 3, 5, 7] := by
    have primeFactors : (15120 : ℕ).primeFactors = {2, 3, 5, 7} := by decide
    have mem := (Nat.mem_primeFactors (n := 15120)).mpr ⟨hp, h, by decide⟩
    simpa [primeFactors] using mem
  simp at small
  omega

#print axioms quartic_traces_at_seven
#print axioms seven_obstruction

/-- In particular the nontrivial roots of X^m+(1-X)^m-1 have no
real conjugate. This algebraic step does not use the open image theorem. -/
theorem real_roots {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : R} {m : ℕ} (hm : 1 < m) (odd : Odd m) (eqn : x^m+(1-x)^m = 1) :
    x = 0 ∨ x = 1 := by
  have strict {a b : R} (ha : 0 < a) (hb : 0 < b) : a^m+b^m < (a+b)^m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have ak := pow_lt_pow_left₀ (lt_add_of_pos_right a hb) ha.le (by omega : k ≠ 0)
    have bk := pow_lt_pow_left₀ (lt_add_of_pos_left b ha) hb.le (by omega : k ≠ 0)
    simp only [pow_succ, mul_add]
    exact add_lt_add (mul_lt_mul_of_pos_right ak ha) (mul_lt_mul_of_pos_right bk hb)
  by_contra! outside
  by_cases hn : x < 0
  · have h := strict (neg_pos.mpr hn) (zero_lt_one : (0 : R) < 1)
    rw [odd.neg_pow, one_pow, show -x+1 = 1-x by ring] at h
    linarith
  have hx : 0 < x := lt_of_le_of_ne (le_of_not_gt hn) outside.1.symm
  by_cases hi : x < 1
  · have h := strict hx (sub_pos.mpr hi)
    rw [show x+(1-x) = 1 by ring, one_pow] at h
    linarith
  have gt : 1 < x := lt_of_le_of_ne (le_of_not_gt hi) outside.2.symm
  have h := strict (sub_pos.mpr gt) (zero_lt_one : (0 : R) < 1)
  rw [one_pow, sub_add_cancel] at h
  rw [show 1-x = -(x-1) by ring, odd.neg_pow] at eqn
  linarith

#print axioms real_roots

end BealFifthPowerTrace
