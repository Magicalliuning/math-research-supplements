import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
open Polynomial

namespace CrossLift

noncomputable abbrev red (p : ℕ) (F : ℤ[X]) := F.map (Int.castRingHom (ZMod p))

theorem multBound {K : Type} [Field K] {P : K[X]} (hP : P ≠ 0) (x : K) :
    P.rootMultiplicity x ≤ P.natDegree := by
  simpa [natDegree_pow, natDegree_X_sub_C] using
    natDegree_le_of_dvd (pow_rootMultiplicity_dvd P x) hP

theorem lowerBound {p : ℕ} [Fact p.Prime] (F M : ℤ[X]) (c : ℤ) (b : ℕ)
    (h : M ∣ F) (hroot : (p : ℤ) ∣ M.eval c)
    (hdef : ¬(p:ℤ)^2 ∣ F.eval c) (hn : red p F ≠ 0)
    (hb : (X - C (c : ZMod p))^b ∣ red p F) :
    b ≤ (red p M).natDegree := by
  obtain ⟨U, rfl⟩ := h
  have hu : ¬(red p U).IsRoot (c:ZMod p) := by
    intro he
    have e : (p:ℤ) ∣ U.eval c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [IsRoot.def] at he
      change eval ((Int.castRingHom (ZMod p)) c) (red p U) = 0 at he
      rw [red, eval_map_apply] at he
      exact he
    apply hdef
    rw [eval_mul, pow_two]
    exact mul_dvd_mul hroot e
  rw [red, Polynomial.map_mul] at hn hb
  have hn' : red p M ≠ 0 := left_ne_zero_of_mul hn
  have ht := (le_rootMultiplicity_iff hn).mpr hb
  rw [rootMultiplicity_mul hn, rootMultiplicity_eq_zero hu, add_zero] at ht
  exact ht.trans (multBound hn' _)

theorem upperBound {q : ℕ} [Fact q.Prime] (F G M : ℤ[X])
    (h : M ∣ F) (hg : M ∣ G) (hF : red q F ≠ 0)
    (hc : (G.leadingCoeff : ZMod q) ≠ 0) :
    M.natDegree ≤ (red q F).natDegree := by
  have hmc : (M.leadingCoeff : ZMod q) ≠ 0 := by
    obtain ⟨V,rfl⟩ := hg
    rw [leadingCoeff_mul, Int.cast_mul] at hc
    exact left_ne_zero_of_mul hc
  have ha : M.natDegree ≤ (red q M).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [red, coeff_map]
    exact hmc
  apply ha.trans
  apply natDegree_le_of_dvd _ hF
  obtain ⟨U,rfl⟩ := h
  exact ⟨red q U, Polynomial.map_mul _⟩

theorem crossPrime {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (F G M : ℤ[X]) (c : ℤ) (b : ℕ)
    (h : M ∣ F) (hg : M ∣ G) (hroot : (p:ℤ) ∣ M.eval c)
    (hn : red p F ≠ 0) (hb : (X - C (c : ZMod p))^b ∣ red p F)
    (hF : red q F ≠ 0) (hc : (G.leadingCoeff : ZMod q) ≠ 0)
    (gap : (red q F).natDegree < b) : (p:ℤ)^2 ∣ F.eval c := by
  by_contra hh
  exact (not_le_of_gt gap) ((lowerBound F M c b h hroot hh hn hb).trans
    (natDegree_map_le.trans (upperBound F G M h hg hF hc)))


theorem forceRoot {p : ℕ} [Fact p.Prime] (F G M : ℤ[X]) (c : ℤ) (i b : ℕ)
    (h : M ∣ F) (hg : M ∣ G) (hpos : 0 < M.natDegree)
    (hl : (G.leadingCoeff : ZMod p) ≠ 0) (h0 : (red p F).eval 0 ≠ 0)
    (hshape : red p G ∣ X^i * (X-C (c : ZMod p))^b) :
    (p:ℤ) ∣ M.eval c := by
  by_contra hn
  have h1 : IsCoprime (red p M) (X - C (c : ZMod p)) := by
    apply IsCoprime.symm
    rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def]
    change ¬ eval ((Int.castRingHom (ZMod p)) c) (red p M) = 0
    rw [red, eval_map_apply]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have h2 : IsCoprime (red p M) X := by
    have ht : IsCoprime (X-C (0:ZMod p)) (red p M) := by
      rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def]
      obtain ⟨U, rfl⟩ := h
      rw [red, Polynomial.map_mul, eval_mul] at h0
      exact left_ne_zero_of_mul h0
    simpa using ht.symm
  have hmg : red p M ∣ red p G := by
    obtain ⟨U,rfl⟩ := hg
    exact ⟨red p U, Polynomial.map_mul _⟩
  have hu := (h2.pow_right.mul_right h1.pow_right).isUnit_of_dvd (hmg.trans hshape)
  have hnz : red p M ≠ 0 := hu.ne_zero
  have hle := upperBound M G M (dvd_refl M) hg hnz hl
  rw [natDegree_eq_zero_of_isUnit hu] at hle
  exact (not_le_of_gt hpos) hle

theorem sevenTwo {F G M : ℤ[X]} {s : ℕ}
    (h : M ∣ F) (hg : M ∣ G) (hpos : 0 < M.natDegree)
    (hl : (G.leadingCoeff : ZMod 7) ≠ 0) (h0 : (red 7 F).eval 0 ≠ 0)
    (hshape : red 7 G ∣ X^(3*s) * (X-C (3:ZMod 7))^s)
    (hb : (X - C (3 : ZMod 7))^s ∣ red 7 F)
    (hF : red 2 F ≠ 0) (hc : (G.leadingCoeff : ZMod 2) ≠ 0)
    (h8 : (red 2 F).natDegree ≤ 8) (hs : 8 < s)
    (hv : ¬ (49:ℤ) ∣ F.eval 3) : False := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3 : (7:ℤ) ∣ M.eval 3 :=
    forceRoot F G M 3 (3*s) s h hg hpos hl h0 (by simpa using hshape)
  have hn : red 7 F ≠ 0 := fun e => h0 (by rw [e, eval_zero])
  apply hv
  change (7:ℤ)^2 ∣ F.eval 3
  exact crossPrime F G M 3 s h hg h3 hn (by simpa using hb) hF hc (lt_of_le_of_lt h8 hs)

end CrossLift


namespace CrossLift

-- These are the exact nonzero coefficients of the degree-28 certificate.
-- Conditions at the other proper orders are automatic at zero.
section Check49
variable {R : Type} [CommRing R] [CharP R 49]

def q5 (w : R) : R := 28*w^2
def q14 (w : R) : R := 3+21*w^2
def q21 (w : R) : R := 45+35*w^2
def q26 (w : R) : R := 14*w^2

theorem row26 (w : R) : q26 w + (Nat.choose 28 26 : R)*w^2 = 0 := by
  norm_num [q26, Nat.choose]
  grind

theorem row21 (w : R) :
    q21 w + (Nat.choose 26 21 : R)*q26 w + (Nat.choose 28 21 : R) = 0 := by
  norm_num [q21, q26, Nat.choose]
  grind

theorem row14 (w : R) (h : w^7 = 17+35*w^2) :
    q14 w + (Nat.choose 21 14 : R)*q21 w*w^7 +
    (Nat.choose 26 14 : R)*q26 w*w^12 + (Nat.choose 28 14 : R)*w^14 = 0 := by
  norm_num [q14, q21, q26, Nat.choose]
  grind

theorem row5 (w : R) (h : w^7 = 17+35*w^2) :
    q5 w + (Nat.choose 14 5 : R)*q14 w*w^9 +
    (Nat.choose 21 5 : R)*q21 w*w^16 + (Nat.choose 26 5 : R)*q26 w*w^21 +
    (Nat.choose 28 5 : R)*w^23 = 0 := by
  norm_num [q5, q14, q21, q26, Nat.choose]
  grind

theorem valueOne (w : R) : 1 + q26 w + q21 w + q14 w + q5 w = 0 := by
  unfold q26 q21 q14 q5
  grind

theorem valueW (w : R) (h : w^7 = 17+35*w^2) :
    w^28 + q26 w*w^26 + q21 w*w^21 + q14 w*w^14 + q5 w*w^5 = 0 := by
  unfold q26 q21 q14 q5
  grind

end Check49
end CrossLift

namespace CrossLift
section Residue
variable {K : Type} [Field K] [CharP K 7]

theorem quarticNoCubic (b t : K) (hr : t^4 + b*t^2 = 0)
    (hd : 6*t^2 + b = 0) : b = 0 := by
  have hh : b = -6*t^2 := by grind
  have h0 : t^4 = 0 := by rw [hh] at hr; grind
  have : t = 0 := by simpa using h0
  grind

theorem secondMark (x : K) (hr : x^2*(x-1)*(x-3) = 0)
    (hd : 6*x^2 - 12*x + 3 = 0) : x = 3 := by
  simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hr
  grind

theorem factorF (x : K) :
    -3 + 12*x - 6*x^2 = -6*(x-3)*(x+1) := by grind

theorem factorG (x : K) :
    8*x^3 - 5*x^4 = -5*x^3*(x-3) := by grind

theorem response (d : K) : 3 + 4*d = 0 ↔ d = 1 := by grind
theorem compatible (d : K) (h : 3 + 4*d = 0) : 2 + 5*d = 0 := by grind
end Residue

section Defect
variable {R : Type} [CommRing R] [CharP R 49]

-- The same triangular rows at the integer reference point 31.
theorem integerRows :
    (28:R) + (Nat.choose 28 26:R)*31^2 = 0 ∧
    (17:R) + (Nat.choose 26 21:R)*28 + (Nat.choose 28 21:R) = 0 ∧
    (17:R) + (Nat.choose 21 14:R)*17*31^7 + (Nat.choose 26 14:R)*28*31^12
      + (Nat.choose 28 14:R)*31^14 = 0 ∧
    (7:R) + (Nat.choose 14 5:R)*17*31^9 + (Nat.choose 21 5:R)*17*31^16
      + (Nat.choose 26 5:R)*28*31^21 + (Nat.choose 28 5:R)*31^23 = 0 := by
  norm_num [Nat.choose]
  grind

theorem integerValues :
    (1:R)+28+17+17+7 = 21 ∧
    (31:R)^28 + 28*31^26 + 17*31^21 + 17*31^14 + 7*31^5 = 14 := by
  grind

theorem liftPower (a : ℕ) :
    (3:R)^(7^(a+1)) = 31 := by
  induction a with
  | zero => norm_num; grind
  | succ a ih => rw [pow_succ 7 (a+1), pow_mul, ih]; grind

-- Control for an incorrect derivative weight: the factor at 3 is 3*D(3).
theorem signedWeight :
    (3:R) * (4*3^3 - 12*3^2 + 6*3) = 5 := by grind

theorem rejectWrongLift (w : R) (h : w^7 = 31) :
    q14 w + (Nat.choose 21 14 : R)*q21 w*w^7 +
    (Nat.choose 26 14 : R)*q26 w*w^12 + (Nat.choose 28 14 : R)*w^14 = 42 + 42*w^2 := by
  norm_num [q14, q21, q26, Nat.choose]
  grind
end Defect

theorem dyadicEq {K : Type} [Field K] [CharP K 2] (x : K) :
    1+x^4+x^8 = (x^2+x+1)^4 := by grind

theorem disjoint (k : ℕ) : ¬ 7 ∣ (2^k+1) := by
  have h : 2^k%7=1 ∨ 2^k%7=2 ∨ 2^k%7=4 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  omega

end CrossLift

#print axioms CrossLift.multBound
#print axioms CrossLift.lowerBound
#print axioms CrossLift.upperBound
#print axioms CrossLift.crossPrime
#print axioms CrossLift.forceRoot
#print axioms CrossLift.sevenTwo
#print axioms CrossLift.row26
#print axioms CrossLift.row21
#print axioms CrossLift.row14
#print axioms CrossLift.row5
#print axioms CrossLift.valueOne
#print axioms CrossLift.valueW
#print axioms CrossLift.quarticNoCubic
#print axioms CrossLift.secondMark
#print axioms CrossLift.factorF
#print axioms CrossLift.factorG
#print axioms CrossLift.response
#print axioms CrossLift.compatible
#print axioms CrossLift.integerRows
#print axioms CrossLift.integerValues
#print axioms CrossLift.liftPower
#print axioms CrossLift.signedWeight
#print axioms CrossLift.rejectWrongLift
#print axioms CrossLift.dyadicEq
#print axioms CrossLift.disjoint
