import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace LowEndRank

theorem compress {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (B c : ι → F) (A u : F) (r : u + ∑ i ∈ s, c i = 0) :
    A*u + ∑ i ∈ s, B i*c i = ∑ i ∈ s, (B i-A)*c i := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination A * r

theorem basePivot {F : Type*} [Field F] (a z b u p r : F)
    (h : a*u+b*z+p*r=0) (ha : a ≠ 0) (hz : z=1) :
    u = -b/a+p*(-r/a) := by
  subst z
  rw [← mul_div_assoc, ← add_div,eq_div_iff ha]
  linear_combination h

theorem groupKernel {F : Type*} [Field F] (a b x y : F)
    (hb : b ≠ 0) (h : b*x=a*y) (hz : y=0) : x=0 := by
  apply (mul_left_cancel₀ hb)
  rw [h,hz, mul_zero,mul_zero]

theorem countLoss (m r w : ℕ) (hm : 2 ≤ m) (hr : m ≤ r)
    (hw : w ≤ m-1) (hu : m=r → w+2 ≤ r) : w+2 ≤ r := by
  by_cases he : m=r
  · exact hu he
  · omega

theorem zeroLoss (m r w : ℕ) (hm : 2 ≤ m) (hw : w+m ≤ r) :
    w+2 ≤ r := by omega

theorem oneTerm {F : Type*} [Field F] (a c r : F)
    (ha : a ≠ 1) (hc : c ≠ 0) (h : (a-1)*c+r=0) : r ≠ 0 := by
  intro he
  rw [he,add_zero] at h
  exact mul_ne_zero (sub_ne_zero.mpr ha) hc h

theorem secondRatio {F : Type*} [Field F] (A C x y : F)
    (ha : A ≠ 0) (hc : C ≠ 0) (hx : x ≠ 0)
    (h : (-A)*((-C)*y)=(1-A)*x*(-C)) :
    y / x = 1-1/A := by
  field_simp
  apply mul_left_cancel₀ hc
  linear_combination h

theorem thirdRatio {F : Type*} [Field F] (A C W x y : F)
    (ha : A ≠ 0) (hc : C ≠ 0) (hd : C-1 ≠ 0) (hx : x ≠ 0)
    (h : (-A)*((1-C)*y)=(W-A)*x*(-C)) :
    y / x = (1-W/A)/(1-1/C) := by
  have hh : 1-1/C=(C-1)/C := by field_simp
  rw [hh]
  field_simp
  linear_combination h

theorem cross {F : Type*} [Field F] (z R S : F) (a b : ℕ)
    (hr : z^a=R) (hs : z^b=S) : R^b - S^a = 0 := by
  rw [← hr,← hs,← pow_mul,← pow_mul,Nat.mul_comm,sub_self]

theorem separation (A C W b : ℝ)
    (ha : 1 < A) (hc : A < C) (hw : b+1 ≤ W) (hb : 0 < b) :
    (1-W/A)/(1-1/C) < 1-b/A := by
  have ha' : 0 < A := by linarith
  have hc' : 0 < C := by linarith
  have ht : 0 < 1-1/C := by
    rw [sub_pos, div_lt_one hc']
    linarith
  rw [div_lt_iff₀ ht]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hw hc'.le]

theorem powerGap (R S : ℝ) (a b : ℕ) (ha : 1 ≤ a)
    (hr : 0 ≤ R) (hs : 0 ≤ S) (ht : S ≤ 1)
    (hb : S < 1-(b:ℝ)*(1-R)) : 0 < R^b - S^a := by
  have hl : ∀ n : ℕ, 1-(n:ℝ)*(1-R) ≤ R^n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih hr,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1-R))]
  have hu : S^a ≤ S^1 := pow_le_pow_of_le_one hs ht ha
  rw [pow_one] at hu
  exact sub_pos.mpr (lt_of_le_of_lt hu (lt_of_lt_of_le hb (hl b)))

end LowEndRank
#print axioms LowEndRank.compress
#print axioms LowEndRank.basePivot
#print axioms LowEndRank.groupKernel
#print axioms LowEndRank.countLoss
#print axioms LowEndRank.zeroLoss
#print axioms LowEndRank.oneTerm
#print axioms LowEndRank.secondRatio
#print axioms LowEndRank.thirdRatio
#print axioms LowEndRank.cross
#print axioms LowEndRank.separation
#print axioms LowEndRank.powerGap
