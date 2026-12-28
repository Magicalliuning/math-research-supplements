import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace ExtremeLength

theorem extract (a b c d : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hd : c ≤ d) (he : d ≤ 1) : a=1 ∧ b=1 ∧ c=1 ∧ d=1 := by
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem exactGap (n f R s q : ℝ) (hs : 0 < s) (hq : 0 < q)
    (h : q+R*s ≤ (n-f)*s) : R < n-f ∧ q ≤ (n-f-R)*s := by
  refine ⟨?_, by nlinarith⟩
  by_contra! he
  nlinarith [mul_le_mul_of_nonneg_right he hs.le]

theorem terminalGap (n f m l s R q : ℝ) (hs : 0 < s)
    (hh : (m-l)*s < 1) (hq : 1 ≤ q)
    (he : n-m+l-f ≤ R) (hr : q ≤ (n-f-R)*s) : False := by
  nlinarith [mul_le_mul_of_nonneg_right he hs.le]

theorem reciprocal (a : ℝ) (d : ℕ) (hd : (d:ℝ)*(1-a)=1)
    (ha : 0 < a) (hb : a < 1) : 2 ≤ d ∧ (d:ℝ)=1/(1-a) := by
  constructor
  · by_contra! he
    have hh : (d:ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hb.le)]
  · exact (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hb))).2 hd

theorem halfBound (n f m d : ℝ) (hn : 0 < n) (hf : 0 < f)
    (hm : 2*m ≤ n) (hd : 2 ≤ d) : n-f < d*(n-m) := by
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ n-m by linarith)]

theorem powerStep (c x d y r : ℝ) (h : x < c) (hd : 0 < d)
    (he : y ≤ r) : d*x+y < d*c+r := by
  nlinarith [mul_lt_mul_of_pos_left h hd]

theorem weightSum {ι : Type*} (s : Finset ι) (m x d : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hx : ∀ i ∈ s, x i ≤ d i) :
    ∑ i ∈ s, m i*x i ≤ ∑ i ∈ s, m i*d i := by
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (hm i hi)

theorem splitVariable {K : Type*} [Field K] (p x z t : K) (n a : ℤ)
    (hx : x ≠ 0) (ht : t ≠ 0) :
    p*(x/t)^a*(x/t)^(n-a)*z=p*(x/t)^n*z := by
  rw [mul_assoc p,← zpow_add₀ (div_ne_zero hx ht),show a+(n-a)=n by omega]

theorem twoFrequencies {K : Type*} [Field K] (x y a b r s : K)
    (h : x+y=r) (j : a*x+b*y=s) : (a-b)*x=s-b*r := by
  linear_combination j-b*h

def tailLength (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | y :: ys => x-y+tailLength y ys

def lastIndex (x : ℤ) : List ℤ → ℤ
  | [] => x
  | y :: ys => lastIndex y ys

theorem telescope (u : ℤ) (xs : List ℤ) :
    tailLength u xs = u-lastIndex u xs := by
  induction xs generalizing u with
  | nil => simp [tailLength,lastIndex]
  | cons y ys ih =>
    rw [tailLength,lastIndex,ih]
    ring

theorem terminalBlock (n u f i D : ℤ) (xs : List ℤ)
    (hu : i < u) (hd : n-i ≤ D) :
    tailLength u xs + lastIndex u xs - f = u-f ∧
    n-f < D+(tailLength u xs+lastIndex u xs-f) := by
  rw [telescope]
  omega

theorem chainCountercheck (N f : ℤ) (hf : 0 < f) (hl : f < N) :
    N < N+1 ∧ N+1 < 2*N ∧
    tailLength (N+1) [N] = 1 ∧
    tailLength (N+1) [N] + lastIndex (N+1) [N] - f = N+1-f ∧
    ¬ N < lastIndex (N+1) [N] ∧
    2*N-f < (2*N-N)+(N+1-f) ∧ 0 < N-f := by
  simp only [tailLength,lastIndex]
  omega

end ExtremeLength
#print axioms ExtremeLength.extract
#print axioms ExtremeLength.exactGap
#print axioms ExtremeLength.terminalGap
#print axioms ExtremeLength.reciprocal
#print axioms ExtremeLength.halfBound
#print axioms ExtremeLength.powerStep
#print axioms ExtremeLength.weightSum
#print axioms ExtremeLength.splitVariable
#print axioms ExtremeLength.twoFrequencies
#print axioms ExtremeLength.telescope
#print axioms ExtremeLength.terminalBlock
#print axioms ExtremeLength.chainCountercheck
