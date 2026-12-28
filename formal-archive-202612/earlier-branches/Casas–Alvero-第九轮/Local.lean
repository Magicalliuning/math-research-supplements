import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CADescent

theorem bezoutWeight (L d e f : ℕ) (h : f ≤ L*e) :
    L^d*f ≤ L^(d+1)*e := by
  rw [pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem dimensionStep (total fibre special r : ℤ)
    (h : fibre+1 ≤ total) (k : total-1 ≤ special)
    (b : special ≤ r-1) (c : r-1 ≤ fibre) :
    special=r-1 ∧ total=r ∧ fibre=r-1 := by omega

theorem prefixScaling (i h m : ℕ) (a : h<i) (b : m<i) :
    i-h+h-m=i-m ∧ 0<i-m := by omega

theorem earlyColumn (i s m : ℕ) (hi : 1≤i) (hl : i≤s) (hs : s<m) :
    s-i+(i-1)=s-1 ∧ 0<(m-1)-(s-1) ∧ (i<s → 0<s-i) := by omega

theorem lateColumn (i m s : ℕ) (hi : 1≤i) (hm : 1≤m) (hs : m<s)
    (hl : i<s) :
    (i<m → s-i+(i-1)-(m-1)=s-m ∧ 0<s-m) ∧
    (m≤i → s-i+(m-1)-(m-1)=s-i ∧ 0<s-i) := by omega

theorem schurBound (y R a b u v : ℚ) (hy : 0≤y)
    (ha : 0≤a) (hR : 0≤R) (h : u≤y*R*a) (k : v≤y*b) (hv : 0≤v) :
    u*v ≤ y^2*R*a*b := by
  have hu := mul_nonneg (mul_nonneg hy hR) ha
  calc
    _ ≤ y*R*a*v := mul_le_mul_of_nonneg_right h hv
    _ ≤ y*R*a*(y*b) := mul_le_mul_of_nonneg_left k hu
    _ = _ := by ring

theorem forcedRoot (a c u z : ℚ) (ha : a≠0) (hc : c≠0) (hu : u≠0)
    (h : a*c*(z/u)=0) : z=0 := by
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero ha hc))).resolve_right hu

theorem smaller (s n d k r j : ℕ) (hn : s+2 ≤ n) (hd : d≤s)
    (hr : 1≤r) (hb : r≤k) (hj : j≤k-r) :
    d<n ∧ 1+j≤k-r+1 ∧ 1+j<k+1 := by omega

#print axioms bezoutWeight
#print axioms dimensionStep
#print axioms prefixScaling
#print axioms earlyColumn
#print axioms lateColumn
#print axioms schurBound
#print axioms forcedRoot
#print axioms smaller
end CADescent
