import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic

namespace CABalance
open Finset

variable {K : Type*} [Field K]

-- If z+Lz=f and w+wL=e, the total e*z equals w*f.
theorem triangularDual {ι : Type*} [Fintype ι]
    (L : ι → ι → K) (z f w e : ι → K)
    (hz : ∀ i, z i + ∑ j, L i j * z j = f i)
    (hw : ∀ j, w j + ∑ i, w i * L i j = e j) :
    ∑ j, e j * z j = ∑ i, w i * f i := by
  simp_rw [← hw, ← hz, add_mul, mul_add, sum_mul, mul_sum, mul_assoc, sum_add_distrib]
  rw [sum_comm (f := fun j i => w i * (L i j * z j))]

theorem pascalBridge {p j k : ℕ} (h : k ≤ j) :
    p.choose k * (p-k).choose (j-k) = p.choose j * j.choose k :=
  (Nat.choose_mul h).symm

theorem normalizedBridge (a b c d p : K) (hp : p ≠ 0)
    (h : p*a*b=p*c*d) : a*b=c*d := by
  apply mul_left_cancel₀ hp
  simpa only [mul_assoc] using h

theorem lowerSource (x y v h X Y : K)
    (hY : Y = -y*v) (hX : X = -x*(Y+v+h)) :
    X+x*h= -x*(1-y)*v := by rw [hX,hY]; ring

theorem upperSource (x y v h X Y : K)
    (hY : Y = -y*v) (hX : X = -x*(Y+h)) :
    X+Y+x*h= -(1-x)*y*v := by rw [hX,hY]; ring

theorem upperEnd (x y : K) (hx : x = -1) (hy : y=1) : x+y=0 := by
  rw [hx,hy,neg_add_cancel]

theorem residueRoots (x : K) (s g : ℕ) (h : x^g*(x-1)^s=0) :
    x=0 ∨ x=1 := by
  by_cases hx : x=0
  · exact Or.inl hx
  by_cases hy : x=1
  · exact Or.inr hy
  exact False.elim ((mul_ne_zero (pow_ne_zero g hx)
    (pow_ne_zero s (sub_ne_zero.mpr hy))) h)

theorem oneMismatch (ω D E : K) (hw : ω ≠ 0) (hd : D ≠ 0)
    (he : E ≠ 0) : -(ω*D*E) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hw hd) he)

theorem productUnits {ι : Type*} [Fintype ι]
    (f : ι → K) (m : ι → ℕ) (h : ∀ i, f i ≠ 0) :
    ∏ i, (f i)^(m i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

theorem contentStep (d x y t : ℤ) (hx : d ∣ x) (hy : d ∣ y) :
    d ∣ x+y*t := dvd_add hx (dvd_mul_of_dvd_left hy t)

#print axioms triangularDual
#print axioms pascalBridge
#print axioms normalizedBridge
#print axioms lowerSource
#print axioms upperSource
#print axioms upperEnd
#print axioms residueRoots
#print axioms oneMismatch
#print axioms productUnits
#print axioms contentStep
end CABalance
