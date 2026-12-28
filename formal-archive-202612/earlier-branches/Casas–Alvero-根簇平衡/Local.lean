import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.CharP.Basic

namespace CATree

theorem cubic (R : Type) [CommRing R] [CharP R 3] (x : R) :
    -x - (-(x*(x*(x-1))+x^2*(x-1))) - x^2 + x = -x^3 := by
  have h : (3 : R) = 0 := by exact_mod_cast (CharP.cast_eq_zero R 3)
  calc
    _ = -x^3 + 3*(x^3-x^2) := by ring
    _ = _ := by rw [h]; ring

theorem droppedTerm (R : Type) [CommRing R] [CharP R 3] (x : R) :
    -x - (-(x*(-x)+x^2*(-1))) - x^2 + x = 0 := by
  have h : (3 : R) = 0 := by exact_mod_cast (CharP.cast_eq_zero R 3)
  calc
    _ = -3*x^2 := by ring
    _ = _ := by rw [h]; ring

theorem mixed (R : Type) [CommRing R] [CharP R 3] (a b : R) :
    -(2*a^3*b^3-a^6) = a^3*(a+b)^3 := by
  have h : (3 : R) = 0 := by exact_mod_cast (CharP.cast_eq_zero R 3)
  calc
    _ = a^3*(a+b)^3 - 3*(a^3*b^3+a^4*b^2+a^5*b) := by ring
    _ = _ := by rw [h]; ring

theorem translate (R : Type) [CommRing R] (b c e y : R)
    (h4 : e = y - c + 1 - 2) (h1 : b - 1 - y + c + 1 + 1 = 0) :
    b = e := by
  rw [← sub_eq_zero, h4]
  calc
    _ = b - 1 - y + c + 1 + 1 := by ring
    _ = 0 := h1

theorem firstDepth (t : ℚ) (h : t < 9/14) : 1+3*t < 2+2/7+t := by linarith
theorem smallIndex (t : ℚ) (h : t < 3/4) : 1+3*t < 3+t/3 := by linarith
theorem nearIndex (t : ℚ) (h : t < 3/4) : 1+3*t < 2+4/7+t := by linarith
theorem dividedRow : (1 : ℚ) + 4/7 < 3*(9/14) := by norm_num
theorem belowMixed (n d : ℕ) (hn : 9 ≤ n) (hd : d+3=9*n) :
    2*d+21 < 21*n := by omega

theorem impossibleA (n d k : ℕ) (hn : n%9=0) (hd : d+3=9*n)
    (hk : 7*k = 2*d+21) : k%9=6 := by omega

theorem impossibleB (n d k : ℕ) (hn : n%9=0) (hd : d+3=9*n)
    (hk : 7*k = 4*d) : k%9=6 := by omega

theorem singleExponent (n k e : ℕ) (hn : n%9=0) (he : e%3=1)
    (hk : k = 3*n+3*e) : k%9=3 := by omega

theorem collision (n d e f x y : ℕ)
    (hd : d+3=9*n) (hx : x=2*e+1) (hy : y=2*f+1)
    (h : 7*(3*n+3*e+3*f)=4*d) : 7*(x+y)=10*n+6 := by omega

theorem forbidden (n x y : ℕ) (hn' : n%9=0)
    (hx : x=3 ∨ x%9=0) (hy : y=3 ∨ y%9=0)
    (h : 7*(x+y)=10*n+6) : False := by omega

theorem inversion (F : Type) [Field F] (y z : F) (hy : y ≠ 0) (hz : z ≠ 0) :
    (y⁻¹-1)/(z⁻¹-1) = z/y*((y-1)/(z-1)) := by
  by_cases h : z = 1
  · simp [h]
  · have hz1 : z-1 ≠ 0 := sub_ne_zero.mpr h
    have hz2 : z⁻¹-1 ≠ 0 := sub_ne_zero.mpr (by simpa using h)
    field_simp
    ring

end CATree

#print axioms CATree.cubic
#print axioms CATree.droppedTerm
#print axioms CATree.mixed
#print axioms CATree.translate
#print axioms CATree.firstDepth
#print axioms CATree.smallIndex
#print axioms CATree.nearIndex
#print axioms CATree.dividedRow
#print axioms CATree.belowMixed
#print axioms CATree.impossibleA
#print axioms CATree.impossibleB
#print axioms CATree.singleExponent
#print axioms CATree.collision
#print axioms CATree.forbidden
#print axioms CATree.inversion
