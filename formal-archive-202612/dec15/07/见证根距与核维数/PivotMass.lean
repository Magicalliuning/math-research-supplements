import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

namespace PivotMass

open Matrix Polynomial

theorem pivotBound {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (M : Matrix ι ι K) (y c : ι → K) (h : y = ∑ i, c i • M i)
    (A : K → R) (ha : ∀ x y, A (x*y) = A x * A y)
    (hp : 0 < A M.det)
    (hm : ∀ i, A (M.updateRow i y).det ≤ A M.det) (i : ι) :
    A (c i) ≤ 1 := by
  specialize hm i
  rw [h, M.det_updateRow_sum, smul_eq_mul, ha] at hm
  exact le_of_mul_le_mul_right (hm.trans_eq (one_mul _).symm) hp

theorem weightedValue {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (M : Matrix ι ι K) (y c u : ι → K) (i : ι)
    (h : y = ∑ j, c j • M j)
    (hu : ∀ j, (M j) ⬝ᵥ u = if j = i then 1 else 0) :
    y ⬝ᵥ u = c i := by
  rw [h, sum_dotProduct]
  simp [smul_dotProduct,hu]

theorem translatedRoot {K : Type*} [Field K] (Q : K[X]) (t : K)
    (m : ℕ) (h : Q.eval t = 0)
    (hjet : ∀ i < m, 0 < i → (hasseDeriv i Q).eval t = 0) :
    (X - C t)^m ∣ Q := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro i hi
  change (taylor t Q).coeff i = 0
  by_cases h0 : i = 0
  · rw [h0, taylor_coeff_zero, h]
  rw [taylor_coeff, hjet i hi (Nat.pos_of_ne_zero h0)]

theorem positiveCount {a d v : ℚ} (hv : 0 < v) (hd : 0 ≤ d)
    (hs : d*v ≤ a) (ha : a = 0) : d = 0 := by
  by_contra h
  have hp := mul_pos (lt_of_le_of_ne hd (Ne.symm h)) hv
  linarith

theorem pivotToll (n f e b d m r : ℚ) (ht : m = b+(n-e)*d)
    (hb : f*d + r ≤ n*d-m) : r ≤ (e-f)*d-b := by linarith

theorem units (n f e b d m r : ℚ) (ht : m = b+(n-e)*d)
    (hb : f*d + r ≤ n*d-m) (hz : d = 0)
    (hc : 0 ≤ b) (hr : 0 ≤ r) : b = 0 ∧ r = 0 := by
  have hp := pivotToll n f e b d m r ht hb
  rw [hz,mul_zero] at hp
  constructor <;> linarith

theorem oneDirection (r g a m : ℚ) (hl : g ≤ r)
    (hu : r ≤ a-m) (h : a < m+g) : False := by linarith

end PivotMass
#print axioms PivotMass.pivotBound
#print axioms PivotMass.weightedValue
#print axioms PivotMass.translatedRoot
#print axioms PivotMass.positiveCount
#print axioms PivotMass.pivotToll
#print axioms PivotMass.units
#print axioms PivotMass.oneDirection
