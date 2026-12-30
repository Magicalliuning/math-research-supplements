import Mathlib

namespace AnyTest

theorem lost (m e q b z h : ℝ) (he : 0 ≤ e) (hm : 0 ≤ m)
   (hh : 143/100*m ≤ h)
   (test : (max (h-e) 0)^2+b ≤ ((1/Real.sqrt 2)*m+q)^2+z) :
   b+9/10*m^2 ≤ 3*e^2+5*q^2+z := by
  have h0 : 0 ≤ h := by linarith
  have lower : 3/4*h^2 ≤ (max (h-e) 0)^2+3*e^2 := by
    by_cases t : 0 ≤ h-e
    · rw [max_eq_left t]
      nlinarith [sq_nonneg (h-4*e)]
    · rw [max_eq_right (le_of_not_ge t)]
      nlinarith
  have r : (1/Real.sqrt 2*m)^2 = m^2/2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have upper : (1/Real.sqrt 2*m+q)^2 ≤ 5/8*m^2+5*q^2 := by
    nlinarith [sq_nonneg ((1/Real.sqrt 2*m)-4*q)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h+143/100*m by linarith)]

theorem recover (L e q z B M x lam k y : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) (hL : 0 ≤ L)
    (h1 : (e+q)/2 ≤ L) (h2 : z ≤ 17*L)
    (h3 : B+9/10*M ≤ 3*e+5*q+z)
    (h5 : k-lam ≥ -(2/100))
    (h6 : x ≤ 3/2*L+11/10*M)
    (h7 : y ≥ L+(k-lam)*M-B/2) :
    x/150-15/32*B ≤ y := by
  have key : B+9/10*M ≤ 27*L := by linarith only [he,h1,h2,h3]
  nlinarith [mul_nonneg (sub_nonneg.mpr h5) hM]

#print axioms lost
#print axioms recover
end AnyTest
