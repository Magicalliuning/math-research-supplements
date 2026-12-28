import Mathlib

namespace JointPauli

theorem halfsum (a b : ℝ) :
    (a+b)^2/4 ≤ (3/10)*a^2+(3/2)*b^2 := by
  nlinarith [sq_nonneg (a-5*b)]

theorem sharing (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  linarith [sq_nonneg (x-y)]

theorem signed_tail (N e m d h r L value : ℝ)
   (he : 0 ≤ e) (hm : 0 ≤ m) (hd : 0 ≤ d) (hh : 0 ≤ h)
   (test : 4*(71/100)*(N/2-3*e/4+m/4+d/4-r/2) -
      2*(71/100)^2*((N-e)/2+(3*h/10+3*d)/2+2*L)
      +1906/1000*(e+m)+953/1000*d+153/1000*h ≤ value) :
   9159/10000*N+28/100*e+599/1000*m+15/100*d+1/1000*h+
       20164/10000*(m-L)-142/100*r ≤ value := by
  linarith only [he,hm,hd,hh,test]

theorem small_m (N e m d h r L value : ℝ)
   (hn : 0 ≤ N) (he : 0 ≤ e) (hm : 0 ≤ m) (hd : 0 ≤ d) (hh : 0 ≤ h)
   (angle : L ≤ m) (err : r^2 ≤ 3*(N-e)*m) (input : m ≤ 15/1000*N)
   (tail : 9159/10000*N+28/100*e+599/1000*m+15/100*d+1/1000*h+
       20164/10000*(m-L)-142/100*r ≤ value) :
   623/1000*N ≤ value := by
  have sq : r^2 ≤ 3*N*m := by nlinarith
  have key : 142/100*r ≤ 15/100*N+10082/1000*m := by
    rcases hn.eq_or_lt with eq|pos
    · have : r = 0 := by nlinarith
      linarith
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [sq, sq_nonneg (15/100*N-71/100*r)]
  linarith only [hn,he,hd,hh,angle,input,tail,key]

theorem margin (N val t : ℝ) (h : 623/1000*N ≤ val)
    (hn : 0 ≤ N) (ht : 384/1000 ≤ t) :
    7/1000*N ≤ val-(1-t)*N := by
  nlinarith

#print axioms halfsum
#print axioms sharing
#print axioms signed_tail
#print axioms small_m
#print axioms margin
end JointPauli
