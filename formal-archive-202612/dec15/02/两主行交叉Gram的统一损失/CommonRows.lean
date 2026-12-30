import Mathlib

namespace CommonRows

theorem mainYoung (e v f a l b q : ℝ) :
    e*(v+f) + a*f + (a+b)*(v+l)/2 + q*(v+l) ≤
    40*(e^2+a^2+b^2+q^2) + 4/100*(v^2+f^2+l^2) := by
  have h1 : (v+f)^2 ≤ 2*(v^2+f^2) := by nlinarith [sq_nonneg (v-f)]
  have h2 : (v+l)^2 ≤ 2*(v^2+l^2) := by nlinarith [sq_nonneg (v-l)]
  have h3 : (f+(v+l)/2)^2 ≤ 2*f^2+v^2+l^2 := by
    nlinarith [sq_nonneg (f-(v+l)/2)]
  linarith only [h1,h2,h3,sq_nonneg v,sq_nonneg f,sq_nonneg l,
     sq_nonneg (80*e-v-f),sq_nonneg (80*a-f-(v+l)/2),
     sq_nonneg (80*b-(v+l)/2),sq_nonneg (80*q-v-l)]

theorem otherYoung (u z x l v : ℝ) :
    u*z+x*l+l*(v+z) ≤ 6/100*u^2+5167/1000*z^2+
      8/100*x^2+4375/1000*l^2+1/4*v^2 := by
  linarith only [sq_nonneg (6*u-50*z),sq_nonneg (4*x-25*l),
     sq_nonneg (v-2*l),sq_nonneg (l-2*z),sq_nonneg z]

theorem cubicRange (s : ℝ) (lo : 519704/100000 < s)
   (hi : s < 519705/100000) :
   38483/100000 ≤ 2/s ∧ 2/s ≤ 38484/100000 ∧
   47652/100000 ≤ 2/(s-1) := by
  have sp : 0 < s := by linarith
  have sm : 0 < s-1 := by linarith
  rw [le_div_iff₀ sp,div_le_iff₀ sp,le_div_iff₀ sm]
  constructor
  · linarith
  constructor <;> linarith

theorem tError (t h v : ℝ) (ht : 38483/100000 ≤ t)
   (ht' : t ≤ 38484/100000) :
   |(t-38483/100000)*v*h/10| ≤ (v^2+h^2)/1000000 := by
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg (abs_nonneg v) (abs_nonneg h)),
    sq_nonneg (|v|-|h|),sq_abs v,sq_abs h]

#print axioms mainYoung
#print axioms otherYoung
#print axioms cubicRange
#print axioms tError
end CommonRows
