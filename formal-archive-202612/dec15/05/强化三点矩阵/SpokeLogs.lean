import Mathlib
namespace SpokeLogs

theorem diag (E M D f h : ℝ) :
    f*(M-h*D)-h*((M-D)-D*(E-1+f)) = (f-h)*M+h*D*E := by ring

theorem coeff (y s f c h : ℝ) :
    y*(s+c+f-h) - (s*y+c-h) = (y-1)*c+(f-h)*y+h := by ring

theorem diff (f s c h : ℝ) :
    (1+f)*(s+c+f-h)-(s+c+f-h+c*f)=f*(s+f-h) := by ring

theorem compare (X L a p u f : ℝ)
    (hx : 0 < X) (hc : L ≤ X) (hf : 0 ≤ f) (ha : 0 ≤ a) (hp : a ≤ p) (hu : 0 ≤ u) :
    L*a + u*(L/X)*(p-a) ≤ (L+f)*a+u*((L+f)/(X+f))*(p-a) := by
  have hf' : 0 < X+f := by positivity
  have h0 : L/X ≤ (L+f)/(X+f) := by
    rw [div_le_div_iff₀ hx hf']
    nlinarith only [mul_nonneg hf (sub_nonneg.mpr hc)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) ha)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 hu) (sub_nonneg.mpr hp))

theorem joint (U V a b h : ℝ) :
    (U*a+V*b)*(U+V-(1+h))-((U-1)+(V-1))*(U*a+V*b)
      =(1-h)*(U*a+V*b) := by ring

theorem readout (U V P W h a b p w : ℝ) :
    (P*p+h*W*w)*(U+V-(1+h))-(P-h*W)*(U*a+V*b)
      = (P-h*W)*(U*(p-a)+V*(p-b)-(1+h)*p)+h*W*(U+V-(1+h))*(p+w) := by ring

#print axioms diag
#print axioms coeff
#print axioms diff
#print axioms compare
#print axioms joint
#print axioms readout
end SpokeLogs
