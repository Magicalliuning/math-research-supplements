import Mathlib
namespace PairedPrice
noncomputable def L : ℝ := 459/1250

theorem slack (t : ℝ) (ht : 48/125 ≤ t) :
    (2-t-t^2)/4 ≤ (1-1/10000)*L := by
  unfold L
  nlinarith

theorem base (t u : ℝ) (ht : 48/125 ≤ t) (hu : t ≤ 77/200) (h : 0 ≤ u) :
    0 < (2-2*t)*(2-2*t-3*L-2*L*u) + 4*t*(2-2*t-L)*u^2 := by
  unfold L
  have ha : 157/1000 ≤ (2-2*t)*(2-2*t-3*(459/1250)) := by
    nlinarith only [mul_nonneg (show 0 ≤ 77/200-t by linarith)
      (show 0 ≤ 77/200-t by linarith), hu]
  have hb : (2-2*t)*2*(459/1250) ≤ 905/1000 := by linarith
  have hc : 132/100 ≤ 4*t*(2-2*t-459/1250) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu),ht,hu]
  nlinarith only [ha, mul_le_mul_of_nonneg_right hb h,
    mul_le_mul_of_nonneg_right hc (sq_nonneg u), sq_nonneg (528*u-181)]

theorem slope (t u : ℝ) (ht : 48/125 ≤ t) (hu : t ≤ 77/200)
    (hm : u ≤ 1) :
    0 < (2-2*t)*(1-L-L*u)+(2-2*t-3*L-2*L*u)+4*t*u^2 := by
  unfold L
  have hp : 0 ≤ (2-2*t)*(459/1250)*(1-u) :=
    mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (by linarith)
  nlinarith only [hp,hu,mul_le_mul_of_nonneg_right ht (sq_nonneg u),
     sq_nonneg (4*u-1)]

theorem support (t v u : ℝ) (ht : 48/125 ≤ t) (hu : t ≤ 77/200)
    (hv : 2 ≤ v) (h : 0 ≤ u) (hm : u ≤ 1) :
    L*v*(v-2*t)*(1+u) < (v-2*t-L)*(v-2*t+4*t*u^2) := by
  have hq : 0 ≤ 1-L-L*u := by unfold L; linarith
  linarith only [base t u ht hu h,
    mul_nonneg (sub_nonneg.mpr hv) (slope t u ht hu hm).le,
    mul_nonneg (sq_nonneg (v-2)) hq]

theorem readout (a b g : ℝ) (hk : a*b < g) (hg : 0 < g)
    (hz : 0 < a^2+b^2) :
    a*b/g+(a^2+b^2)/((a^2+b^2)*g/(g-a*b))=1 := by
  have hd : g-a*b ≠ 0 := by linarith
  have he : a^2+b^2 ≠ 0 := ne_of_gt hz
  field_simp
  ring

theorem projection {R : Type*} [Ring R] (p q : R)
    (hp : p*p=p) (hq : q*q=q) :
    (p+q-1)*(p+q-1)*p=p*q*p ∧
    (p+q-1)*(p-q)=-(p-q)*(p+q-1) := by
  constructor
  · simp only [sub_mul,add_mul,mul_sub,mul_add,one_mul,mul_one,
      hp,hq]
    simp only [mul_assoc,hp]
    noncomm_ring
  · rw [neg_mul]
    simp only [sub_mul,add_mul,mul_sub,mul_add,one_mul,mul_one,hp,hq]
    noncomm_ring

#print axioms slack
#print axioms base
#print axioms slope
#print axioms support
#print axioms readout
#print axioms projection
end PairedPrice
