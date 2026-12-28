import GlobalF
import GlobalG
open scoped Real
namespace Wave.Mom
noncomputable section
variable {n : ℕ}

def baseGap (p : Par n) (q w T : ℝ) :=
  10/9*T^2-2*(1-T)^2 + 2*p.c*w*(1-T-p.c) -
  (n*p.m^4+6*p.m^2*(T-base p)+p.b*(T-base p)^2+4*p.y^4) -
  (q^4+(T-q^2)^2)
def Cert (p : Par n) (q w T : ℝ) : Prop :=
  0 < baseGap p q w T ∧ (4*p.m*p.a)^2*(T-base p)^3 < baseGap p q w T ^ 2

def polyGap (p : Par n) (q w z T : ℝ) :=
  baseGap p q w T - 4*p.m*p.a*((3*z*(T-base p)-z^3)/2)

theorem upper_root {b a t : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (he : a^2*t^3 < b^2) : a*t*√t < b := by
  have h : (a*t*√t)^2 < b^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ht]
    linarith only [he]
  by_contra! h'
  exact (not_le_of_gt h) ((sq_le_sq₀ hb.le (hb.le.trans h')).mpr h')

theorem tangent {t : ℝ} (ht : 0 ≤ t) {z : ℝ} (hz : 0 ≤ z) :
    (3*z*t-z^3)/2 ≤ t*√t := by
  have h : 0 ≤ (z-√t)^2*(z+2*√t) := by positivity
  have e : (z-√t)^2*(z+2*√t) = z^3-3*z*t+2*t*√t := by
    linear_combination (2*√t-3*z)*Real.sq_sqrt ht
  linarith only [h,e]

theorem cert_at {p : Par n} (g : Good p) {q w z T : ℝ} (hz : 0 ≤ z)
    (ht : base p ≤ T) (hc : Cert p q w T) : 0 < polyGap p q w z T := by
  have h := upper_root (sub_nonneg.mpr ht) hc.1 hc.2
  have a := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) g.mp) g.ap
  unfold polyGap
  linarith only [h,mul_le_mul_of_nonneg_left (tangent (sub_nonneg.mpr ht) hz) a]

theorem concave_gap {p : Par n} (g : Good p) {q w z l r t : ℝ}
    (h0 : l < r) (hl : l ≤ t) (hr : t ≤ r)
    (al : 0 < polyGap p q w z l) (ar : 0 < polyGap p q w z r) :
    0 < polyGap p q w z t := by
  have he : (r-l)*polyGap p q w z t = (r-t)*polyGap p q w z l + (t-l)*polyGap p q w z r +
      (t-l)*(r-t)*(r-l)*(17/9+p.b) := by
    unfold polyGap baseGap
    ring
  have pl := sub_nonneg.mpr hl
  have pr := sub_nonneg.mpr hr
  have pp := sub_pos.mpr h0
  have pb := g.bp
  apply pos_of_mul_pos_right _ pp.le
  rw [he]
  apply add_pos_of_pos_of_nonneg _ (by positivity)
  rcases hl.eq_or_lt with e|e
  · rw [← e,sub_self,zero_mul,add_zero]
    exact mul_pos pp al
  · exact add_pos_of_nonneg_of_pos (mul_nonneg pr al.le) (mul_pos (sub_pos.mpr e) ar)

structure Req (p : Par n) (T L : ℝ) : Prop where
  lo : base p ≤ T
  hi : T ≤ 1
  upper : ∀ q : ℝ, 1/2 ≤ q → L ≤ q →
    10/9*T^2-2*(1-T)^2+2*p.c*max (1-T-p.c) 0 ≤ high p T + (q^4+(T-q^2)^2)

theorem spectral_gap {p : Par n} (g : Good p) {q T L : ℝ} (h : Req p T L)
    (hq : 1/2 ≤ q) (l r w : ℝ) (h0 : l < r) (hl : l ≤ T) (hr : T ≤ r)
    (hb : base p ≤ l) (hw : w=0 ∨ w=1) (al : Cert p q w l) (ar : Cert p q w r) :
    q < L := by
  by_contra! hh
  let z := √(T-base p)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have a := cert_at g hz hb al
  have b := cert_at g hz (hb.trans h0.le) ar
  have hg := concave_gap g h0 hl hr a b
  have he : (3*z*(T-base p)-z^3)/2 = (T-base p)*z := by
    have hh' : z^2 = T-base p := Real.sq_sqrt (sub_nonneg.mpr h.lo)
    linear_combination -z/2 * hh'
  rw [polyGap,he,baseGap] at hg
  have hs : w*(1-T-p.c) ≤ max (1-T-p.c) 0 := by
    rcases hw with rfl|rfl
    · rw [zero_mul]; exact le_max_right _ _
    · rw [one_mul]; exact le_max_left _ _
  have hu := h.upper q hq hh
  unfold high cost at hu
  dsimp only [z] at hg
  linarith only [hg,hu,mul_le_mul_of_nonneg_left hs g.cp]

end
end Wave.Mom

#print axioms Wave.Mom.spectral_gap
