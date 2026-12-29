import sharpen.Joint

/-! End-row arithmetic and interpolation. The signed comparison and coefficient
extraction are external inputs documented in README.md. -/
noncomputable section
namespace Clone2.Signed
open scoped RealInnerProductSpace

def target : ℝ := 574889663993 / 10^12
def prior : ℝ := 57488966429732551 / 10^17
def eta : ℝ := 10229/10000

structure Row where
  d0 : ℝ
  d1 : ℝ
  r00 : ℝ
  r01 : ℝ
  r03 : ℝ
  r11 : ℝ
  r12 : ℝ

def bottom : Row :=
  ⟨459911723165781,459911721930097,4097379,13173078,2540384,3920491,5099827⟩
def top : Row :=
  ⟨459911723162738,459911721930878,4089626,13145469,2524786,3920595,5095513⟩

def budget (v : Row) (a b : ℝ) :=
  ((v.d0+v.r00)*a + (v.d1+v.r11)*b + v.r01*(eta*a+b/eta)/4 +
     v.r03*a/4 + v.r12*b/2)/10^14

def capA (v : Row) := (v.d0+v.r00+(eta*v.r01+v.r03)/4)/10^14 - 741/10^12
def capB (v : Row) := (v.d1+v.r11+v.r01/(4*eta)+v.r12/2)/10^14 - 4272/10^12

theorem grouping (v : Row) (a b : ℝ) :
    budget v a b - (741*a+4272*b)/10^12 = capA v * a + capB v * b := by
  unfold budget capA capB eta
  ring

theorem corner : capA bottom < 8*target ∧ capB bottom < 8*target ∧
    capA top < 8*prior ∧ capB top < 8*prior := by
  norm_num [capA,capB,bottom,top,eta,target,prior]

theorem upper_row {v : Row} {a b z d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1/2)
    (hd : 741*a ≤ d) (he : 4272*b ≤ e)
    (hA : capA v < 8*z) (hB : capB v < 8*z) :
    budget v a b - (d+e)/10^12 < 4*z := by
  have hg := grouping v a b
  have hh := congrArg (fun t : ℝ => 8*z*t) ht
  have h0 : 0 < a ∨ 0 < b := by by_cases h : 0 < a <;> simp [h]; linarith
  rcases h0 with h|h
  · linarith only [hg,hh,hd,he,mul_lt_mul_of_pos_right hA h,mul_le_mul_of_nonneg_right hB.le hb]
  · linarith only [hg,hh,hd,he,mul_lt_mul_of_pos_right hB h,mul_le_mul_of_nonneg_right hA.le ha]

theorem interpolate {x y z : ℝ} (h1 : x < 4*target) (h2 : y < 4*prior)
    (hz : z < 4*prior)
    (hc : 4*target ≤ z → (prior-target)*z ≤ (prior-z/4)*x+(z/4-target)*y) :
    z < 4*target := by
  by_contra! h
  linarith only [hc h, mul_lt_mul_of_pos_left h1 (show 0 < prior-z/4 by linarith),
    mul_le_mul_of_nonneg_left h2.le (show 0 ≤ z/4-target by linarith)]

theorem signed_cut {a b z d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1/2)
    (hd : 741*a ≤ d) (he : 4272*b ≤ e) (hz : z < 4*prior)
    (hc : 4*target ≤ z → (prior-target)*z ≤
      (prior-z/4)*(budget bottom a b - (d+e)/10^12) +
      (z/4-target)*(budget top a b - (d+e)/10^12)) :
    z/4 < 574889663993/10^12 := by
  have hu := interpolate (upper_row ha hb ht hd he corner.1 corner.2.1)
    (upper_row ha hb ht hd he corner.2.2.1 corner.2.2.2) hz hc
  unfold target at hu
  linarith

/-- A termwise certificate for affine signed coefficient tables.
The residual after removing a fixed signed portion is bounded at the two ends. -/
theorem term {v a b t c w : ℝ} (h1 : |v| ≤ w) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : |a-c| = |a|-|c|) (hb : |b-c| = |b|-|c|) :
    ((1-t)*a+t*b)*v ≤ ((1-t)*|a|+t*|b|)*w - (|c| *w-c*v) := by
  have h (x : ℝ) : x*v ≤ |x| *w :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  have h₂ := h (a-c)
  have h₃ := h (b-c)
  rw [ha] at h₂
  rw [hb] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₃ ht]

theorem tangent {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 4*u^2 ≤ a*b) :
    |u| ≤ (eta*a+b/eta)/4 := by
  have hh : 0 ≤ eta*a+b/eta := by unfold eta; positivity
  have h : (eta*a+b/eta)^2 ≥ 16*|u|^2 := by
    rw [sq_abs]
    unfold eta
    linarith only [hu,sq_nonneg ((10229/10000:ℝ)*a-b/(10229/10000))]
  nlinarith

end Clone2.Signed
