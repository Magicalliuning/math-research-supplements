import Mathlib
namespace HubMerge

def L (U V h : ℝ) := U+V-(1+h)
def R1 (R U V h : ℝ) := R*(V-(1+h))+h*U

theorem attachment (U V R h : ℝ) :
    (V-1)*(R-h)-h*(R-U-V+1)=R1 R U V h ∧
    (R-1)*L U V h = R1 R U V h + R1 R V U h + (1+h)*(R-U-V+1) := by
  unfold L R1
  constructor <;> ring

def gap (U V R h x y : ℝ) :=
    (R*(1+x)*(1+y)-h) * (L U V h*(1-h+x+y)) -
    L (U*(1+x)) (V*(1+y)) h * ((R-h)*((1+x)*(1+y)-h))

theorem identity (U V R h x y : ℝ) :
    gap U V R h x y =
    ((1+x)*(1+y)-h)*(x*R1 R U V h+y*R1 R V U h) -
      h*x*y*(R-1)*L U V h := by
  unfold gap L R1
  ring

theorem slack (h x y a b z : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : h*z^2 ≤ a*b) :
    2*h*x*y*z ≤ a*x^2 + b*y^2 := by
  have h0 : h^2*z^2 ≤ a*b := le_trans
    (mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) (sq_nonneg z)) hab
  have p : 0 ≤ (a*x^2-b*y^2)^2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ 4*x^2*y^2 by positivity)
  have h2 : (2*h*x*y*z)^2 ≤ (a*x^2+b*y^2)^2 := by linarith only [p,h1]
  by_contra! hn
  have h3 : 0 ≤ a*x^2+b*y^2 := by positivity
  nlinarith only [h2, mul_neg_of_neg_of_pos (sub_neg.mpr hn)
    (show 0 < a*x^2+b*y^2 + 2*h*x*y*z by linarith)]

theorem residual (h x y a b z : ℝ) :
    let t := (1+x)*(1+y)-h
    let e := x*a+y*b
    2*(t*e-h*x*y*(a+b+(1+h)*z))-(1-h)*t*e =
      (1+h)*(a*x^2+b*y^2-2*h*x*y*z) +
      (1-h)*(1+h)*e + (1-h)*x*y*(a+b)+(1+h)*x*y*e := by
  dsimp
  ring

theorem grow (R U V h x y : ℝ) :
    R1 (R*(1+x)*(1+y)) (U*(1+x)) (V*(1+y)) h =
      (1+x)*R1 R U V h + R*(1+x)*y*(V*(2+y)-(1+h)) := by
  unfold R1
  ring

theorem pair (x y s t a b : ℝ) (hz : 0 ≤ a*x*s + b*y*t) :
    (x+s+x*s)*a + (y+t+y*t)*b ≤
    s*(1+x)*a + t*(1+y)*b + x*(1+s)*a + y*(1+t)*b := by linarith

theorem compare (d0 d1 d2 d3 w z1 z2 : ℝ)
    (hw : 0 < w) (hu : 0 < z1) (hv : 0 < z2)
    (h1 : z1 ≤ 2*w) (h2 : w ≤ z2)
    (h3 : 0 ≤ d0) (h4 : 0 ≤ d3) (h5 : 2*d3 ≤ d1+d2) :
    d3 / z2 ≤ (d0+d1+d2) / z1 := by
  rw [div_le_div_iff₀ hv hu]
  calc
    _ ≤ d3*(2*w) := mul_le_mul_of_nonneg_left h1 h4
    _ = (2*d3)*w := by ring
    _ ≤ _ := mul_le_mul (by linarith) h2 hw.le (by linarith)

#print axioms attachment
#print axioms identity
#print axioms slack
#print axioms residual
#print axioms grow
#print axioms pair
#print axioms compare
end HubMerge
