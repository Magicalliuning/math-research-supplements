import Mathlib

/-! Exact local algebra and bounds for A402459.  No asymptotic theorem is assumed here. -/
namespace A402459.MixedShort

theorem row_change {R : Type*} [CommRing R] (A B C D x y : R) :
    4*(A*x+B*y+C*x^2+D*(x*y)) =
    2*(B-A)*(y-x)+2*(A+B)*(y+x)+(C-D)*(y-x)^2+(C+D)*(y+x)^2
       - 2*C*(y-x)*(y+x) := by ring

theorem plus_minus {R : Type*} [CommRing R] (x y : R) :
    2*(x^2+x*y) = (y+x)^2-(y-x)*(y+x) ∧
    2*(x^2-x*y) = (y-x)^2-(y-x)*(y+x) := by constructor <;> ring

theorem origin_square {R : Type*} [CommRing R] [Nontrivial R]
    (X Y a b c f : R) (h : a*X+b*Y+c*X^2+f*Y^2=0)
    (hz : X*Y=0) (hu : IsUnit (a+c*X)) : X^2=0 := by
  apply hu.mul_right_inj.mp
  linear_combination X*h - (b+f*Y)*hz

theorem origin_cube {R : Type*} [CommRing R]
    (X Y a c f : R) (h : a*X+c*X^2+f*Y^2=0)
    (hz : X*Y=0) (hu : IsUnit f) : Y^3=0 := by
  apply hu.mul_right_inj.mp
  linear_combination Y*h - (a+c*X)*hz

theorem triple_profile (l u v a f w : ℝ)
    (hl : u+v=l) (he : u+a=2*v+f)
    (ha : 0≤a) (hb : a≤w) (hf : 0≤f) (hg : f≤w) :
    |u-2*l/3| ≤ w/3 := by
  rw [abs_le]
  constructor <;> linarith

theorem cube_exception (u l : ℕ) (h : l % 3 ≠ 0) :
    1 ≤ |3*(u:ℤ)-2*l| := by
  rcases le_total 0 (3*(u:ℤ)-2*l) with hp | hn
  · rw [abs_of_nonneg hp]; omega
  · rw [abs_of_nonpos hn]; omega

theorem optimal_weight (r u s : ℝ) (hr : 0 < r) :
    (u^2/r)-(u*s-r*s^2/4) = (2*u-r*s)^2/(4*r) := by
  field_simp
  ring

theorem three_centres (a b c : ℝ)
    (h : a+b+c=1) (h2 : a^2 + b^2 + c^2/2 ≤ 1/4) :
    a=1/4 ∧ b=1/4 ∧ c=1/2 := by
  have he : (a-1/4)^2 + (b-1/4)^2 + (c-1/2)^2/2 ≤ 0 := by linarith
  have ha : (a-1/4)^2 = 0 := by nlinarith [sq_nonneg (b-1/4),sq_nonneg (c-1/2)]
  have hb : (b-1/4)^2 = 0 := by nlinarith [sq_nonneg (a-1/4),sq_nonneg (c-1/2)]
  rw [sq_eq_zero_iff,sub_eq_zero] at ha hb
  exact ⟨ha,hb,by linarith⟩

theorem two_centres (a b : ℝ)
    (h : a+b=1) (h2 : a^2 + b^2/3 ≤ 1/4) : a=1/4 ∧ b=3/4 := by
  have ha : (a-1/4)^2 + (b-3/4)^2/3 ≤ 0 := by linarith
  have hb : (a-1/4)^2 = 0 := by nlinarith [sq_nonneg (b-3/4)]
  rw [sq_eq_zero_iff,sub_eq_zero] at hb
  exact ⟨hb,by linarith⟩

theorem one_side_width (W h q D k n b : ℝ)
    (hh : h<1) (hd : q ≤ D)
    (h1 : W+(1-h)*D ≤ k) (h2 : k ≤ q+b+n/2)
    (h3 : b+n/2+h*q ≤ W) : D=q := by
  by_contra hn
  have hp := mul_pos (sub_pos.mpr hh) (sub_pos.mpr (lt_of_le_of_ne hd (Ne.symm hn)))
  nlinarith

theorem two_side_width (W h q A B k k0 ul : ℝ)
    (hh : h<1) (hu : 0≤ul) (hd : 4*q+ul ≤ A+B)
    (h1 : W+(1-h)*(A+B)/4 ≤ k) (h2 : k ≤ q+k0)
    (h3 : h*q+k0 ≤ W) : A+B=4*q ∧ ul=0 := by
  have he : A+B ≤ 4*q := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hh) (sub_pos.mpr hn)
    nlinarith
  constructor <;> linarith

theorem quartic {R : Type*} [CommRing R] (X Y Q U a b c f : R)
    (h : 2*X*Y=Q) (hH : a*X+b*Y+c*X^2+f*Y^2=Q*U) :
    4*c*X^4+4*a*X^3-4*Q*U*X^2+2*b*Q*X+f*Q^2=0 := by
  linear_combination 4*X^2*hH - (2*b*X+f*(2*X*Y+Q))*h

theorem normal_basis_change {R : Type*} [CommRing R] (X Y Q U a b c f : R)
    (p r s t w : R) (h : a*X+b*Y+c*X^2+f*Y^2=Q*U) :
    f*(p+r*X+s*Y+t*X^2+w*Y^2) =
    (f*p+w*Q*U)+(f*r-w*a)*X+(f*s-w*b)*Y+(f*t-w*c)*X^2 := by
  linear_combination w*h

theorem gradient_test {K : Type*} [Field K] (a b c f U : K)
    (h : a ≠ 0 ∨ b ≠ 0) :
    (a+2*c*0-2*U*0 ≠ 0) ∨ (b+2*f*0-2*U*0 ≠ 0) := by simpa using h

theorem negative_column (i : ℤ) : i - 2*min i 0 = |i| := by
  rcases le_total 0 i with hp | hn
  · rw [abs_of_nonneg hp,min_eq_right hp]; omega
  · rw [abs_of_nonpos hn,min_eq_left hn]; omega

theorem norm_weight (l u vl vu w : ℝ) (hl : l/2+vl ≤ w)
    (hu : u/2+vu ≤ w) : (l+u)/4+(vl+vu)/2 ≤ w := by linarith

theorem residue_width (h r : ℝ) (a : ℤ) (hh : h<1)
    (hr : 1/2<r) (hr' : r<1) : ¬(0 ≤ r+a ∧ r+a ≤ h-1/2) := by
  intro hx
  rcases le_or_gt 0 a with ha|ha
  · have : (0:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  · have : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith

theorem quadratic_conflict (c f : ℚ) (hc : c ≠ 0) (h : c=f) : c ≠ -f := by
  intro he
  apply hc
  linarith

#print axioms row_change
#print axioms plus_minus
#print axioms origin_square
#print axioms origin_cube
#print axioms triple_profile
#print axioms cube_exception
#print axioms optimal_weight
#print axioms three_centres
#print axioms two_centres
#print axioms one_side_width
#print axioms two_side_width
#print axioms quartic
#print axioms normal_basis_change
#print axioms gradient_test
#print axioms negative_column
#print axioms norm_weight
#print axioms residue_width
#print axioms quadratic_conflict
end A402459.MixedShort
