import Mathlib
namespace BalancedSector

-- We keep all source quantities in homogeneous Hilbert--Schmidt units.
theorem coding (s d t c k h g v : ℝ) (ht : s*t=2)
    (hd : 2*d=s-1-t) :
    s*(2*c+k+h)-4*(c+g)-2*d*(2*c+k-v) =
    (1-t)*(k-2*c)+2*d*v+s*(h-2*t*g+t^2*k) := by
  linear_combination (2*g-t*k)*ht - (2*c+k)*hd

theorem contrast (c k v w f u p : ℝ)
    (hs : u=2*c+k-v-2*(2*c-v+f-p))
    (hp : p ≤ 2*(v-w)) :
    u-5*v+4*w+2*f ≤ k-2*c := by linarith

theorem outside (s d t v w : ℝ) (hd : 2*d=s-1-t) :
    (s-2)*w + (2*d-5*(1-t))*(v-w) = 2*d*v+(1-t)*(-5*v+4*w) := by
  linear_combination -w*hd

theorem crude (s d z b r h w f : ℝ) (hs : 519/100 ≤ s)
    (hd : 19/10 ≤ d) (hD : d ≤ 191/100)
    (hz : 0 ≤ z) (hZ : z ≤ 1/2) (hb : 0 ≤ b) (hr : r^2 ≤ z*b)
    (hw : z-r+b/4 ≤ w) (hf : 0 ≤ f) :
    0 ≤ (d+1-2/s)*b + (s-2)*w + 2*(1-2/s)*f + s*(h-2/s)^2
       - d*(h^2*z+2*h*r) := by
  have hs0 : 0 < s := by linarith
  have hi : 0 ≤ 1/s := by positivity
  have hI : 1/s ≤ 1/5 := by rw [div_le_div_iff₀ hs0 (by norm_num : (0:ℝ)<5)]; linarith
  have hi2 : 2/s ≤ 2/5 := by rw [div_le_div_iff₀ hs0 (by norm_num : (0:ℝ)<5)]; linarith
  have hc : 2*r ≤ z+b := by nlinarith [sq_nonneg (z-b)]
  have ha : 0 ≤ z-r+b/4 := by nlinarith [sq_nonneg (z-b/4)]
  have hid : s*(h-2/s)^2 = s*h^2-4*h+4/s := by field_simp; ring
  have hm : 0 ≤ (s-d*z)*h^2 - 2*(2+d*r)*h + (2+d*r)^2/(s-d*z) := by
    have hu : 0 < s-d*z := by nlinarith
    field_simp
    nlinarith [sq_nonneg ((s-d*z)*h-(2+d*r))]
  have hu : 423/100 ≤ s-d*z := by nlinarith only [hz,hZ,hD,hd,hs]
  have hp : (2+d*r)^2/(s-d*z) - 4/s ≤
      (2/5)*z+(1/2)*b+(19/20)*(z+b) := by
    have hq : (2+d*r)^2/(s-d*z) - 4/s =
        (4*d*(1/s)*z+4*d*r+d^2*r^2)/(s-d*z) := by
      have h0 : 0 < s-d*z := by linarith
      field_simp
      ring
    rw [hq, div_le_iff₀ (by linarith : 0 < s-d*z)]
    have hb1 : 4*d*(1/s) ≤ 8/5 := by nlinarith
    have hb2 : d^2 ≤ 4 := by nlinarith
    have hb3 : 4*d*r ≤ 4*(z+b) := by nlinarith only [hc,hz,hb,hd,hD]
    have hb4 : r^2 ≤ b/2 := by nlinarith only [hr,hZ,hb]
    linarith only [hz,hb,hb3,hb4,mul_le_mul_of_nonneg_right hb1 hz, mul_le_mul_of_nonneg_right hb2 (sq_nonneg r),
      mul_le_mul_of_nonneg_right hu hz, mul_le_mul_of_nonneg_right hu hb]
  have hw1 : 3*(z-r+b/4) ≤ (s-2)*w := by
    nlinarith only [ha,hw,hs,mul_nonneg ha (show 0 ≤ s-5 by linarith)]
  have hh : 5/2*b ≤ (d+1-2/s)*b := by
    have he : 5/2 ≤ d+1-2/s := by linarith
    exact mul_le_mul_of_nonneg_right he hb
  have hff : 0 ≤ 2*(1-2/s)*f := by
    exact mul_nonneg (by linarith) hf
  linarith only [hz,hb,hp,hm,hid,hh,hff,hw1,hc]

theorem refine (s z b r w f g : ℝ) (hs : 2 < s) (hg : 0 ≤ g)
    (hz : z ≤ 1)
    (hw : w=z-r+b/4+g)
    (he : ((w+f)/2-z+r/2)^2 ≤ (1-z)*g) :
    s*z+(s/4-1/s-(1-2/s))*b-(s-2)*r-4/s ≤
      (s-2)*w+2*(1-2/s)*f := by
  have hs0 : 0 < s := by linarith
  have hp : 0 ≤ ((s-2)^2*g + 4*(s-2)*((w+f)/2-z+r/2) + 4*(1-z)) := by
    let l := (w+f)/2-z+r/2
    have hk : 0 ≤ (s-2)^2*g+4*(1-z) := by
      exact add_nonneg (mul_nonneg (sq_nonneg _) hg) (by linarith)
    have hq : (4*(s-2)*l)^2 ≤ ((s-2)^2*g+4*(1-z))^2 := by
      dsimp [l]
      nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (4*(s-2))),
        sq_nonneg ((s-2)^2*g-4*(1-z))]
    change 0 ≤ (s-2)^2*g+4*(s-2)*l+4*(1-z)
    nlinarith only [hk,hq]
  have hq := div_nonneg hp hs0.le
  have h1 : (s-2)*w+2*(1-2/s)*f -
      (s*z+(s/4-1/s-(1-2/s))*b-(s-2)*r-4/s) =
      ((s-2)^2*g+4*(s-2)*((w+f)/2-z+r/2)+4*(1-z))/s := by
    rw [hw]
    field_simp
    ring
  linarith

theorem det (s d z : ℝ) (hs : 2 < s) (hd : 2*s*d=s^2-s-2) :
    let a := d+s/4-1/s
    let b := s-d*z
    (a*b-d^2*z)*(s*z*b-4)-z*((s-2)*b/2+2*d)^2 =
      b*(1-z)*(d*(s^2-4)*z-4*a) := by
  dsimp
  have hp : 0 < s := by linarith
  field_simp
  linear_combination (-16*(s-d*z)*z*(s-2+s*d*z))*hd

theorem price (a s d z : ℝ) (hs : 5 < s) (hS : s ≤ 26/5)
    (hd : 19/10 ≤ d) (hD : d ≤ 191/100)
    (ha : a=d+s/4-1/s) (hz : 1/2 ≤ z) (hZ : z ≤ 1) :
    0 < s-d*z ∧ 0 < a*(s-d*z)-d^2*z ∧ 0 < d*(s^2-4)*z-4*a := by
  have hi : 1/s ≤ 1/5 := by rw [div_le_div_iff₀ (by linarith : 0<s) (by norm_num : (0:ℝ)<5)]; linarith
  have hi0 : 0 < 1/s := by exact one_div_pos.mpr (by linarith)
  have ha1 : 29/10 ≤ a := by linarith
  have ha2 : a ≤ 33/10 := by linarith
  have hb : 3 ≤ s-d*z := by nlinarith only [hd,hD,hz,hZ,hs]
  have hc : d^2*z ≤ 4 := by nlinarith only [hd,hD,hZ,mul_le_mul_of_nonneg_left hZ (sq_nonneg d)]
  have hf : 20 ≤ s^2-4 := by nlinarith only [hs]
  have hx : 19/20 ≤ d*z := by nlinarith only [hd,hz]
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith only [ha1,hb,hc]
  · nlinarith only [ha2,hf,hx]

theorem quadratic (x y z b r c : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hr : r^2 ≤ z*b) (ht : z*c^2 ≤ x*y) (hb : 0 ≤ b) :
    0 ≤ x*b+y-2*c*r := by
  have ht1 : (2*c*r)^2 ≤ (x*b+y)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg c),
      mul_le_mul_of_nonneg_right ht hb, sq_nonneg (x*b-y)]
  nlinarith only [ht1, add_nonneg (mul_nonneg hx.le hb) hy]

theorem optimize (s d z b r h a : ℝ) (hs : 0 < s) :
    let p := s-d*z
    p*((s*z + a*b - (s-2)*r-4/s) + s*(h-2/s)^2 - d*(h^2*z+2*h*r)) =
       ((a*p-d^2*z)*b+(s*z*p-4)-2*((s-2)*p/2+2*d)*r) +
       (p*h-(2+d*r))^2 + d^2*(z*b-r^2) := by
  dsimp
  field_simp
  ring

theorem sector (s d z b r h w f : ℝ) (hs : 519/100 ≤ s) (hS : s ≤ 26/5)
    (hd : 19/10 ≤ d) (hD : d ≤ 191/100) (hrule : 2*s*d=s^2-s-2)
    (hz : 0 ≤ z) (hZ : z ≤ 1) (hb : 0 ≤ b) (hr : r^2 ≤ z*b)
    (hw : z-r+b/4 ≤ w) (hf : 0 ≤ f)
    (he : ((w+f)/2-z+r/2)^2 ≤ (1-z)*(w-(z-r+b/4))) :
    0 ≤ (d+1-2/s)*b + (s-2)*w + 2*(1-2/s)*f + s*(h-2/s)^2
       - d*(h^2*z+2*h*r) := by
  rcases le_total z (1/2) with hl | hl
  · exact crude s d z b r h w f hs hd hD hz hl hb hr hw hf
  let a := d+s/4-1/s
  let p := s-d*z
  have hs0 : 5 < s := by linarith only [hs]
  have hp0 : 2 < s := by linarith only [hs]
  obtain ⟨hp,hx,hu⟩ := price a s d z hs0 hS hd hD rfl hl hZ
  have hd0 : 0 ≤ p*(1-z)*(d*(s^2-4)*z-4*a) :=
    mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hZ)) hu.le
  have hm : z*((s-2)*p/2+2*d)^2 ≤ (a*p-d^2*z)*(s*z*p-4) := by
    apply sub_nonneg.mp
    exact le_trans hd0 (det s d z hp0 hrule).symm.le
  have hy : 0 ≤ s*z*p-4 := by
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hz (sq_nonneg _)).trans hm) hx
  have hq := quadratic _ _ _ _ _ _ hx hy hr hm hb
  have hh := optimize s d z b r h a (by linarith only [hs])
  have hv : 0 ≤ s*z + a*b - (s-2)*r-4/s + s*(h-2/s)^2 - d*(h^2*z+2*h*r) := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [hh]
    exact add_nonneg (add_nonneg hq (sq_nonneg _)) (mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hr))
  have hu1 := refine s z b r w f _ hp0 (sub_nonneg.mpr hw) hZ (by ring) he
  dsimp [a] at hv
  linarith only [hv,hu1]

#print axioms sector
#print axioms price
#print axioms quadratic
#print axioms optimize
#print axioms coding
#print axioms contrast
#print axioms outside
#print axioms crude
#print axioms refine
#print axioms det
end BalancedSector
