import Mathlib

namespace TripleProbe

theorem triangle (r s t h : ℝ) :
    let D := fun x : ℝ => (1+x)*(1+h*x)
    let N := fun x y : ℝ => (x-y)^2+(1-h)*x*y
    N r t * D s - N r s * D t - N s t * D r =
    (s-r)*(t-s)*((1+h)*(1+h*r*t+r+t)) -
    (1-h)*(s^2+h*(r*t)^2+(1+h)*r*s*t) := by
  dsimp
  ring

theorem pair (r s h : ℝ) :
    let D := fun x : ℝ => (1+x)*(1+h*x)
    D r * D s - (D r - 1)*(D s - 1) -
      (D r - h*r^2)*(D s - h*s^2) + (1+h)*r*s =
    h*((r-s)^2+(1-h)*r*s) := by
  dsimp
  ring

theorem two (h r m : ℝ) :
    let D := (1+r)*(1+h*r)
    (D - m*(1+h*r^2+2*h*r)) + (1-h)*m*h*r*(1+r)
    = (1-m)*D+(1-h)*m*(D-1) := by
  dsimp
  ring

theorem gluing (q m a b z x y r s U V W D : ℝ)
    (hz : m-a-b=q*z) :
    let det := fun A B C H : ℝ => A*H - B*C
    let P := (1-m)*x+m*r
    let T := (1-m)*y+m*s
    let I := (1-a-b)*x+(a+b)*r
    let J := (1-a-b)*y+(a+b)*s
    let L := (1-a-b)+a*U+b*V
    let N := (1-a-b)+a*W+b*D
    q*det L N P T - det I J P T =
       q*(N*((1-m)*(y-x)+m*(s-r)) -
         T*(a*(W-U)+b*(D-V)) - z*det x y r s) := by
  dsimp
  linear_combination (y*r-x*s)*hz

theorem scaled (h X Y C al be m z : ℝ) :
    let A := 1+X
    let B := 1+Y
    let l := X+Y+(1-h)
    let D := al*B+be*A
    let R := A*B*C-h*D
    let K := m*R-z*C*(A*B-h)
    let U := C*(A*B-h)-m*h*l
    (R*C-h*z*l*C-K = (C-m)*R+z*C*(X+1-h)*(Y+1-h)) ∧
    (l*K-D*U=C*(((m-z)*A*B+h*z)*l-(A*B-h)*D)) := by
  dsimp
  constructor <;> ring

theorem separation (h X Y g k z : ℝ) :
    let A := 1+X
    let B := 1+Y
    let D := (g+h*z)*B+(k+h*z)*A
    let m := g+k+(1+h)*z
    ((m-z)*A*B+h*z)*(X+Y+1-h)-(A*B-h)*D =
      g*X^2*B+k*Y^2*A-2*h*z*X*Y+(1-h)*(g*X+k*Y+(m-z)*X*Y) := by
  dsimp
  ring

theorem directed (h X Y M g k z : ℝ) :
    let A := 1+X
    let B := 1+Y
    let m := g+k+(1+h)*z
    let al := g+h*z
    let be := k+h*z
    let J := al*B*X-be*A*Y
    let l := 1-h*M
    let K := (m-z)*A*B+h*z-M*h*(al*B+be*A)
    let U := A*B-h-M*h*(X+Y+1-h)
    al*B*U-(Y+1-h)*K =
      h*((1-M)*J-(k*Y^2*A-h*z*X*Y))+
      (1-h)*(h*z*(X-Y)-h*l*z*A-k*A*(l+2*Y+Y^2)) := by
  dsimp
  ring

theorem budget (h X Y C M al be z m : ℝ)
    (hm : m-al-be=(1-h)*z) :
    let A := 1+X
    let B := 1+Y
    (1-M)*(A*B*C-h*(al*B+be*A))+z*(X+1-h)*(Y+1-h) =
      (1-M)*(C-h*m+h*(1-h)*z)*A*B+
      h*(1-M)*(al*X*B+be*Y*A)+z*(X+1-h)*(Y+1-h) := by
  dsimp
  linear_combination (1-M)*h*(1+X)*(1+Y)*hm

theorem gram (g k h z X Y : ℝ) :
    let al := g+h*z
    let be := k+h*z
    let m := g+k+(1+h)*z
    m*(g*X^2+k*Y^2-2*h*z*X*Y) - (al*X-be*Y)^2 =
      (g*k-h*z^2)*(X+Y)^2+(1-h)*z*(al*X^2+be*Y^2) := by
  dsimp
  ring

theorem baseline (d U V G K R : ℝ) :
    (d*V+R)*(G+K)-(d*U-K)*(d*U+G) =
      d*((V-U)*G+(V+U)*K)+(G+R)*(K+R)-R^2-d^2*U^2 := by ring

theorem cross (h g k z X Y : ℝ) :
    let A := 1+X
    let B := 1+Y
    let al := g+h*z
    let be := k+h*z
    let G := g*X^2*B-h*z*X*Y
    let K := k*Y^2*A-h*z*X*Y
    be*Y*A*G+al*X*B*K =
      X*Y*((g*k-h^2*z^2)*(X*B+Y*A) + be*g*X^2*B + al*k*Y^2*A) := by
  dsimp
  ring

theorem last (h g k z : ℝ) (hh : 0<h) (hq : h<1)
    (hg : 0≤g) (hz : 0≤z)
    (hm : g+k+(1+h)*z≤1) (hp : h*z^2≤g*k) :
    2*(g+h*z)*z ≤ g/h+h*z^2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hh]
  have hb : k + 2*h*z ≤ 1 := by nlinarith
  have hc := mul_le_mul_of_nonneg_left hb hg
  have hd : h^2*z^2 ≤ h*z^2 := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg z)
  linarith

theorem main_loss (q h l z X Y A B g p t : ℝ)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hx : 0 ≤ X)
    (hy : p * (g*X*B) ≥ h*z*Y)
    (hslack : (1-2*p-t)*g*X^2*B ≥ l*z*X*A*B) :
    q*l*z^2*X^2*A*B+q*z*X*t*(g*X^2*B) ≤
      q*z*X*(g*X^2*B-2*h*z*X*Y) := by
  have hpos := mul_le_mul_of_nonneg_left hy hx
  have H : l*z*X*A*B + t*(g*X^2*B) ≤ g*X^2*B-2*h*z*X*Y := by
    linarith only [hslack,hpos]
  linarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ q*z*X by positivity)]

theorem final_test (P T W h f s : ℝ)
    (hh : 0<h) (hq : h<1)
    (hT : 0 ≤ T) (hW : 0 < W) (hf : 0 ≤ f) (hs : 0 ≤ s)
    (hP : W ≤ P) (H : W^2 ≤ h*(P-W)*T) :
    (1+h)*W*f*s ≤ Real.sqrt h *((P-W)*s^2+T*f^2) := by
  have h1 : 0 ≤ P-W := by linarith
  have h2 : (1+h)*W*f*s ≤ 2*W*f*s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (show 0 ≤ W*f*s by positivity)]
  apply h2.trans
  have h3 := mul_le_mul_of_nonneg_right H (sq_nonneg (2*f*s))
  have heq : (Real.sqrt h *((P-W)*s^2+T*f^2))^2-(2*W*f*s)^2 =
      h*((P-W)*s^2-T*f^2)^2+(h*(P-W)*T-W^2)*(2*f*s)^2 := by
    rw [mul_pow (Real.sqrt h), Real.sq_sqrt hh.le]
    ring
  have h4 := mul_nonneg hh.le (sq_nonneg ((P-W)*s^2-T*f^2))
  have h5 : 0 ≤ Real.sqrt h *((P-W)*s^2+T*f^2) := by positivity
  nlinarith only [heq,h3,h4,h5]

theorem cap (h z g k X A B w l : ℝ)
    (hw : h*z*X*w = k*l*A) (hp : h*z^2 ≤ g*k)
    (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 ≤ l)
    (hz : 0 < h*z) :
    l*z*X*A*B ≤ w*g*X^2*B := by
  apply le_of_mul_le_mul_left _ hz
  have H := mul_le_mul_of_nonneg_right hp (show 0 ≤ l*X*A*B by positivity)
  linarith only [H,congrArg (fun x : ℝ => x*g*X*B) hw]

theorem slope (m C h q z al be A B X Y d e f L : ℝ) :
    let D := al*B+be*A
    let R := A*B*C-h*D
    let J := X+Y+q
    let K := m*R-z*C*(A*B-h)
    let U := C*(A*B-h)-m*h*J
    let P := R*C-h*z*J*C-K
    let W := al*B*U-(Y+q)*K
    let T := J*K-D*U
    R*((1-m)*C*d+m*((C-1)*d+Y*e+X*f+q*L)) -
      U*(al*B*e+be*A*f) -
      z*(C*(A*B-h)*((C-1)*d+Y*e+X*f+q*L) - (C*(A*B-h)-h*J)*C*d) =
      P*d-W*e+(T+W)*f+q*K*(L-e) := by
  dsimp
  ring

#print axioms slope
#print axioms cap
#print axioms main_loss
#print axioms final_test
#print axioms triangle
#print axioms pair
#print axioms two
#print axioms gluing
#print axioms scaled
#print axioms separation
#print axioms directed
#print axioms budget
#print axioms gram
#print axioms baseline
#print axioms cross
#print axioms last

end TripleProbe
