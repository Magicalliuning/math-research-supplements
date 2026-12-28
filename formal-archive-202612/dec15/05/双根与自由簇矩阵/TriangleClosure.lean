import Mathlib
namespace TriangleClosure

theorem marked (x y z T q : ℝ) :
    let D := q^2+q*(x+y+z)+T
    T^2*D-(T+q*x)*(T+q*y)*(T+q*z) =
      q^2*(T^2-T*(x*y+z*(x+y))-q*x*y*z) := by
  dsimp
  ring

theorem triangle (x y z q : ℝ) :
    let T := x*y+z*(x+y)+x*y*z
    let D := q^2+q*(x+y+z)+T
    T*D-z*(x+y)*(T-q) =
      T*(q^2+q*(x+y+z)+x*y*(1+z))+q*z*(x+y) ∧
    T^2*D-(T+q*x)*(T+q*y)*(T+q*z) = q^2*x*y*z*(T-q) := by
  dsimp
  constructor <;> ring

theorem transfer (a b l m n u v f j g k : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    let A := l/b
    let B := l/a
    let W := a*b/l
    (a-l*v)*f+(b-l*u)*j+g*l*f*j =
       W*((1-B*v)*(A*f)+(1-A*u)*(B*j)+g*(A*f)*(B*j)) ∧
    a*m+b*n-k*l*m*n = W*(A*m+B*n-k*(A*m)*(B*n)) := by
  dsimp
  constructor <;> field_simp

theorem excess (h m u : ℝ) :
    h*(2*m-u)*(1-m)-h*m*(1-u)=h*(m-u)*(1-2*m) := by ring

theorem scalar (m u : ℝ) (hu : u ≤ m) (hm : m ≤ 1) :
    4*m*(1-2*m) ≤ (1-m)*(1-u) := by
  nlinarith [sq_nonneg (1-3*m),mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu)]

theorem shrink (h m u : ℝ) (hh : 0 < h) (hm : 0 ≤ m)
    (hM : h ≤ 1) (hu : 0 ≤ u) (he : h*(2*m-u)^2 ≤ u^2) :
    4*h*(m-u) ≤ (1-h)*m := by
  by_cases h0 : m = 0
  · rw [h0]; nlinarith
  have ha : 4*h*m*(m-u) ≤ (1-h)*u^2 := by linarith
  by_cases h1 : m ≤ u
  · nlinarith [mul_nonneg (sub_nonneg.mpr hM) hm]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hm (Ne.symm h0))
  linarith only [ha, mul_le_mul_of_nonneg_left (show u^2 ≤ m^2 by nlinarith)
    (sub_nonneg.mpr hM)]

theorem gainEq (h F P L : ℝ) (hgap : h*(F^2-P^2)=4*L) :
    (F-P)/2*(h*(F+P)/2)=L := by linarith

theorem ratio (rho m n : ℝ) :
    let C := m+n-2*m*n
    ∀ h : ℝ,
     (1-rho*h*m*n)-rho*(C+(1-h)*m*n)=(1-m)*(1-n)+(1-rho)*(m+n-m*n) := by
  dsimp
  intro h
  ring

theorem budget (q a b delta z : ℝ) (ht : z*(a+b)=q*a*b) :
    let t := a+b
    (1+t+q*a*b+delta*(1-q)*a*b)-
      ((1-q)*t+q/8+z)*(1+delta*(t+a*b)) =
    (1+q^2*t+q^2*a*b-(q/8+z)*(1+q+z))+
      (q-delta*t)*((1-q)*t+q/8+z)+(z-delta*a*b)*((1-q)*t+q/8+z)+
      delta*(1-q)*a*b := by
  dsimp
  linear_combination (q-1)*ht

theorem margin (z : ℝ) : 0 < 1+4*z^2-(1/8+z)*(2+z) := by
  nlinarith [sq_nonneg (48*z-17)]

theorem scaled (a b q z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < a+b) (hz : z*(a+b)=q*a*b) :
    4*z^2 ≤ q^2*a*b := by
  apply le_of_mul_le_mul_left _ (show 0 < (a+b)^2 by positivity)
  have h0 := mul_nonneg (show 0 ≤ q^2*a*b by positivity) (sq_nonneg (a-b))
  linarith only [h0, congrArg (fun x : ℝ => x^2) hz]

theorem finalCharge (h j m n u v : ℝ) :
    (1-v)*m+(1-u)*n+(1-h)*(u*v-j) =
      (m+n-(1+h)*m*n)+(m-u)*(n-v)-(h*u*v+(1-h)*j-h*m*n) := by ring

#print axioms marked
#print axioms triangle
#print axioms transfer
#print axioms excess
#print axioms scalar
#print axioms shrink
#print axioms gainEq
#print axioms ratio
#print axioms budget
#print axioms margin
#print axioms scaled
#print axioms finalCharge
end TriangleClosure
