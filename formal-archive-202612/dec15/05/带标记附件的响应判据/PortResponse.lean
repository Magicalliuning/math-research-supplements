import Mathlib

namespace PortResponse

-- A,B are reduced weights, C is the physical stripped ab-only cell.
-- Use c = q + h*w where w is the failure probability of ab.
theorem update (h q w d m a b C T A B tau S ka kb : ℝ)
    (hm : (1-m)*(a+b+q*T) = m*(1+C)) :
    (1-(1-d)*m)*C*(q+h*w)*tau +
    q*((1-(1-d)*m)*(S+tau+a*A+b*B) -
        tau*(1-m)*(1+a*(d+h*w*ka)+b*(d+h*w*kb)+T*(q+h*w)*d))
      - tau*(1-m)*C*(q+h*w)
    = q*(1-(1-d)*m)*(S+a*A+b*B)
      - h*w*tau*(d*(m*(1+a+b)-a-b)+q*(1-m)*(a*ka+b*kb)) := by
  have e := congrArg (fun x : ℝ => x * (tau*d*(q+h*w))) hm
  linarith only [e]

theorem ray (d q z t A S k T : ℝ) :
    (1+d*t)*((1+q*z*t)*S+t*A) - T*(d*t*z*(1+t)+t*k)
    = (1+d*t)*(S+t*(q*z*S+A-T*z))-T*t*(k-(1-d)*z) := by ring

theorem copos (a b h c x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : h*z^2 ≤ x*y) (h2 : c^2 ≤ 4*h*a*b) :
    0 ≤ a*x+b*y+c*z := by
  have H : (c*z)^2 ≤ 4*(a*x)*(b*y) := by
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg z),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*a*b by positivity)]
  have H1 : 0 ≤ a*x+b*y := by positivity
  nlinarith only [H, H1, sq_nonneg (a*x-b*y)]

theorem series (l x U V W : ℝ) :
    (l+x)^2*U+ x*(l+x)*V+x^2*W =
      l^2*U+l*(2*U+V)*x+(U+V+W)*x^2 := by ring

theorem branch (q s : ℝ) :
    let l := 1+q
    let a := s*(2*q*(l+s)+(1+q)*s)
    let b := q*(l+s)*(2*q*(l+s)+(1+q)*s)
    let m := (q*(l+s)+(1+q)*s)*(2*q*(l+s)+s)
    a = l*2*q*s+(1+3*q)*s^2 ∧
    b = 2*q^2*l^2+l*q*(1+5*q)*s+q*(1+3*q)*s^2 ∧
    m = 2*q^2*l^2+l*q*(3+6*q)*s+(1+2*q)^2*s^2 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem sixCycle (q : ℝ) :
    let a := (1+q)*2*q
    let b := (1+q)*q*(1+5*q)
    let m := (1+q)*q*(3+6*q)
    q^3*((1-q)*(a+b)^2+2*q*a*b-(1-q)*m^2) =
      (1+q)^2*q^6*(-2+15*q+11*q^2) := by dsimp; ring

theorem signed :
    let q : ℚ := 1/10
    (1+q)^2*q^6*(-2+15*q+11*q^2) = -4719/10000000000 := by norm_num

#print axioms update
#print axioms ray
#print axioms copos
#print axioms series
#print axioms branch
#print axioms sixCycle
#print axioms signed
end PortResponse
