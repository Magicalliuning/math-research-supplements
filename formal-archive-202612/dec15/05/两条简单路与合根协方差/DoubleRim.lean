import Mathlib

namespace DoubleRim

theorem change (h m n k l z w : ℝ) :
    (1-h)*((m-k-z)*(n-l-w)-m*n) + m*n-(m-(1-h)*z)*(n-(1-h)*w) =
    -(1-h)*(m*l+n*k-k*l-k*w-l*z-h*z*w) := by ring

theorem regroup (h m n k l z w a b c d : ℝ) :
    k*a+l*b+(m*l+n*k-k*l-k*w-l*z-h*z*w)*c-(k+h*z)*(l+h*w)*d =
    k*(a+n*c)+l*(b+m*c)-k*l*(c+d)-(k*w+l*z+h*z*w)*(c+h*d) := by ring

theorem quadratic (h M N R P x y : ℝ) :
    P + M*((1+h)*x+h*x^2)+N*((1+h)*y+h*y^2)-(1+h)*R*(x+y+h*x*y) =
    P+(1+h)*((M-R)*x+(N-R)*y)+h*(M*x^2+N*y^2-(1+h)*R*x*y) := by ring

def B (M N R x y : ℝ) := M*x^2+N*y^2-2*R*x*y

theorem shift (h M N R P x y c : ℝ) (hc : 2*h*c=1+h) :
    P+(1+h)*((M-R)*x+(N-R)*y)+h*(M*x^2+N*y^2-(1+h)*R*x*y) =
    P+h*(B M N R (x+c) (y+c)-B M N R c c)+h*(1-h)*R*x*y := by
  unfold B
  linear_combination -((M-R)*x+(N-R)*y)*hc

theorem shrink (M N R x y l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hb : 0 ≤ B M N R x y) : B M N R (l*x) (l*y) ≤ B M N R x y := by
  have L : l^2 ≤ 1 := by nlinarith
  calc
    _ = l^2*B M N R x y := by unfold B; ring
    _ ≤ _ := mul_le_of_le_one_left hb L

theorem offDiag (h g k z m n : ℝ) :
    let p := g+k+(1+h)*z
    let a := g+h*z
    let b := k+h*z
    let v := 1-h*p
    let T := 1-h*(p*(m+n)+(1-(1+h)*p)*m*n)
    let O := 1-(h*a+b)*m-(a+h*b)*n-(1-(1+h)*(a+b))*m*n
    let W := T*(1-(1+h)*(a+b))-h*(1-(1+h)*p)*O
    W+h*(T-h*O) =
      (1-h)*(1+h)*(v*(1-p)+(1-h)*v*z+h*(1-n)*((1-p)*k+v*z)+
        h*(1-m)*((1-p)*g+v*z)+h^2*(1-n)*(1-m)*z) := by
  dsimp
  ring

theorem onDiag (h p k z n : ℝ) :
    let v := 1-h*p
    n*v*((1-p)+(1-h*n)*(k+(1+h)*z))+(1-n)*(1-h*n*p)*k =
      n*(v*(1-p)+(1-h)*v*(k+(1+h)*z)+(1+h)*(1-n)*v*(k+h*z))+
      (1-n)^2*k := by dsimp; ring

theorem residual (r u p k z t : ℝ) :
    let h := r^2
    let b := 1-t*p
    b+t*(k+(1+h)*z)+(1+h)*u*(k+h*z)+u^2*k -
      ((1-b)*((1+u)*(1+h*u)*k+(1+h*u)*z)+
         b*(1+2*r*u*(k+r*z)+u^2*k)+t*(1-p)*z) =
      t*(1-p)*k + h*z*(t-b*(1-h)*u) +
        b*(1-r)^2*u*k+(1-h)*(1-b)*u^2*k+h^2*(1-b)*u*z := by
  dsimp
  ring

theorem factor (q a b : ℝ) :
    (1-q*a)*(1-q*b)=(1-q)*(1-q*a*b)+q*(1-a)*(1-b) := by ring

#print axioms change
#print axioms regroup
#print axioms quadratic
#print axioms shift
#print axioms shrink
#print axioms offDiag
#print axioms onDiag
#print axioms residual
#print axioms factor

end DoubleRim
