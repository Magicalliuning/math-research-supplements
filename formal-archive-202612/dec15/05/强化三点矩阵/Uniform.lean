import Mathlib

namespace Uniform

def P (c h r : ℝ)  := c^2*r^2+(1+h)*r+1
def f (c h r : ℝ) := c^2*r^2+h*r
def j (h r : ℝ) := 1+h*r
def d (c h l : ℝ) := h*(1+l^2)+2*c*l
def V (c h r s : ℝ) := c^2*(r-s)^2+(2*c^2-(1+h))*r*s
def T (c h r s l : ℝ) :=
  (c^2*r*s)^2+l^2+2*h*c*l*r*s+(1+h)*(r*(c*s-l)^2+s*(c*r-l)^2)

theorem support (c h x y l g k z : ℝ)
    (hx : x=g+h*z) (hy : y=k+h*z) :
    (d c h l+(1-h))*x+(d c h l+(1-h)*l^2)*y-d c h l*(g+k+(1+h)*z) =
      (1-h)*(g-2*c*l*z+l^2*k) := by rw [hx,hy]; unfold d; ring

theorem ray (c h r l : ℝ) :
    (d c h l+(1-h))*f c h r+(d c h l+(1-h)*l^2)*j h r-d c h l*P c h r =
      (1-h)*(c*r-l)^2 := by unfold d f j P; ring

theorem gain (c h r s : ℝ) :
    h*(f c h r+j h r)*(f c h s+j h s)+(1-h)*(f c h r*j h s+j h r*f c h s)-
    h*P c h r*P c h s = (1-h)*(V c h r s + (1-h)*(1+h)*r*s) := by
  unfold f j P V
  ring

theorem vertex (c h r s l : ℝ) :
    let R := f c h r*P c h s+f c h s*P c h r-
      ((f c h s+j h s)*f c h r+(f c h r+j h r)*f c h s-(1-h)*f c h r*f c h s)
    let S := j h r*P c h s+j h s*P c h r-
      ((f c h s+j h s)*j h r+(f c h r+j h r)*j h s-(1-h)*j h r*j h s)
    (d c h l+(1-h))*R+(d c h l+(1-h)*l^2)*S-d c h l*(1-h)*P c h r*P c h s =
      (1-h)*((1-h)*T c h r s l-d c h l*V c h r s) := by
  dsimp [d,f,j,P,T,V]
  ring


theorem glued (h G K Z g k z : ℝ) :
    let p := G+K+(1+h)*Z
    let n := g+k+(1+h)*z
    let a := K*k
    let b := (K+h*Z)*z+Z*k
    let d := g+(1+h)*(1-K-h*Z)*z+G*k
    (K+h*Z)*(k+h*z) = a+h*b ∧ n-(1-p)*k=d+a+(1+h)*b := by
  dsimp
  constructor <;> ring

theorem tensor (h C G K Z g k z : ℝ) :
    (g+(1+h)*(1-K-h*Z)*z+G*k)*K*k-C*((K+h*Z)*z+Z*k)^2 =
      K*(g*k-C*z^2)+C*(K-(K+h*Z)^2)*z^2+
      ((1+h)*(1-K-h*Z)*K-2*C*(K+h*Z)*Z)*z*k+
      (G*K-C*Z^2)*k^2 := by ring

theorem diagonal (h C G K Z : ℝ) :
    K-(K+h*Z)^2=K*(1-G-K-(1+h)*Z)+(G*K-C*Z^2)+
      (C-h^2)*Z^2+(1-h)*K*Z := by ring

theorem mixed (h C G K Z : ℝ) :
    (1+h)*(1-K-h*Z)*K-2*C*(K+h*Z)*Z =
      (1+h)*(K*(1-G-K-(1+h)*Z)+(G*K-C*Z^2))+
      (1+h-2*C)*K*Z+C*(1-h)*Z^2 := by ring

theorem dualNorm (h c l : ℝ) (hc : 0<c) :
    1+l^2+2*h/c*l-d c h l=(1-h)*(l-1)^2+2*l*(1-c)*(c+h)/c := by
  unfold d
  field_simp
  ring

#print axioms support
#print axioms ray
#print axioms gain
#print axioms vertex
#print axioms glued
#print axioms tensor
#print axioms diagonal
#print axioms mixed
#print axioms dualNorm
end Uniform
