import Mathlib

namespace Rim

-- Z and O are the relative total and normalised failure after wiring.
def Z (h p m n : ℝ) := 1-h*(p*(m+n)+(1-(1+h)*p)*m*n)
def O (h a b m n : ℝ) := 1-(h*a+b)*m-(a+h*b)*n-(1-(1+h)*(a+b))*m*n
def U (h p a b m n : ℝ) := Z h p m n*(h*a+b)-h*p*O h a b m n
def V (h p a b m n : ℝ) := Z h p m n*(a+h*b)-h*p*O h a b m n
def W (h p a b m n : ℝ) :=
  Z h p m n*(1-(1+h)*(a+b))-h*(1-(1+h)*p)*O h a b m n
def L (h p a b m n : ℝ) := Z h p m n-h*O h a b m n
def p0 (h g k z : ℝ) := g+k+(1+h)*z
def C (h p k z n : ℝ) := n*(1-h*p)*((1-p)+(1-h*n)*(k+(1+h)*z))+
  (1-n)*(1-h*n*p)*k

theorem freeWire (h g k z m n : ℝ) :
    let p := p0 h g k z
    let a := g+h*z
    let b := k+h*z
    m*U h p a b m n+n*V h p a b m n+m*n*(W h p a b m n-L h p a b m n) =
    (1-h)*((1-h*m*n)*(m*(1-n)*k+n*(1-m)*g)-h*p*m*n*(1-m)*(1-n)) := by
  dsimp [U,V,W,L,Z,O,p0]
  ring

theorem slope (h g k z m n : ℝ) :
    let p := p0 h g k z
    let a := g+h*z
    let b := k+h*z
    U h p a b m n+n*W h p a b m n = (1-h)*C h p k z n := by
  dsimp [U,W,Z,O,p0,C]
  ring

theorem cross (h g k z m n : ℝ) :
    let p := p0 h g k z
    let a := g+h*z
    let b := k+h*z
    let D := 1-h*n*p
    let d := 1-h*n
    let v := 1-h*p
    let B := d*D*k-h*n*(1-p)*g-h^2*n*D*z
    let E := d*(D*k+n*v*h*z)
    (1+h)*(U h p a b m n+n*W h p a b m n)-n*(W h p a b m n+h*L h p a b m n)
    = (1+h)*(1-h)*((1-m)*B+m*E) := by
  dsimp [U,W,L,Z,O,p0]
  ring

theorem assemble (h a b c m n g k z : ℝ)
    (hn : n = g+k+(1+h)*z) (l : ℝ) :
    n*(m*a+k*b+m*(n-z)*c-m*(k+h*z)*l) =
     k*(m*a+n*b+m*n*(c-l))+m*g*(a+n*c)
       +m*z*((1+h)*(a+n*c)-n*(c+h*l)) := by rw [hn]; ring

theorem expand (h g k z m n C B E y : ℝ) :
    let p := g+k+(1+h)*z
    let d := 1-h*n
    (1-h*m*n)*(m*(1-n)*k+n*(1-m)*g)-h*p*m*n*(1-m)*(1-n)+
      m*h*C*y^2+(1+h)*m*y*((1-m)*B+m*E) =
    n*g*(1-m)^2+m^2*((1-n)*d*k+(1+h)*E*y+h*C*y^2)+
      m*(1-m)*((1-h)*n*g+(1-n)*d*k-h*(1+h)*n*(1-n)*z+
        (1+h)*B*y+h*C*y^2) := by dsimp; ring

#print axioms freeWire
#print axioms slope
#print axioms cross
#print axioms assemble
#print axioms expand
end Rim
