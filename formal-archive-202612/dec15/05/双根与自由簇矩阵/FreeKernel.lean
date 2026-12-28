import Mathlib
namespace FreeKernel

/- Sector sum from Guo 2611.01368v1 §2, with a smaller independent
   cluster parameter. The colouring derivation is in the note. -/
def lam : ℚ := 1/100
def q0 : ℚ := lam^20
def wx (r : ℕ) : ℚ := (1+lam)^r
def vy (r : ℕ) : ℚ := (1+lam^2)^r

def term (a b : Bool) (rs : List ℕ) : ℚ :=
  let m := q0 - rs.length
  let F := (rs.map wx).sum + m
  let G := (rs.map fun r => (wx r)^2).sum + m
  let Y := (rs.map vy).sum + m
  let A := fun (r : ℕ) =>
    (if a then G+(2*lam^2+lam^4)*(wx r)^2 else (F+lam^2*wx r)^2) *
    (F+lam*wx r) * (if b then vy r else Y)
  (rs.map A).sum + m*A 0

def Z (a b : Bool) : ℚ :=
  q0*(q0-1)*(q0-2)*term a b [1,1,1] +
    3*q0*(q0-1)*term a b [2,1] + q0*term a b [3]


set_option maxHeartbeats 2000000 in
theorem gap : 32*q0^3 <
    Z false false * Z true true - Z true false * Z false true := by
  decide +kernel

theorem mass : (1+lam)^10 * (1+lam^2)^5 < 2 := by decide +kernel

theorem path (A B C D q g t : ℝ) :
    (B+g*D)*((q+t+g)*A+t*g*C) - ((q+t+g)*B+t*g*D)*(A+g*C)
    = g*(q+g)*(A*D-B*C) := by ring

theorem contrast (a b l c d : ℝ) (id : c = a+b-2*l-d)
    (neg : c + d < 0) : a+b-2*l < 0 := by linarith

#print axioms gap
#print axioms mass
#print axioms path
#print axioms contrast

end FreeKernel
