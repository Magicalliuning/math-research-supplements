import Mathlib

namespace Strong

def P (h r : ℝ) := r^2+(1+h)*r+1
def f (h r : ℝ) := r^2+h*r
def j (h r : ℝ) := 1+h*r
def d (h l : ℝ) := h*(1+l^2)+2*l
def V (h r s : ℝ) := (r-s)^2+(1-h)*r*s
def T (h r s l : ℝ) :=
  (r*s)^2+l^2+2*h*l*r*s+(1+h)*((r+s)*(r*s+l^2)-4*l*r*s)

theorem support (h x y l g k z : ℝ)
    (hx : x=g+h*z) (hy : y=k+h*z) :
    (d h l+(1-h))*x+(d h l+(1-h)*l^2)*y-d h l*(g+k+(1+h)*z) =
      (1-h)*(g-2*l*z+l^2*k) := by rw [hx,hy]; unfold d; ring

theorem ray (h r l : ℝ) :
    (d h l+(1-h))*f h r+(d h l+(1-h)*l^2)*j h r-d h l*P h r =
      (1-h)*(r-l)^2 := by unfold d f j P; ring

theorem gain (h r s : ℝ) :
    h*(f h r+j h r)*(f h s+j h s)+(1-h)*(f h r*j h s+j h r*f h s)-
    h*P h r*P h s = (1-h)*(V h r s + (1-h)*(1+h)*r*s) := by
  unfold f j P V
  ring

theorem vertex (h r s l : ℝ) :
    let R := f h r*P h s+f h s*P h r-
      ((f h s+j h s)*f h r+(f h r+j h r)*f h s-(1-h)*f h r*f h s)
    let S := j h r*P h s+j h s*P h r-
      ((f h s+j h s)*j h r+(f h r+j h r)*j h s-(1-h)*j h r*j h s)
    (d h l+(1-h))*R+(d h l+(1-h)*l^2)*S-d h l*(1-h)*P h r*P h s =
      (1-h)*((1-h)*T h r s l-d h l*V h r s) := by
  dsimp [d,f,j,P,T,V]
  ring

theorem vector (r s l x y u v : ℝ) :
    (r*x-s*y)*(l*u+v) =
      (r-l)*(s*y*u+x*v)-(s-l)*(r*x*u+y*v)+(x-y)*(r*s*u+l*v) := by ring

theorem gap (h r s l : ℝ) :
    T h r s l - ((r*s)^2+l^2+2*h*l*r*s) =
      (1+h)*(r*(s-l)^2+s*(r-l)^2) := by unfold T; ring

theorem rootA (h r s : ℝ) :
   (1-h*r)*(1-h*s)-r*s*(1-r)*(1-s) =
    (1-r)*(1-s)*(1-r*s)+(1-h)*(r*(1-s)+s*(1-r))+(1-h)^2*r*s := by ring

theorem rootB (h r s : ℝ) :
   (1-h*r)*(1+h)-2*s*r*(1-r) =
   (1-h)*((1-r)^2+r^2)+2*h*(1-r)^2+h*(1-h)*r+2*(1-s)*r*(1-r) := by ring

#print axioms support
#print axioms ray
#print axioms gain
#print axioms vertex
#print axioms vector
#print axioms gap
#print axioms rootA
#print axioms rootB

end Strong
