import Mathlib
namespace ExtendProbe

def J (X Y x y : ℝ) := x*Y-X*y

theorem extended (U V W P u v w p h f t H Z : ℝ) :
    let K := 1+h
    let R := 1+t
    let d := 1+t*Z
    let x := d*R-t*(H+R*Z)
    let y := d+t*(H+h*Z)
    let S := J (R*P-h*W) (x*U+y*V-d*K) (R*p-h*w) (x*u+y*v)
    let A := J (P-h*U) (V+W-K) (p-h*u) (v+w)
    let L := J (R*P-h*W) (V-1) (R*p-h*w) v - R*(J U (V-1) u v)-h*v
    let B := K*L+(R-h)*(J P W p w+J U V u v-K*u)
    let n := R*((1+f)*P-h*U)-h*(V+(1+f)*W-K)
    let m := x*(P+(f-h)*U)+y*((1+f)*V+W-K)-d*K*(V+W+f-K)
    let n' := R*((1+f)*p-h*u)-h*(v+(1+f)*w)
    let m' := x*(p+(f-h)*u)+y*((1+f)*v+w)-d*K*(v+w)
    J n m n' m' =
     f*(f+1-h)*S+t*H*((R-h)*A+f*B)+f*t*K*h*Z*L := by
  dsimp [J]; ring

theorem base (c h R : ℝ) :
    let K := 1+h
    let W := 1+c
    let L := J (R*W-h*W) (1-1) (R*W) 1 - R*(J 1 (1-1) 0 1)-h
    let B := K*L+(R-h)*(J W W W 0+J 1 1 0 1-K*0)
    L = -(R-h)*c ∧ B=(R-h)*c*(W-h) ∧ J (W-h) (1+W-K) W 1=c*(W-h) := by
  dsimp [J]; constructor
  · ring
  · constructor <;> ring

theorem negative :
    let q : ℝ := 1/100
    let h := 1-q
    let s : ℝ := 1/10
    let g := (q+2*s+s^2)/s-h
    (q*2+(2-h))*g-(1+h)*h= -(7238/10000 : ℝ) ∧
    4*2*g^2*(2-h)-(7238/10000 : ℝ)^2 > 0 := by
  norm_num

#print axioms extended
#print axioms base
#print axioms negative
end ExtendProbe
