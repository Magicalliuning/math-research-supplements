import Mathlib
namespace DirectProbe

theorem direct (R U V t h : ℝ) :
    let K := 1+h
    let T := R*(V-K)
    let S := T+h*U
    S+t*(T+h*U)=(1+t)*S ∧
    S+t*(T+R*V)+t^2*R*V=S+t*R*(2*V-K)+t^2*R*V ∧
    K*(S+t*(T+h*U+R*V-R)+t^2*R*(V-1)) = K*(1+t)*(S+t*R*(V-1)) := by
  dsimp; constructor
  · ring
  · constructor <;> ring

theorem separate :
    let h : ℝ := 1/2
    let R : ℝ := 20
    let U : ℝ := 3/2
    let a := (U-1)/(2*U-1-h)
    let m := (R-1)/(R-h)
    let z := (m-2*a)/(1-h)
    R*(U-(1+h))+h*U = 3/4 ∧ z = 8/13 ∧ a-h*z=1/39 ∧
      (a-h*z)^2 < h*z^2 := by norm_num

#print axioms direct
#print axioms separate
end DirectProbe
