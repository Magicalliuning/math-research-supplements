import Mathlib
namespace DualStar

theorem projection (A B z a b : ℝ) :
    (A+B+2*z)*(A*a^2+B*b^2-2*z*a*b) =
      ((A+z)*a-(B+z)*b)^2+(A*B-z^2)*(a+b)^2 := by ring

theorem coordinates (U V R h : ℝ) :
    let A := R*(V-1-h)+h*U
    let B := R*(U-1-h)+h*V
    let Z := R-U-V+1
    A+h*Z=(R-h)*(V-1) ∧ B+h*Z=(R-h)*(U-1) ∧
      R*U=1+(1+h)*(U-1)+(V-1)+B+(1+h)*Z ∧
      R*V=1+(1+h)*(V-1)+(U-1)+A+(1+h)*Z := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem gram (n m r h : ℝ) :
    let N := n+m+n*m
    let b := r*(1+n)+h*N
    let c := -r*(1+m)-h*N
    let W := r^2*(1+N)+2*h*r*(N+n*m)+h^2*N*(n+m)
    N*W-((1+m)*b^2+2*b*c+(1+n)*c^2)=r^2*(1+N)*n*m := by
  dsimp
  ring

theorem complete (n m b c W t u d : ℝ) :
    let N := n+m+n*m
    N*(1+n)*((t-u)^2+n*t^2+m*u^2+2*d*(b*t+c*u)+W*d^2) =
     N*((1+n)*t-u+b*d)^2 + (N*u+((1+n)*c+b)*d)^2 +
      (1+n)*(N*W-((1+m)*b^2+2*b*c+(1+n)*c^2))*d^2 := by
  dsimp
  ring

theorem nonneg (n m r h t u d : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hpos : 0 < n+m+n*m) :
    let N := n+m+n*m
    let b := r*(1+n)+h*N
    let c := -r*(1+m)-h*N
    let W := r^2*(1+N)+2*h*r*(N+n*m)+h^2*N*(n+m)
    0 ≤ (t-u)^2+n*t^2+m*u^2+2*d*(b*t+c*u)+W*d^2 := by
  intro N b c W
  apply nonneg_of_mul_nonneg_right _ (show 0 < N*(1+n) from mul_pos hpos (by positivity))
  have h0 : N*W-((1+m)*b^2+2*b*c+(1+n)*c^2) = r^2*(1+N)*n*m := gram n m r h
  have h1 : N*(1+n)*((t-u)^2+n*t^2+m*u^2+2*d*(b*t+c*u)+W*d^2) =
      N*((1+n)*t-u+b*d)^2+(N*u+((1+n)*c+b)*d)^2+
      (1+n)*(N*W-((1+m)*b^2+2*b*c+(1+n)*c^2))*d^2 := complete n m b c W t u d
  rw [h1,h0]
  have hN : 0 < N := hpos
  positivity

theorem spare (n m r h s : ℝ) :
    let N := n+m+n*m
    let p := n+m
    let W := r^2*(1+N)+2*h*r*(N+n*m)+h^2*N*p
    r*s*((1+N)*r*s+2*h*N*s+N*p*(1+s))-s^2*W =
      s*((r-s+(1-h^2)*s)*N*p+r*s*((n-m)^2+n*m*p+(4-2*h)*n*m)) := by
  dsimp
  ring

theorem cross (n m r h s d t u : ℝ) :
    let N := n+m+n*m
    let b := r*(1+n)+h*N
    let c := -r*(1+m)-h*N
    2*d*s*(r*((t-u)+n*t-m*u)+h*N*(t-u))=2*(s*d)*(b*t+c*u) := by
  dsimp
  ring

#print axioms projection
#print axioms coordinates
#print axioms gram
#print axioms complete
#print axioms nonneg
#print axioms spare
#print axioms cross
end DualStar
