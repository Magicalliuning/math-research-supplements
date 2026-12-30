import Mathlib
namespace UniformHub

theorem sectors (U V R h : ℝ) :
    let a := R*(V-1-h)+h*U
    let b := R*(U-1-h)+h*V
    let l := U+V-1-h
    let k := (R-1)*l
    ∀ X Y W : ℝ,
      (R*(W+h)-h)*l=(l+k)*W+h*k ∧
      (l+U*X+V*Y)*(R-h)=(l+k)*(1-h+X+Y)+h*k-a*X-b*Y := by
  dsimp
  intros
  constructor <;> ring

theorem correction (x y u v h : ℝ) :
    let p := 1-h+x+y
    let t := 1-h+u+v
    let P := p+x*y
    let T := t+u*v
    let X := x+u+x*u
    let Y := y+v+y*v
    let w := 1-h+X+Y
    let W := w+X*Y
    W-P*T = h*(P+T-(1-h)) ∧
    p*t-w+W-P*T=x*v+y*u+h*(x*y+u*v) := by
  dsimp
  constructor <;> ring

theorem deficit (l k a b h W w X Y p t P T : ℝ) :
    ((l+k)*W+h*k)*(p*t-w) +
      ((l+k)*w+h*k-a*X-b*Y)*(W-P*T) =
    (l+k)*(W*p*t-w*P*T)+h*k*(p*t-w+W-P*T)-(a*X+b*Y)*(W-P*T) := by ring

theorem budget (x y u v h : ℝ) :
    let t := (1+x)*(1+y)
    let s := (1+u)*(1+v)
    let c := x*(1+u)*t+u*(1+x)*s
    let r := x*v+y*u+h*(x*y+u*v)
    2*c-((x+u+x*u)*(t+s-1-h)-r) =
      x*t+u*s+x*u*(t+s-1+h-y-v)+h*(x+u+x*y+u*v) := by
  dsimp
  ring

theorem cross (D0 D1 D2 Ds F G S n m : ℝ) :
    S+n*F+m*G+n^2*D1+m^2*D2+n*m*(D0-Ds+D1+D2+n*D1+m*D2)
    = S+n*F+m*G+(n^2+n*m)*D1+(m^2+n*m)*D2+n*m*(D0-Ds+n*D1+m*D2) := by ring

theorem square (w a b n m F G d : ℝ)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hf : -2*w*a ≤ F)
    (hg : -2*w*b ≤ G) (hd : 0 ≤ d) :
    0 ≤ w^2+n*F+m*G+(n^2+n*m)*a^2+(m^2+n*m)*b^2+n*m*d := by
  have h0 : 0 ≤ n*m*(a-b)^2 := by positivity
  have h1 : 0 ≤ n*m*d := by positivity
  linarith only [h0, h1, sq_nonneg (w-n*a-m*b), mul_le_mul_of_nonneg_left hf hn,
    mul_le_mul_of_nonneg_left hg hm]

theorem expansion (N D Nd Dd N₀ D₀ N₁ D₁ N₂ D₂ n m : ℝ) :
    let S := Nd*D₀-Dd*N₀
    let c := N*D₀-D*N₀
    let a := N*D₁-D*N₁
    let b := N*D₂-D*N₂
    let e := N*Dd-D*Nd
    let f := Nd*D₁-Dd*N₁+c
    let g := Nd*D₂-Dd*N₂+c
    (Nd+(n+m+n*m)*N)*(D₀+n*D₁+m*D₂+n*m*D) -
     (Dd+(n+m+n*m)*D)*(N₀+n*N₁+m*N₂+n*m*N) =
     S+n*f+m*g+n^2*a+m^2*b+n*m*(c-e+a+b+n*a+m*b) := by
  dsimp
  ring

#print axioms sectors
#print axioms correction
#print axioms deficit
#print axioms budget
#print axioms cross
#print axioms square
#print axioms expansion
end UniformHub
