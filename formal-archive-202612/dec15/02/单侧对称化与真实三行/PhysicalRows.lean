import Mathlib
namespace PhysicalRows

theorem split (g h m n σ a x : ℝ) (hx : x^2=1) (ha : a^2=1) (hs : σ^2=1) :
    (g+x*h)^2 = g^2+h^2+2*x*(g*h) ∧
    (m+σ*a*x*n)^2 = m^2+n^2+2*σ*a*x*(m*n) ∧
    σ*a*x*(m+σ*a*x*n)^2 = σ*a*x*(m^2+n^2)+2*m*n := by
  have id : (σ*a*x)^2=1 := by simp only [mul_pow,hs,ha,hx,one_mul]
  have p : (m+σ*a*x*n)^2=m^2+n^2+2*σ*a*x*(m*n) := by
    linear_combination n^2*id
  refine ⟨?_,p,?_⟩
  · linear_combination h^2*hx
  · rw [p]
    linear_combination 2*m*n*id

theorem same_sum (b d p q u v x y : ℝ) (hx : x^2=1) (hy : y^2=1) :
    b*((p+x*u)^2+(q+y*v)^2)+2*d*(p+x*u)*(q+y*v) =
    b*(p^2+u^2+q^2+v^2)+2*d*p*q +
    2*x*(b*p+d*q)*u + 2*y*(b*q+d*p)*v + 2*d*x*y*u*v := by
  linear_combination b*u^2*hx + b*v^2*hy

theorem other_sum (a b σ τ z m n : ℝ) (hs : σ^2=1) (ht : τ^2=1)
    (ok : a*b=σ*τ) :
    z*(m+τ*(a*b)*n)=z*(m+σ*n) ∧ z*(m+σ*(a*b)*n)=z*(m+τ*n) := by
  rw [ok]
  constructor
  · linear_combination z*σ*n*ht
  · linear_combination z*τ*n*hs

theorem cross (a b : ℝ) :
    -(b^2)/8 ≤ a*((a+b)/2) := by
  nlinarith [sq_nonneg (2*a+b)]

theorem weight (A d p q s t h : ℝ)
    (ha : 159/100 ≤ A) (hu : A ≤ 161/100)
    (hd : d ≤ 31/100) (hp : 0 ≤ p) (hq : q ≤ (1+p)/2)
    (same : s ≥ A*p/4 - d/8)
    (flip : t ≥ 2-4*p+A*((1-p)/4-q)-d/8)
    (hscore : h=(14*s+t)/15) :
    13/200 ≤ h := by
  linarith only [same,flip,hscore,hu,hd,hp,
    mul_nonneg (sub_nonneg.mpr ha) hp,
    mul_le_mul_of_nonneg_left hq (show 0 ≤ A by linarith)]

#print axioms split
#print axioms same_sum
#print axioms other_sum
#print axioms cross
#print axioms weight
end PhysicalRows
