import Mathlib

namespace Grove

/-- a,b are the paired conductances; u,v,w,z are the cross conductances. -/
theorem identity (a b u v w z k : ℝ) :
    let R := 1+u+v+w+z
    let P := R*a+u*w+v*z+2*k
    let Q := R*b+u*v+w*z+2*k
    let i := u*z-k
    let l := v*w-k
    let J := i+l
    let L := R*a*b+a*(u+w)*(v+z)+b*(u+v)*(w+z)
        + u*z*(v+w)+v*w*(u+z)-k
    R*L-P*Q = J*(P+Q) + i*(v+w) + l*(u+z) + 4*i*l-k := by
  dsimp only
  ring

theorem shifted (P Q R L i l k a c : ℝ)
    (hs : R*L-P*Q=(i+l)*(P+Q)+i*c+l*a+4*i*l-k) :
    R*L-(P+i+l)*(Q+i+l)=i*c+l*a-(i-l)^2-k := by
  linarith

theorem unique (a b c d x y z : ℝ)
    (h₁ : a+b+y+z=0) (h₂ : c+d+y+z=0)
    (h₃ : a+c+x+z=0) (h₄ : b+d+x+z=0)
    (h₅ : a+d+x+y=0) (h₆ : b+c+x+y=0) :
    b=a ∧ c=a ∧ d=a ∧ x= -a ∧ y= -a ∧ z= -a := by
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem cross_error (i l a c R : ℝ) (hi : 0 ≤ i) (hl : 0 ≤ l)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hra : a ≤ R) (hrc : c ≤ R)
    (hj : i+l ≤ R) :
    |i*c+l*a-(i-l)^2| ≤ R*(i+l) := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hi hc, mul_nonneg hl ha, mul_nonneg hi hl,
      mul_le_mul_of_nonneg_right hj (add_nonneg hi hl)]
  · nlinarith [sq_nonneg (i-l),mul_le_mul_of_nonneg_left hra hl,
      mul_le_mul_of_nonneg_left hrc hi]

#print axioms unique
#print axioms identity
#print axioms shifted
#print axioms cross_error
end Grove
