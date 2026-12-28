import Mathlib
namespace FourEquality
open Matrix
-- The four columns, unnormalised. Every off-diagonal entry is a unit.
def J : Matrix (Fin 4) (Fin 4) ℤ := !![0,-1,-1,-1; 1,0,-1,1; 1,1,0,-1; 1,-1,1,0]
theorem basis :
    Jᵀ * J = (3:ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    Jᵀ = -J ∧ (∀ i j : Fin 4, i ≠ j → J i j ^ 2 = 1) := by
  refine ⟨?_,?_,by decide⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

theorem obstruction (a b c k : ℝ) (hk : k ≠ 0)
    (h : (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ) * !![0,k;-k,0] =
           !![0,k;-k,0] * !![a,b;b,c]) : b=0 ∧ a=c := by
  have h1 := congrArg (fun M => M 0 0) h
  have h2 := congrArg (fun M => M 0 1) h
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h1 h2
  change a*0+b*(-k)=0*a+k*b at h1
  change a*k+b*0=0*b+k*c at h2
  constructor
  · apply mul_left_cancel₀ hk
    nlinarith
  · apply mul_left_cancel₀ hk
    nlinarith

theorem contact (s d t m : ℝ) (ht : s*t=2) (hd : 2*d=s-1-t) :
    s*(2*(2+t^2)*m)-4*(1+2*t)*m-d*8*m=0 := by
  linear_combination (2*t*m)*ht - (4*m)*hd

theorem central {R : Type*} [Ring R] (x y : R)
    (h1 : x*x=x) (h2 : y*y=y) :
    x*((x-y)*(x-y))=((x-y)*(x-y))*x := by
  simp only [mul_sub,sub_mul,← mul_assoc,h1,h2]
  simp only [mul_assoc,h1]
  noncomm_ring

theorem whitening {R : Type*} [Ring R] (a b d : R)
    (ha : a*a=a) (hd : a*d*a=d*d*a)
    (hb : b*b=b) (he : b*d*b=-(d*d*b)) :
    a*(1-d)*a=(1-d*d)*a ∧ b*(1+d)*b=(1-d*d)*b := by
  simp only [mul_sub,sub_mul,mul_add,add_mul,one_mul,mul_one,ha,hd,hb,he]
  constructor <;> noncomm_ring

#print axioms basis
#print axioms obstruction
#print axioms contact
#print axioms central
#print axioms whitening
end FourEquality
