import Mathlib
namespace PriceStability
theorem hermitian {R : Type*} [Ring R] (x y : R) :
    (1-2*x)+(1-2*y)=2*(1-2*x*y)+((1-2*x)*(1-2*y)-1) := by noncomm_ring

theorem grampair {R : Type*} [Ring R] (i u v : R)
    (hi : i*i = -1) (h2 : i*v=v*i) :
    (u+i*v)*i=u*i-v := by
  rw [add_mul,mul_assoc i v,←h2,←mul_assoc i i,hi,neg_one_mul]
  noncomm_ring

theorem gramdiag (c k : ℝ) (hk : k^2=1-c^2) :
    (2+c)*(2-c)-k^2=3 := by linarith

theorem clip {R : Type*} [Ring R] (f g : R) :
    1+f*(g*f-1)*g-f*g=(1-f*g)*(1-f*g) := by noncomm_ring

theorem pick (energy loss err C total : ℝ)
    (h : loss ≤ C*energy)
    (hl : total*energy ≤ err)
    (hc : 0 ≤ C) (ht : 0 ≤ total) :
    total*loss ≤ C*err := by
  linarith only [mul_le_mul_of_nonneg_left h ht,mul_le_mul_of_nonneg_left hl hc]

theorem universal (n r t q e z : ℝ)
    (ht : 0 ≤ t) (hr : 2*r ≤ n)
    (h1 : q=n-2*t*r-z)
    (h2 : z ≤ 199/200*(n-2*t*r)+e) :
    (1-t)*n/200-e ≤ q := by linarith only [mul_le_mul_of_nonneg_left hr ht,h1,h2]

#print axioms hermitian
#print axioms grampair
#print axioms gramdiag
#print axioms clip
#print axioms pick
#print axioms universal
end PriceStability
