import Mathlib
namespace LocalColumn

theorem traceExclusion (c h w z : ℝ)
    (hc : c=w+h) (hp : 2*z=h) (hq : 2*w=c-z)
    (hm : h ≤ w) (hn : 0 ≤ c) : c=0 := by linarith

theorem selector {R : Type*} [Ring R] (w z a b : R)
    (hz : z*z=z) (ha : 2*a = 2*z-(1-w)) (hb : 2*b = 2*w-(1-z)) :
    (3*z-2)*(2*(2*a-b)) = 2 := by
  have h : 2*(2*a-b) = 3*z-1 := by
    rw [mul_sub, ha,hb]
    noncomm_ring
  rw [h]
  calc
    _ = 9 * (z*z) - 9*z + 2 := by noncomm_ring
    _ = 2 := by rw [hz]; noncomm_ring

theorem gradient (t l : ℝ) (hl : 4*l=2-t-t^2) :
    1-t*(1-(1-t)/2)-2*l=0 := by linarith

theorem vanish {R : Type*} [Ring R] (p b x y : R)
    (hx : x = b*x+y) (hu : p*b=0) (hy : p*y=0) : p*x=0 := by
  calc
    p*x = p*(b*x+y) := congrArg (p*·) hx
    _ = 0 := by rw [mul_add,← mul_assoc,hu,hy,zero_mul,add_zero]

theorem escape (q f a b j : ℝ)
    (h : q < 1/4000-j*f) (hl : a/1500-300000*(f+b) ≤ q)
    (ha : 0 ≤ a) (hb : b ≤ 1) : (j-300000)*f ≤ 300001 := by linarith

theorem payment (r n q c : ℝ)
    (hn : 0 ≤ n)
    (h1 : 1 ≤ 2*r+7*n) (h2 : r/1500 ≤ q) (h3 : n/250 ≤ c) :
    1/3000 ≤ q+c := by linarith

#print axioms traceExclusion
#print axioms selector
#print axioms gradient
#print axioms vanish
#print axioms escape
#print axioms payment
end LocalColumn
