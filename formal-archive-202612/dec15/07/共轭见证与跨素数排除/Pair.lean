import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.LinearCombination

namespace Pair
variable {K : Type} [Field K] [CharP K 2]
theorem twoZero : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
theorem twice (t : K) : t+t=0 := by rw [←two_mul,twoZero,zero_mul]
omit [CharP K 2] in
theorem cube {w : K} (hw : 1+w+w^2=0) : w^3=1 := by
  linear_combination (w-1)*hw
omit [CharP K 2] in
theorem four {w : K} (hw : 1+w+w^2=0) : w^4=w := by
  rw [show 4=3+1 by decide,pow_succ,cube hw,one_mul]

variable {w c y : K}
theorem d4 (hw : 1+w+w^2=0) (hc : c^2+c=w) : c^4=c+1 := by
  have h : c^2=w+c := by
    linear_combination (norm := (ring_nf; simp [twoZero])) hc
  rw [show 4=2*2 by decide,pow_mul,h,add_pow_char,h]
  linear_combination (norm := (ring_nf; simp [twoZero])) hw

theorem y2 (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    y^2=w^2*c := by
  rw [hy,add_pow_char,mul_pow]
  linear_combination (norm := (ring_nf; simp [twoZero])) w^2*hc + cube hw

theorem y4 (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    y^4=y+w := by
  rw [show 4=2*2 by decide,pow_mul,y2 hw hc hy,mul_pow,←pow_mul,
      show 2*2=4 by decide,four hw,hy]
  linear_combination (norm := (ring_nf; simp [twoZero])) w*hc+hw

theorem y5 (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    y^5=w := by
  rw [show 5=4+1 by decide,pow_succ,y4 hw hc hy,add_mul,←sq,y2 hw hc hy,hy]
  linear_combination (norm := (ring_nf; simp [twoZero])) (0:K)*hw

theorem y16 (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    y^16=y := by
  rw [show 16=4*4 by decide,pow_mul,y4 hw hc hy,
      show 4=2*2 by decide,pow_mul,add_pow_char,add_pow_char,←pow_mul,←pow_mul,
      show 2*2=4 by decide,y4 hw hc hy,four hw,add_assoc,twice,add_zero]

theorem bValue (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    1+y+w^2*y^8+y^16=y^4 := by
  rw [y16 hw hc hy,show 8=4*2 by decide,pow_mul,y4 hw hc hy,add_pow_char,
      y2 hw hc hy,hy]
  linear_combination (norm := (ring_nf; simp [twoZero])) (1+c)*four hw

theorem direction (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    1+w*y^4+w^2*y^8+y^16+y^8=0 := by
  rw [y16 hw hc hy,show 8=4*2 by decide,pow_mul,y4 hw hc hy,add_pow_char,
      y2 hw hc hy,hy]
  linear_combination (norm := (ring_nf; simp [twoZero])) (1+c)*four hw

theorem displacement (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    y^4+w+y+y^2+y^3+w^2*y^4+w*y^6=(c+1)^2 := by
  have h3 : y^2+y^3=c+w := by
    rw [show 3=2+1 by decide,pow_succ y 2,y2 hw hc hy,hy]
    linear_combination (norm := (ring_nf; simp [twoZero])) hc+c^2*cube hw
  have h6 : w*y^6=w^2+c := by
    rw [show 6=5+1 by decide,pow_succ,y5 hw hc hy,hy]
    linear_combination c*cube hw
  rw [h6,y4 hw hc hy,add_pow_char]
  have h4 : (4:K)=0 := by rw [show (4:K)=2+2 by ring,twice]
  linear_combination (norm := (ring_nf; simp [twoZero,h4])) h3-hc+w^2*hy+c*cube hw+hw+w*hw

theorem relative (hw : 1+w+w^2=0) (hc : c^2+c=w) (hy : y=1+w*c) :
    y*(c+1)=c+w := by
  rw [hy]
  linear_combination (norm := (ring_nf; simp [twoZero])) w*hc+hw

theorem dyad (c r : K) :
    c*(1+r)+c*(1+(r+1))=c := by
  linear_combination (norm := (ring_nf; simp [twoZero]))

omit [CharP K 2] in
theorem defect (t c u : K) (hc : c^2+c=w) (ht : t=c*u) :
    t^2+u*t=w*u^2 := by rw [ht]; linear_combination u^2*hc
end Pair

#print axioms Pair.twoZero
#print axioms Pair.twice
#print axioms Pair.cube
#print axioms Pair.four
#print axioms Pair.d4
#print axioms Pair.y2
#print axioms Pair.y4
#print axioms Pair.y5
#print axioms Pair.y16
#print axioms Pair.bValue
#print axioms Pair.direction
#print axioms Pair.displacement
#print axioms Pair.relative
#print axioms Pair.dyad
#print axioms Pair.defect
