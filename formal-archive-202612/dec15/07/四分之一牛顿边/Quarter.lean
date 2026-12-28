import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

namespace Quarter

section Formal
variable {R : Type} [CommRing R]

theorem subtractSquares (s r d : R) (h : r=s+2*d) :
    r^2-s^2=4*(s*d+d^2) := by rw [h]; ring

theorem scaledDisplacements {R : Type} [Field R] [CharZero R]
    (s r a b d z : R) (h : r=s+2*d)
    (hs : s^2=2*z^2+2*z*s+4*a) (hr : r^2=2*z^2+2*z*r+4*b) :
    b=a+s*d+d^2-z*d := by
  linear_combination (hs - hr + subtractSquares s r d h)/4 - z*h/2

theorem endpointF (z s r d a e : R)
    (hz : 1+z+z^2=0) (hr : r=s+2*d) (hs : s^2=2*z^2+2*z*s+4*a) :
    6+4*e + 2*z*s + z*s^2 - 4*z^2 + 2*r =
        4*(2+e-z^2+z*a+d) := by
  linear_combination 2*(z-1+s)*hz + 2*hr + z*hs

theorem endpointG (z s r d i j : R) (hr : r=s+2*d) :
    4*(i*z^2+j*z) + 2*s + 2*s^2 + 2*r + 2*r*s =
        4*(i*z^2+j*z+d+s+s^2+d*s) := by
  rw [hr]
  ring

theorem edge (z r b : R) (hz : 1+z+z^2=0) :
    3+z+2+z*r+3*(z^2+z*r+2*b) = 2*(1-z+3*b+2*z*r) := by
  linear_combination 3*hz

theorem edgeCollect (z s r q : R) :
    3+z+z*s^2+r+(1+z)*r+(3+r)*q+r*q =
      3+z+z*s^2+z*r+3*q+2*r*(1+q) := by ring

theorem quarterMatch (s r z : R) :
    (r^2-2*z^2-2*z*r) - (s^2-2*z^2+2*z^2*r+2*z*s*z^2)
      = (r-s)^2+2*(s-z-z^2)*(r-s)-2*s*z*(1+z+z^2) := by ring

end Formal

section Residue
variable {K : Type} [Field K] [CharP K 2]
theorem twoZero : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2

theorem twice (x : K) : x+x=0 := by rw [←two_mul,twoZero,zero_mul]

omit [CharP K 2] in
theorem cube {w : K} (hw : 1+w+w^2=0) : w^3=1 := by
  linear_combination (w-1)*hw

theorem binaryTrace {w i j : K} (hw : 1+w+w^2=0)
    (hi : i^2=i) (hj : j^2=j) :
    (i*w^2+j*w)+(i*w^2+j*w)^2=i+j := by
  have h4 : w^4=w := by rw [show 4=3+1 by decide,pow_succ,cube hw,one_mul]
  rw [add_pow_char,mul_pow,mul_pow,hi,hj,←pow_mul,h4]
  linear_combination (norm := (ring_nf; simp [twoZero])) (i+j)*hw

theorem yStrict {w : K} (hw : 1+w+w^2=0) :
    1+w^2+1+1+w=0 := by
  linear_combination (norm := (ring_nf; simp [twoZero])) hw

theorem frobeniusTrace {w e f a b d t : K} (hw : 1+w+w^2=0)
    (hF : w^2+e+w*a+d+f=0) (hQ : w^2+b+t=0) (hd : b=a+d^2+w*d) :
    t=1+w^2*e+w^2*f+d+d^2 := by
  linear_combination (norm := (ring_nf; simp [twoZero]))
    hQ - hd - w^2*hF + (w+a)*(cube hw) - (1+d)*hw

theorem joint {w i j f g t a b d : K} (hw : 1+w+w^2=0)
    (hi : i^2=i) (hj : j^2=j)
    (hF : w^2+(i+j)+w*a+d+f=0) (hG : d+i*w^2+j*w+g=0)
    (hQ : w^2+b+t=0) (hd : b=a+d^2+w*d) :
    t=1+w*(i+j)+w^2*f+g+g^2 := by
  have h := frobeniusTrace hw hF hQ hd
  have hd' : d = i*w^2+j*w+g := by
    linear_combination (norm := (ring_nf; simp [twoZero])) hG
  rw [hd',add_pow_char] at h
  linear_combination (norm := (ring_nf; simp [twoZero]))
    h + binaryTrace hw hi hj + (i+j)*hw

theorem offsetNe {w i j : K} (hw : 1+w+w^2=0)
    (hi : i^2=i) (hj : j^2=j) : 1+w*(i+j)≠0 := by
  intro h
  have hh : w*(i+j)=1 := by
    linear_combination (norm := (ring_nf; simp [twoZero])) h
  have hy : (i+j)^2=i+j := by rw [add_pow_char,hi,hj]
  have h2 := congrArg (fun x => x^2) hh
  change (w*(i+j))^2=1^2 at h2
  rw [mul_pow,hy,one_pow,pow_two w,mul_assoc,hh,mul_one] at h2
  rw [h2,one_pow,twice,zero_add] at hw
  exact one_ne_zero hw

theorem obstruction {w i j a b d : K} (hw : 1+w+w^2=0)
    (hi : i^2=i) (hj : j^2=j)
    (hF : w^2+(i+j)+w*a+d+0=0) (hG : d+i*w^2+j*w+0=0)
    (hQ : w^2+b+0=0) (hd : b=a+d^2+w*d) : False := by
  have h := joint hw hi hj hF hG hQ hd
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  exact offsetNe hw hi hj h.symm
end Residue

theorem slopes (s : ℚ) (hs : s < 1) (h : 1+s ≤ 2*s) : False := by linarith

end Quarter

#print axioms Quarter.subtractSquares
#print axioms Quarter.scaledDisplacements
#print axioms Quarter.endpointF
#print axioms Quarter.endpointG
#print axioms Quarter.edge
#print axioms Quarter.edgeCollect
#print axioms Quarter.quarterMatch
#print axioms Quarter.twoZero
#print axioms Quarter.twice
#print axioms Quarter.cube
#print axioms Quarter.binaryTrace
#print axioms Quarter.yStrict
#print axioms Quarter.frobeniusTrace
#print axioms Quarter.joint
#print axioms Quarter.offsetNe
#print axioms Quarter.obstruction
#print axioms Quarter.slopes
