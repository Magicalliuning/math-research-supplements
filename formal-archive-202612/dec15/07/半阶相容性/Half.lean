import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

namespace Half
variable {R : Type} [CommRing R] [CharP R 2]

theorem twoZero : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
theorem twice (x : R) : x+x=0 := by rw [←two_mul,twoZero,zero_mul]
omit [CharP R 2] in
theorem cube {w : R} (hw : 1+w+w^2=0) : w^3=1 := by
  linear_combination (w-1)*hw
omit [CharP R 2] in
theorem four {w : R} (hw : 1+w+w^2=0) : w^4=w := by
  rw [show 4=3+1 by decide,pow_succ,cube hw,one_mul]

theorem binaryTrace {w i j : R} (hw : 1+w+w^2=0)
    (hi : i^2=i) (hj : j^2=j) :
    (i*w^2+j*w)+(i*w^2+j*w)^2=i+j := by
  rw [add_pow_char,mul_pow,mul_pow,hi,hj,←pow_mul,four hw]
  linear_combination (norm := (ring_nf; simp [twoZero])) (i+j)*hw

theorem combine {w u s A D B e k f g t : R} (hw : 1+w+w^2=0)
    (hB : B=A+D^2+(s+w)*D)
    (hF : 1+e+w*A+D+w^2*(u+s)+f=0)
    (hG : 1+k+D+w^2*u+s+s*D+g=0)
    (hQ : w^2+B+u+w^2*s+t=0) :
    t+w^2*f+g+1+k+w^2*e+D^2=0 := by
  linear_combination (norm := (ring_nf; simp [twoZero]))
    w^2*hF + hG + hQ - hB - (u+s+D)*hw - A*cube hw - (u+s)*(four hw)

theorem squareStep {w u s D k g : R} (hw : 1+w+w^2=0)
    (hs : u^2=s) (hz : s^2=0)
    (hG : 1+k+D+w^2*u+s+s*D+g=0) :
    D^2=1+k^2+w*s+g^2 := by
  have h := congrArg (fun v : R => v^2) hG
  change (1+k+D+w^2*u+s+s*D+g)^2=(0:R)^2 at h
  simp only [add_pow_char,mul_pow,hs,hz,zero_mul,add_zero,one_pow,
    zero_pow (by decide : 2 ≠ 0),←pow_mul,four hw] at h
  linear_combination (norm := (ring_nf; simp [twoZero])) h

theorem joint {w u s A D B i j f g t : R} (hw : 1+w+w^2=0)
    (hs : u^2=s) (hz : s^2=0) (hi : i^2=i) (hj : j^2=j)
    (hB : B=A+D^2+(s+w)*D)
    (hF : 1+(i+j)+w*A+D+w^2*(u+s)+f=0)
    (hG : 1+(i*w^2+j*w)+D+w^2*u+s+s*D+g=0)
    (hQ : w^2+B+u+w^2*s+t=0) :
    t+w^2*f+g+g^2=w*(i+j+s) := by
  have h := combine hw hB hF hG hQ
  have h2 := squareStep hw hs hz hG
  linear_combination (norm := (ring_nf; simp [twoZero]))
    h - h2 - binaryTrace hw hi hj - (i+j)*hw

theorem gather {w h f p q r : R} (hf : w^2*f=(1+p)*h)
    (hq : w^2*q+r=0) (hz : r^2=0) :
    w^2*(f+q)+(h+r)+(h+r)^2=h^2+p*h := by
  rw [add_pow_char,hz]
  linear_combination (norm := (ring_nf; simp [twoZero])) hf+hq

theorem artinSchreier {c w : R} (hw : 1+w+w^2=0) (hc : c^2+c=w) :
    c^4=c+1 := by
  have h : c^2=w+c := by
    linear_combination (norm := (ring_nf; simp [twoZero])) hc
  rw [show 4=2*2 by decide,pow_mul,h,add_pow_char,h]
  linear_combination (norm := (ring_nf; simp [twoZero])) hw

theorem oddOrbit {c : R} (hc : c^4=c+1) (k : Nat) :
    c^(4^(2*k+1))=c+1 := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    have h : (c+1)^4=c := by
      rw [show 4=2*2 by decide, pow_mul,add_pow_char,add_pow_char,←pow_mul,
        show 2*2=4 by decide,hc,one_pow,one_pow,add_assoc,twice,add_zero]
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,pow_succ 4,pow_succ 4,
      pow_mul,pow_mul,ih,h,hc]

theorem shifted {a w : R} (hw : 1+w+w^2=0)
    (ha : 1+a+w^2*a^8+a^16=0) :
    (a+w^2)^16 = (a+w^2)+w^2*(a+w^2)^8 := by
  have h8 : ∀ t u : R, (t+u)^8=t^8+u^8 := by
    intro t u
    rw [show 8=2*2*2 by decide]
    simp only [pow_mul,add_pow_char]
  have h16 : ∀ t u : R, (t+u)^16=t^16+u^16 := by
    intro t u
    rw [show 16=8*2 by decide,pow_mul,h8,add_pow_char,←pow_mul,←pow_mul]
  have h8' : (w^2)^8=w := by
    rw [←pow_mul,show 2*8=4*4 by decide,pow_mul,four hw,four hw]
  have h16' : (w^2)^16=w^2 := by rw [show 16=8*2 by decide,pow_mul,h8']
  rw [h16,h8,h8',h16']
  linear_combination (norm := (ring_nf; simp [twoZero])) ha - cube hw

theorem orbitRec {a w : R} (hw : 1+w+w^2=0)
    (ha : a^16=a+w^2*a^8) :
    a^256=a^64+a := by
  have h8 := congrArg (fun t : R => t^8) ha
  change (a^16)^8=(a+w^2*a^8)^8 at h8
  have sq (x y : R) : (x+y)^8=x^8+y^8 := by
    rw [show 8=2*2*2 by decide]
    simp only [pow_mul,add_pow_char]
  have hw8 : (w^2)^8=w := by
    rw [←pow_mul,show 2*8=4*4 by decide,pow_mul,four hw,four hw]
  rw [sq,mul_pow,hw8,←pow_mul,←pow_mul] at h8
  change a^128=a^8+w*a^64 at h8
  rw [show 256=128*2 by decide,pow_mul,h8,add_pow_char,mul_pow,←pow_mul,
    ←pow_mul]
  change a^16+w^2*a^128=a^64+a
  rw [ha,h8]
  linear_combination (norm := (ring_nf; simp [twoZero])) a^64*cube hw

theorem orbitFifteen (x : Nat → R) (h : ∀ i, x (i+4)=x (i+3)+x i) :
    x 15=x 0 := by
  have h11 : x 15=x 14+x 11 := h 11
  have h10 : x 14=x 13+x 10 := h 10
  have h9 : x 13=x 12+x 9 := h 9
  have h8 : x 12=x 11+x 8 := h 8
  have h6 : x 10=x 9+x 6 := h 6
  have h4 : x 8=x 7+x 4 := h 4
  have h3 : x 7=x 6+x 3 := h 3
  have h0 : x 4=x 3+x 0 := h 0
  linear_combination (norm := (ring_nf; simp [twoZero]))
    h11+h10+h9+h8+h6+h4+h3+h0

theorem collisionGap {d : ℚ} (hd : 0<d) (hh : d<2/3) :
    3*d<2 ∧ 3*d<3/2+d ∧ 3*d<2+2*d ∧ 3*d<4*d := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end Half

#print axioms Half.twoZero
#print axioms Half.twice
#print axioms Half.cube
#print axioms Half.four
#print axioms Half.binaryTrace
#print axioms Half.combine
#print axioms Half.squareStep
#print axioms Half.joint
#print axioms Half.gather
#print axioms Half.artinSchreier
#print axioms Half.oddOrbit
#print axioms Half.shifted
#print axioms Half.orbitRec
#print axioms Half.orbitFifteen
#print axioms Half.collisionGap
