import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace JointRoots
variable {K : Type} [Field K] [CharP K 2]

theorem twoZero : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2

theorem twice (x : K) : x+x=0 := by rw [← two_mul, twoZero, zero_mul]

omit [CharP K 2] in
theorem cube {w : K} (hw : 1+w+w^2=0) : w^3=1 := by
  linear_combination (w-1)*hw

def A (c x : K) := x^5+x+c
def R (w x : K) := x^4+x^3+x^2+w^2
def Q (w c x : K) := x^2+w*x+c+w^2

theorem divideA {w : K} (hw : 1+w+w^2=0) (c x : K) :
    A c x = (x+1)*R w x + Q w c x := by
  unfold A R Q
  linear_combination (norm := (ring_nf; simp [twoZero])) -x*hw

theorem reduceR {w r : K} (hw : 1+w+w^2=0) (hr : r^2+w*r+1=0) :
    R w r = r+w := by
  have h2 : r^2 = w*r+1 := by
    linear_combination (norm := (ring_nf; simp [twoZero])) hr
  have h3 : r^3 = w*r+w := by
    linear_combination (norm := (ring_nf; simp [twoZero])) (r+w)*h2+r*hw
  have h4 : r^4 = r+w := by
    linear_combination (norm := (ring_nf; simp [twoZero])) r*h3+w*h2+r*hw
  unfold R
  linear_combination (norm := (ring_nf; simp [twoZero])) h4 + h3 + h2 + hw

theorem productR {w c r s : K} (a : Fin 5 → K)
    (hw : 1+w+w^2=0) (hc : c ≠ 0)
    (hf : ∀ x, (∏ i, (x + a i)) = A c x)
    (hq : ∀ x, (x+r)*(x+s) = Q w c x) :
    (∏ i, R w (a i)) = R w r * R w s := by
  have ha (i : Fin 5) : A c (a i) = 0 := by
    rw [← hf]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (twice _)
  have eq (i : Fin 5) : (1 + a i) * R w (a i) = (r+a i)*(s+a i) := by
    rw [add_comm r,add_comm s,hq,add_comm (1:K)]
    have h := ha i
    rw [divideA hw] at h
    linear_combination (norm := (ring_nf; simp [twoZero])) h
  have hr : A c r = (r+1)*R w r := by
    rw [divideA hw,← hq,twice,zero_mul,add_zero]
  have hs : A c s = (s+1)*R w s := by
    rw [divideA hw,← hq,twice,mul_zero,add_zero]
  have he : A c 1 = c := by simp [A,twice]
  have j : (r+1)*(s+1) = c := by
    rw [add_comm r,add_comm s,hq]
    unfold Q
    linear_combination hw
  have p := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib, hf, hf, hf, he, hr, hs,
      mul_mul_mul_comm, j] at p
  exact mul_left_cancel₀ hc p

omit [CharP K 2] in
theorem productRoot {w c : K} (a : Fin 5 → K) (m : ℕ)
    (hf : ∀ x, (∏ i, (x + a i)) = A c x)
    (h : ∀ i, (a i)^m * (R w (a i))^4 = w) :
    c^m * (∏ i, R w (a i))^4 = w^5 := by
  have h0 : (∏ i, a i) = c := by simpa [A] using hf 0
  have p := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, h0, Finset.prod_const] at p
  simpa using p

omit [CharP K 2] in
theorem nonzero {w : K} (hw : 1+w+w^2=0) : w ≠ 0 := by intro h; simp [h] at hw

theorem excludeFirst {w r s : K} (a : Fin 5 → K) (k : ℕ)
    (hw : 1+w+w^2=0)
    (hf : ∀ x, (∏ i, (x+a i)) = A w x)
    (hq : ∀ x, (x+r)*(x+s) = Q w w x)
    (h : ∀ i, (a i)^(3*k+1) * (R w (a i))^4 = w) : False := by
  have he (x : K) : Q w w x = x^2+w*x+1 := by
    unfold Q
    linear_combination (norm := (ring_nf; simp [twoZero])) hw
  have hr : r^2+w*r+1=0 := by rw [← he, ← hq, twice, zero_mul]
  have hs : s^2+w*s+1=0 := by rw [← he, ← hq, twice, mul_zero]
  have hp := productR a hw (nonzero hw) hf hq
  have h1 : Q w w w = 1 := by rw [he, ← pow_two, twice, zero_add]
  rw [reduceR hw hr, reduceR hw hs,add_comm r,add_comm s,hq,h1] at hp
  have hu := productRoot a (3*k+1) hf h
  rw [hp, one_pow, mul_one, pow_succ, pow_mul, cube hw, one_pow, one_mul,
      show 5 = 3+2 by decide, pow_add, cube hw, one_mul] at hu
  rw [← hu, add_assoc, twice, add_zero] at hw
  exact one_ne_zero hw

theorem excludeSecond {w : K} (a : Fin 5 → K) (k : ℕ)
    (hw : 1+w+w^2=0)
    (hf : ∀ x, (∏ i, (x+a i)) = A (w^2) x)
    (h : ∀ i, (a i)^(3*k+1) * (R w (a i))^4 = w) : False := by
  have hq (x : K) : (x+0)*(x+w)=Q w (w^2) x := by
    unfold Q
    rw [add_assoc (x^2+w*x), twice, add_zero, add_zero]
    ring
  have hp := productR a hw (pow_ne_zero 2 (nonzero hw)) hf hq
  have h4 : w^4=w := by rw [show 4=3+1 by decide, pow_succ, cube hw, one_mul]
  have hr0 : R w 0=w^2 := by simp [R]
  have hrw : R w w = w^2 := by
    unfold R
    rw [h4, cube hw]
    linear_combination hw
  rw [hr0,hrw,← pow_add, show 2+2=4 by decide,h4] at hp
  have hu := productRoot a (3*k+1) hf h
  have h3 : (w^2)^3=1 := by rw [pow_right_comm, cube hw, one_pow]
  rw [hp,h4, pow_succ, pow_mul,h3,one_pow,one_mul,← pow_succ, cube hw,
      show 5 = 3+2 by decide, pow_add, cube hw, one_mul] at hu
  have hne := nonzero hw
  rw [← hu, add_comm (1:K) w, add_assoc, twice, add_zero] at hw
  exact hne hw

theorem noSmallFactor {c t : K} (hc : 1+c+c^2=0) (ha : A c t=0) (hf : t^16=t) :
    False := by
  unfold A at ha
  have hn : t ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 5 ≠ 0),zero_add,zero_add] at ha
    exact nonzero hc ha
  have ht : t^5 = t+c := by
    linear_combination (norm := (ring_nf; simp [twoZero])) ha
  have ht6 : t^6 = t^2+c*t := by rw [show 6=5+1 by decide, pow_succ, ht]; ring
  have ht8 : t^8 = t^4+c*t^3 := by rw [show 8=5+3 by decide, pow_add, ht]; ring
  have ht16 : t^16 = t^4+c*t^3+c^2*t^2+t := by
    rw [show 16=8*2 by decide, pow_mul, ht8, add_pow_char, mul_pow, ← pow_mul, ← pow_mul]
    change t^8+c^2*t^6=_
    rw [ht8, ht6]
    linear_combination t*(cube hc)
  have hsmall : t^2+c*t+c^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination hf - ht16
  have ht3 : t^3=1 := by
    linear_combination (t-c)*hsmall + cube hc
  rw [show 5=3+2 by decide, pow_add, ht3, one_mul] at ha
  have he : c = t^2+t := by
    linear_combination (norm := (ring_nf; simp [twoZero])) ha
  have hf2 : c^2=c := by
    rw [he,add_pow_char, ← pow_mul, show 2*2=3+1 by decide,pow_succ,ht3,one_mul,add_comm]
  rw [hf2,add_assoc,twice,add_zero] at hc
  exact one_ne_zero hc

theorem liftToA {w c t : K} (hw : 1+w+w^2=0)
    (h : (w*t)^10+w^8*(w*t)^2 = w*c^2) : A c t=0 := by
  rw [mul_pow, mul_pow, ← mul_assoc (w^8), ← pow_add,
    show 8+2=10 by decide, show 10=3*3+1 by decide, pow_succ, pow_mul, cube hw,
    one_pow, one_mul, ← mul_add] at h
  have hs := mul_left_cancel₀ (nonzero hw) h
  have hzero : (A c t)^2 = 0 := by
    unfold A
    rw [add_pow_char, add_pow_char, ← pow_mul]
    change t^10 + t^2 + c^2 = 0
    rw [hs,twice]
  exact eq_zero_of_pow_eq_zero hzero

theorem liftRoot {w t : K} (hw : 1+w+w^2=0) (k : ℕ)
    (h : (w*t)^(3*k+1+16)+w^4*(w*t)^(3*k+1+12)+w^8*(w*t)^(3*k+1+8)
      +(w*t)^(3*k+1)+1 = 0) : t^(3*k+1)*(R w t)^4 = w := by
  have hm : w^(3*k+1)=w := by rw [pow_succ,pow_mul,cube hw,one_pow,one_mul]
  have hp (r s : ℕ) : w^(3*r+s)=w^s := by rw [pow_add,pow_mul,cube hw,one_pow,one_mul]
  have h4 : w^4=w := by simpa only [pow_one] using hp 1 1
  have h8 : w^8=w^2 := hp 2 2
  have h12 : w^12=1 := by rw [show 12=3*4 by decide,pow_mul,cube hw,one_pow]
  have h16 : w^16=w := by simpa only [pow_one] using hp 5 1
  rw [pow_add (w*t) (3*k+1) 16, pow_add (w*t) (3*k+1) 12, pow_add (w*t) (3*k+1) 8, mul_pow, mul_pow,
    mul_pow, mul_pow, hm, h4, h8, h12, h16] at h
  have hf (x y : K) : (x+y)^4=x^4+y^4 := add_pow_char_pow x y 2 2
  unfold R
  simp only [hf, ← pow_mul]
  change t^(3*k+1) * (t^16+t^12+t^8+w^8) = w
  rw [h8]
  linear_combination (norm := (ring_nf; simp [twoZero])) w*h -
    (t^(3*k+1)*(t^16+t^12+t^8))*(cube hw) - t^(3*k+1)*t^8*w^3*(cube hw)

theorem zeroBranch {t : K} (h : A 0 t = 0) : t = 0 ∨ t = 1 := by
  have he : t * (t-1)^4 = 0 := by
    unfold A at h
    have hf : (t-1)^4 = t^4-1 := sub_pow_char_pow t 1 2 |>.trans (by simp)
    rw [hf]
    linear_combination (norm := (ring_nf; simp [twoZero])) h
  rcases mul_eq_zero.mp he with he|he
  · exact Or.inl he
  exact Or.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he))

theorem cubicImpossible {t w : K} (hw : 1+w+w^2=0) (m : ℕ)
    (hc : t^3+t^2+1=0) (hh : t^m*(R w t)^4=w) : False := by
  have h3 : t^3 = t^2+1 := by
    linear_combination (norm := (ring_nf; simp [twoZero])) hc
  have h4 : t^4 = t^2+t+1 := by linear_combination (t+1)*h3
  have h8 : t^8 = t := by
    rw [show 8 = 4*2 by decide, pow_mul, h4, add_pow_char, add_pow_char, ← pow_mul]
    change t^4+t^2+1^2=t
    linear_combination (norm := (ring_nf; simp [twoZero])) h4
  have hw8 : w^8=w^2 := by rw [show 8=3*2+2 by decide,pow_add,pow_mul,cube hw,one_pow,one_mul]
  have hr : R w t = t^2+t+w^2 := by
    unfold R
    linear_combination (norm := (ring_nf; simp [twoZero])) h4+h3
  have hf (a b : K) : (a+b)^4 = a^4+b^4 := add_pow_char_pow a b 2 2
  rw [hr,hf,hf, ← pow_mul, ← pow_mul] at hh
  have hp : t^8+t^4+w^8=t^2+w := by
    rw [h8,h4,hw8]
    linear_combination (norm := (ring_nf; simp [twoZero])) hw
  rw [hp] at hh
  have hf8 (a b : K) : (a+b)^8 = a^8+b^8 := add_pow_char_pow a b 2 3
  have hj := congrArg (fun x => x^8) hh
  change (t^m*(t^2+w))^8=w^8 at hj
  rw [mul_pow,hf8,pow_right_comm t m 8,pow_right_comm t 2 8,h8,hw8] at hj
  have ht : t^m=1 := by
    linear_combination (norm := (ring_nf; simp [twoZero])) -hh - hj + (t^m-1)*hw
  rw [ht,one_mul] at hh
  have hz : t^2=0 := by linear_combination hh
  have ht0 := eq_zero_of_pow_eq_zero hz
  simp [ht0] at hc

theorem oneBranch {t w : K} (hw : 1+w+w^2=0) (k : ℕ)
    (ha : A 1 t=0) (hh : t^(3*k+1)*(R w t)^4=w) : w*t=1 := by
  have hp : (1+t+t^2)*(t^3+t^2+1)=0 := by
    unfold A at ha
    linear_combination (norm := (ring_nf; simp [twoZero])) ha
  rcases mul_eq_zero.mp hp with ht|ht
  · have hm : t^(3*k+1)=t := by rw [pow_succ,pow_mul,cube ht,one_pow,one_mul]
    have hr : R w t = w^2 := by
      unfold R
      rw [show 4=3+1 by decide, pow_succ, cube ht,one_mul]
      linear_combination ht
    have hw8 : w^8=w^2 := by rw [show 8=3*2+2 by decide,pow_add,pow_mul,cube hw,one_pow,one_mul]
    rw [hm,hr,← pow_mul,hw8] at hh
    linear_combination w^2*hh - (t*w-1)*(cube hw)
  exact False.elim (cubicImpossible hw _ ht hh)

-- A binary row flip at order n-18 changes the constant by the primitive cube root.
theorem toggle {w : K} (hw : 1+w+w^2=0) (b : K) :
    b^2=b → (b+w)^2 ≠ b+w := by
  intro hb h
  rw [add_pow_char, hb] at h
  have he := add_left_cancel h
  rw [he,add_assoc,twice,add_zero] at hw
  exact one_ne_zero hw

theorem baseDigits :
    Nat.choose 28 4 % 4 = 3 ∧ Nat.choose 28 8 % 4 = 1 ∧
    Nat.choose 28 16 % 4 = 3 ∧ Nat.choose 8 4 % 4 = 2 ∧
    Nat.choose 16 8 % 4 = 2 ∧ Nat.choose 16 4 % 4 = 0 := by
  norm_num [Nat.choose]

theorem endpointIdentity {S : Type} [CommRing S] (x d e : S)
    (hx : 1+x+x^2=0) :
    3+(1+2*x^2)*x^2+(1-2*d)*x+2*e*(1+x^2) = -2*(x^2+(d+e)*x) := by
  have hx3 : x^3=1 := by linear_combination (x-1)*hx
  have hx4 : x^4=x := by rw [show 4=3+1 by decide, pow_succ,hx3,one_mul]
  linear_combination 2*hx4 + (3+2*e)*hx

theorem gridCorrection (w d e g q : K)
    (he : e = d+g*q) : w^2+(d+e)*w+g*(1+q*w) = w^2+g := by
  rw [he]
  ring_nf
  simp [twoZero]

theorem gridImpossible {w : K} (hw : 1+w+w^2=0) (g : K)
    (hg : g^2=g) : (w^2+g)^2 ≠ w^2+g := by
  intro h
  have h4 : w^4=w := by rw [show 4=3+1 by decide, pow_succ, cube hw, one_mul]
  rw [add_pow_char, hg, ← pow_mul, h4] at h
  have he := add_right_cancel h
  rw [← he,add_assoc,twice,add_zero] at hw
  exact one_ne_zero hw

end JointRoots

#print axioms JointRoots.twoZero
#print axioms JointRoots.twice
#print axioms JointRoots.cube
#print axioms JointRoots.divideA
#print axioms JointRoots.reduceR
#print axioms JointRoots.productR
#print axioms JointRoots.productRoot
#print axioms JointRoots.nonzero
#print axioms JointRoots.excludeFirst
#print axioms JointRoots.excludeSecond
#print axioms JointRoots.noSmallFactor
#print axioms JointRoots.liftToA
#print axioms JointRoots.liftRoot
#print axioms JointRoots.zeroBranch
#print axioms JointRoots.cubicImpossible
#print axioms JointRoots.oneBranch
#print axioms JointRoots.toggle
#print axioms JointRoots.baseDigits
#print axioms JointRoots.endpointIdentity
#print axioms JointRoots.gridCorrection
#print axioms JointRoots.gridImpossible
