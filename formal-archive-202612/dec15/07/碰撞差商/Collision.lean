import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

namespace Collision

-- A finite nonarchimedean sum of small terms cannot cancel a larger one.
theorem noCancel {K ι : Type} [AddCommGroup K] (small : K → Prop)
    (hz : small 0) (ha : ∀ x y, small x → small y → small (x+y))
    (hn : ∀ x, small x → small (-x)) (s : Finset ι) (f : ι → K) (a : K)
    (hb : ¬ small a) (hf : ∀ i ∈ s, small (f i)) : a + ∑ i ∈ s, f i ≠ 0 := by
  classical
  have hs : small (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ha _ _ (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  intro h
  exact hb ((eq_neg_of_add_eq_zero_left h).symm ▸ hn _ hs)

theorem gapBelow {q i d b g : ℚ}
    (hg : 0 < g) (hbig : q ≤ 2*g) (hi : 0 < i) (hiq : i < q)
    (hb : 1 ≤ b) (hd : d*g < 1)
    (hcases : q-i ≤ g ∨ 2 ≤ b) : (q-i)*d < b := by
  have hs := mul_lt_mul_of_pos_left hd (sub_pos.mpr hiq)
  apply lt_of_mul_lt_mul_right _ hg.le
  rcases hcases with h | h
  · have h1 := mul_le_mul_of_nonneg_right hb hg.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_right h hg.le
    linarith

theorem gapEquality {q i d b g : ℚ}
    (hg : 0 < g) (hbig : q ≤ 2*g) (hi : 0 < i)
    (hb : 1 ≤ b) (hd : d*g = 1)
    (hcases : q-i ≤ g ∨ 2 ≤ b) (htie : (q-i)*d ≤ b)
    (hrev : b ≤ (q-i)*d) : q-i=g ∧ b=1 := by
  have he : b*g=q-i := by rw [le_antisymm hrev htie, mul_assoc, hd, mul_one]
  rcases hcases with h | h
  · have h1 := mul_le_mul_of_nonneg_right hb hg.le
    have hy : b*g=1*g := by linarith
    exact ⟨by linarith, mul_right_cancel₀ hg.ne' hy⟩
  · have h1 := mul_le_mul_of_nonneg_right h hg.le
    exfalso
    linarith

theorem dyadicThreshold {d : ℚ} (hd : 0 < d) (h : d < 1/2) :
    3*d < 2 ∧ 3*d < 1+d ∧ 3*d < 2+2*d ∧ 3*d < 4*d := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem quarterGap {d : ℚ} (hh : d < 1/2)
    (he : 1 + 2*d ≤ 4*d) : False := by linarith

section CharTwo
variable {K : Type} [Field K] [CharP K 2]

theorem twoZero : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2

theorem twice (x : K) : x+x=0 := by rw [← two_mul,twoZero,zero_mul]

omit [CharP K 2] in
theorem cube {w : K} (hw : 1+w+w^2=0) : w^3=1 := by
  linear_combination (w-1)*hw

theorem parity {w d : K} (hw : 1+w+w^2=0) (hd : d^2=d)
    (h : (w^2 + d*w)^2=w^2+d*w) : d=1 := by
  have h4 : w^4=w := by rw [show 4=3+1 by decide,pow_succ,cube hw,one_mul]
  rw [add_pow_char,mul_pow,hd,← pow_mul,h4] at h
  linear_combination (norm := (ring_nf; simp [twoZero])) h - (d-1)*hw

theorem twoSums {w x y : K} (hw : 1+w+w^2=0) (hx : x^2=x) (hy : y^2=y)
    (h : x*w+y=0) : x=0 ∧ y=0 := by
  have hsq := congrArg (fun a => a^2) h
  change (x*w+y)^2 = (0:K)^2 at hsq
  rw [add_pow_char, mul_pow, hx, hy, zero_pow (by decide : 2 ≠ 0)] at hsq
  have h0 : x=0 := by linear_combination (norm := (ring_nf; simp [twoZero])) x*hw-h-hsq
  exact ⟨h0, by simpa [h0] using h⟩

theorem parityRule {w θ p q r : K} (hw : 1+w+w^2=0)
    (hθ : θ^2=θ) (hp : p^2=p) (hq : q^2=q) (hr : r^2=r)
    (hb : (w^2+(θ+p+q+r)*w)^2=w^2+(θ+p+q+r)*w)
    (ha : θ+p*w+q*w^2+r=0) : p=1 ∧ q=1 ∧ r=1+θ := by
  have hd : (θ+p+q+r)^2=(θ+p+q+r) := by
    rw [add_pow_char,add_pow_char,add_pow_char,hp,hq,hr,hθ]
  have h1 := parity hw hd hb
  have hxy : (p+q)*w+(θ+q+r)=0 := by
    linear_combination (norm := (ring_nf; simp [twoZero])) ha + q*hw
  have hx : (p+q)^2=(p+q) := by rw [add_pow_char,hp,hq]
  have hy : (θ+q+r)^2=(θ+q+r) := by rw [add_pow_char,add_pow_char,hθ,hq,hr]
  obtain ⟨hu,hv⟩ := twoSums hw hx hy hxy
  have hP : p=1 := by linear_combination h1-hv
  have hQ : q=1 := by linear_combination (norm := (ring_nf; simp [twoZero])) hu-hP
  exact ⟨hP,hQ,by linear_combination (norm := (ring_nf; simp [twoZero])) hv-hQ⟩

theorem endpointReject {w θ p q r : K} (hw : 1+w+w^2=0)
    (hθ : θ^2=θ) (hp : p^2=p) (hq : q^2=q) (hr : r^2=r)
    (hb : (w^2+(θ+p+q+r)*w)^2=w^2+(θ+p+q+r)*w)
    (ha : θ+p*w+q*w^2+r=0) (miss : p=0 ∨ q=0) : False := by
  obtain ⟨hp1,hq1,_⟩ := parityRule hw hθ hp hq hr hb ha
  simp [hp1,hq1] at miss

theorem binaryOne {w d : K} (hw : 1+w+w^2=0) (hd : d^2=d)
    (h : (w^2 + d*w)^2=w^2+d*w) : w^2+d*w=1 := by
  rw [parity hw hd h,one_mul]
  linear_combination (norm := (ring_nf; simp [twoZero])) hw

omit [CharP K 2] in
theorem squareDirection (t : K) : (t^8+1)*t^2=t^10+t^2 := by ring

theorem firstCollision {a g : K} (h : (g+1)^2*a=0) (hg : g ≠ 1) : a=0 := by
  have hn : g+1 ≠ 0 := by
    intro he
    apply hg
    linear_combination (norm := (ring_nf; simp [twoZero])) he
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hn)

omit [CharP K 2] in
theorem centralCollision {a g : K} (h : g^2*a=0) (hg : g ≠ 0) : a=0 :=
  (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hg)

theorem zeroDirection {a g b : K} (h : g^2*a+b=0) : b=g^2*a := by
  linear_combination (norm := (ring_nf; simp [twoZero])) h

theorem mixedClass {w : K} (hw : 1+w+w^2=0) : w*w ≠ w ∧ w*w ≠ 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  refine ⟨fun h => ?_,mul_ne_zero hw0 hw0⟩
  rw [pow_two, h, add_assoc, twice, add_zero] at hw
  exact one_ne_zero hw

omit [CharP K 2] in
theorem sameClass (w : K) (i j : K) (he : i=j) (hj : j ≠ 0) :
    i/j*w=w := by rw [he,div_self hj,one_mul]

theorem freeRow {w θ : K} (hw : 1+w+w^2=0) (hd : θ^2=θ)
    (h : (w^2+θ*w)^2=w^2+θ*w) : θ=1 ∧ w^2+θ*w=1 :=
  ⟨parity hw hd h, binaryOne hw hd h⟩

omit [CharP K 2] in
theorem direction {w : K} (hw : 1+w+w^2=0) : (w^4)⁻¹=w^2 := by
  have h : w^4*w^2=1 := by
    rw [← pow_add,show 4+2=3*2 by decide,pow_mul,cube hw,one_pow]
  exact inv_eq_of_mul_eq_one_right h

end CharTwo

theorem sharedBit (k d : ℕ) (hk : 16 ≤ k) :
    (1+k*(2*d+1)) % (2*k) = k+1 ∧ (13*(1+k*(2*d+1))) % (2*k) = k+13 := by
  have h1 : 1+k*(2*d+1) = (k+1) + 2*k*d := by ring
  have h2 : 13*(1+k*(2*d+1)) = (k+13) + 2*k*(13*d+6) := by ring
  constructor
  · rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  · rw [h2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

-- vbound x r means v(x) is at least r. strict x r means v(x) > r.
theorem dyadicCollision {K : Type} [CommRing K]
    (vbound strict : K → ℚ → Prop)
    (mulB : ∀ x y a b, vbound x a → vbound y b → vbound (x*y) (a+b))
    (up : ∀ x a b, vbound x a → b < a → strict x b)
    (addS : ∀ x y a, strict x a → strict y a → strict (x+y) a)
    (d c₁ c₂ c₃ c₄ tail : K) (s : ℚ) (hs : 0 < s)
    (hd : vbound d s) (h1 : vbound c₁ 2) (h2 : vbound c₂ 1)
    (h3 : vbound c₃ 2) (h4 : ¬ strict (c₄*d^3) (3*s)) (ht : vbound tail (4*s))
    (hzero : c₄*d^3 = c₁ + c₂*d + c₃*d^2 + tail) : 1/2 ≤ s := by
  by_contra! h
  obtain ⟨a,b,c,e⟩ := dyadicThreshold hs h
  have hdd : vbound (d^2) (2*s) := by rw [pow_two,two_mul]; exact mulB _ _ _ _ hd hd
  apply h4
  rw [hzero]
  exact addS _ _ _ (addS _ _ _ (addS _ _ _ (up _ _ _ h1 a)
    (up _ _ _ (mulB _ _ _ _ h2 hd) b)) (up _ _ _ (mulB _ _ _ _ h3 hdd) c))
    (up _ _ _ ht e)

theorem fourthGap {s : ℚ} (hlt : s < 1/2)
    (hcase : 4*s = 1 ∨ 1+2*s ≤ 4*s) : s=1/4 := by
  rcases hcase with h|h
  · linarith
  · exact False.elim (quarterGap hlt h)

theorem freeRowDepth (s : ℚ) (h : 2*s=1/2) : s=1/4 := by linarith

theorem binaryResidues : (7:ℕ)^16 % 128=1 ∧ (7:ℕ)^15 % 128=55 ∧
    4*55=220 ∧ 128%3=2 := by decide

end Collision

#print axioms Collision.noCancel
#print axioms Collision.gapBelow
#print axioms Collision.gapEquality
#print axioms Collision.dyadicThreshold
#print axioms Collision.quarterGap
#print axioms Collision.twoZero
#print axioms Collision.twice
#print axioms Collision.cube
#print axioms Collision.parity
#print axioms Collision.twoSums
#print axioms Collision.parityRule
#print axioms Collision.endpointReject
#print axioms Collision.binaryOne
#print axioms Collision.squareDirection
#print axioms Collision.firstCollision
#print axioms Collision.centralCollision
#print axioms Collision.zeroDirection
#print axioms Collision.sharedBit
#print axioms Collision.dyadicCollision
#print axioms Collision.fourthGap
#print axioms Collision.mixedClass
#print axioms Collision.sameClass
#print axioms Collision.freeRow
#print axioms Collision.direction
#print axioms Collision.freeRowDepth
#print axioms Collision.binaryResidues
