import Mathlib

/-! Local checks for the reciprocal encoding. Rational tails are evaluated
at the 3-adic place. No finite cutoff is used for the digit step. -/
namespace A402459.SharedOrder

theorem reciprocal (x y Q : ℚ) (h : 2*(y^2-x^2)=Q) (hq : Q ≠ 0) :
    (y-x)/(y+x)+(y+x)/(y-x) = 2+8*(x^2/Q) := by
  have hp : y+x ≠ 0 := by
    intro hh
    apply hq
    linear_combination 2*(y-x)*hh - h
  have hm : y-x ≠ 0 := by
    intro hh
    apply hq
    linear_combination 2*(y+x)*hh - h
  field_simp
  ring_nf at h ⊢
  grind

theorem init (r s r' s' A B A' B' h : ℚ)
    (h₁ : s=h+8*A) (h₂ : s'=h+8*A')
    (h₃ : r=2-h+8*B) (h₄ : r'=2-h+8*B')
    (hu : r*s=1) (hv : r'*s'=1) : r*(A-A')+s'*(B-B')=0 := by
  linear_combination (hu-hv-r*h₁+r*h₂-s'*h₃+s'*h₄)/8

theorem unit_digit (r d : ℚ) (hr : padicNorm 3 r=1)
    (hd : d = -1 ∨ d=0 ∨ d=1) (hs : padicNorm 3 (r*d) < 1) :
    d=0 := by
  rcases hd with hh|hh|hh
  · rw [hh,mul_neg_one,padicNorm.neg,hr] at hs
    exact (lt_irrefl _ hs).elim
  · exact hh
  · rw [hh,mul_one,hr] at hs
    exact (lt_irrefl _ hs).elim

theorem step (r s X Y X' Y' d e : ℚ)
    (hr : padicNorm 3 r=1) (hs : padicNorm 3 s=1)
    (hx : padicNorm 3 X' ≤ 1) (hy : padicNorm 3 Y' ≤ 1)
    (hd : d = -1 ∨ d=0 ∨ d=1) (he : e = -1 ∨ e=0 ∨ e=1)
    (hdis : d=0 ∨ e=0)
    (h₁ : X=3*X'-d) (h₂ : Y=3*Y'-e) (h : r*X+s*Y=0) :
    d=0 ∧ e=0 ∧ r*X'+s*Y'=0 := by
  have hc : r*d+s*e=3*(r*X'+s*Y') := by
    linear_combination r*h₁+s*h₂-h
  have h₃ : padicNorm 3 3 = 1/3 := by
    simpa using (padicNorm.padicNorm_p_of_prime (p:=3))
  have hb : padicNorm 3 (r*X'+s*Y') ≤ 1 := by
    apply padicNorm.nonarchimedean.trans
    rw [padicNorm.mul,padicNorm.mul,hr,hs,one_mul,one_mul]
    exact max_le hx hy
  have hsmall : padicNorm 3 (r*d+s*e) < 1 := by
    rw [hc,padicNorm.mul,h₃]
    linarith
  have hz : d=0 ∧ e=0 := by
    rcases hdis with z|z
    · rw [z,mul_zero,zero_add] at hsmall
      exact ⟨z,unit_digit s e hs he hsmall⟩
    · rw [z,mul_zero,add_zero] at hsmall
      exact ⟨unit_digit r d hr hd hsmall,z⟩
  rw [hz.1,hz.2,mul_zero,mul_zero] at hc
  exact ⟨hz.1,hz.2,by linarith⟩

theorem all_digits (r s : ℚ) (X Y d e : ℕ → ℚ)
    (hr : padicNorm 3 r=1) (hs : padicNorm 3 s=1)
    (hx : ∀ i, padicNorm 3 (X i) ≤ 1) (hy : ∀ i, padicNorm 3 (Y i) ≤ 1)
    (hd : ∀ i, d i = -1 ∨ d i=0 ∨ d i=1) (he : ∀ i, e i = -1 ∨ e i=0 ∨ e i=1)
    (hdis : ∀ i, d i=0 ∨ e i=0)
    (h₁ : ∀ i, X i=3*X (i+1)-d i) (h₂ : ∀ i, Y i=3*Y (i+1)-e i)
    (h : r*X 0+s*Y 0=0) : ∀ i, d i=0 ∧ e i=0 := by
  have aux := fun (i : ℕ) => step r s (X i) (Y i) (X (i+1)) (Y (i+1))
    (d i) (e i) hr hs (hx (i+1)) (hy (i+1)) (hd i) (he i) (hdis i) (h₁ i) (h₂ i)
  have hzero : ∀ i, r*X i+s*Y i=0 := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih => exact (aux i ih).2.2
  intro i
  exact ⟨(aux i (hzero i)).1,(aux i (hzero i)).2.1⟩

theorem need_mask : ∃ (r s X Y X' Y' d e : ℚ),
    padicNorm 3 r=1 ∧ padicNorm 3 s=1 ∧ X=3*X'-d ∧ Y=3*Y'-e ∧
    r*X+s*Y=0 ∧ d=1 ∧ e= -1 ∧ X'=0 ∧ Y'=0 := by
  exact ⟨1,1,-1,1,0,0,1,-1,padicNorm.one,padicNorm.one,by norm_num⟩

theorem residue (s r a : ZMod 3) (hp : s*r=1) (h : s+r=2-8*a) (ha : a=0 ∨ a=1) :
    a=0 ∧ s=1 := by
  revert s r a
  decide

theorem card_two (a b c : ℤ) (hab : a<b) (hbc : b<c)
    (he : a%3=b%3) (hf : b%3=c%3) (hd : c-a<5) : False := by omega

theorem layer_bound (s A : ℝ) (n : ℤ) (hs : 1/6<s ∧ s<1/4)
    (he : s-8*A=(n:ℝ))
    (hw : (8/3 ≤ 8*A ∧ 8*A ≤ 3) ∨ (8/9 ≤ 8*A ∧ 8*A ≤ 1) ∨
        (0 ≤ 8*A ∧ 8*A ≤ 1/9)) : False := by
  rcases hw with hw|hw|hw
  · have hl : (-3:ℤ)<n := by exact_mod_cast (show (-3:ℝ)<n by linarith)
    have hu : n<(-2:ℤ) := by exact_mod_cast (show (n:ℝ)< -2 by linarith)
    omega
  · have hl : (-1:ℤ)<n := by exact_mod_cast (show (-1:ℝ)<n by linarith)
    have hu : n<0 := by exact_mod_cast (show (n:ℝ)<0 by linarith)
    omega
  · have hl : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<n by linarith)
    have hu : n<1 := by exact_mod_cast (show (n:ℝ)<1 by linarith)
    omega

theorem last_two (L J : ℕ) (hl : L=4 ∨ 8≤L) (hj : J=L+1 ∨ J=2*L+1)
    (hr : 17*L<8*J) (hp : Nat.Prime J) : False := by
  have : J=9 := by omega
  rw [this] at hp
  norm_num at hp

#print axioms reciprocal
#print axioms init
#print axioms unit_digit
#print axioms step
#print axioms all_digits
#print axioms need_mask
#print axioms residue
#print axioms card_two
#print axioms layer_bound
#print axioms last_two
end A402459.SharedOrder
