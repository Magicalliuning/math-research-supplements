import Mathlib

namespace E86Gap

theorem corner (a b c d : Bool)
    (hab : a = (!b)) (hac : a = (!c)) (hdc : d = (!c)) :
    a = d ∧ b = c := by
  revert a b c d
  decide

theorem affine_glue (a h p q s t : Bool)
    (hp : (p ^^ true ^^ h) = (s && a))
    (hq : (q ^^ true ^^ h) = (t && (!a))) :
    p = (q ^^ t ^^ ((s ^^ t) && a)) := by
  revert a h p q s t
  decide

theorem reversible (f : Bool → Bool) (c : Bool)
    (h : ∀ x, f x = (x ^^ c)) : Function.Bijective f := by
  have invol : Function.Involutive f := by
    intro x
    rw [h, h]
    cases x <;> cases c <;> rfl
  exact invol.bijective

/-- Adding one extra element to a long sequence and omitting it on the first
    application forces the two initial windows to have the same bit. -/
theorem shift_equal {X : Type*} (F : X → X) (d : ℕ)
    (h : ∀ x, (F^[d]) x = x) (A B C : X)
    (ha : (F^[d]) A = C) (hb : (F^[d]) B = C) : A=B := by
  rw [h] at ha hb
  exact ha.trans hb.symm

theorem shift_contra (a b : Bool) (h : a = b) (k : b = (!a)) : False := by
  revert a b
  decide

theorem union_price (m D : ℝ) (hm : 0 < m) (hd : 0 < D)
    (u v : ℝ) (hprice : D = 1024 * m^2 * (u*v))
    (hp : 0 < u*v) :
    (m*u)*(v*m/D) < 1 := by
  rw [← mul_div_assoc, div_lt_iff₀ hd, one_mul, hprice]
  have ht : 0 < m^2*(u*v) := mul_pos (sq_pos_of_pos hm) hp
  nlinarith

theorem margin (p a b ε : ℝ)
    (h : p = 1/2 + (a-b)/2) (hi : 1/2+ε ≤ p)
    (hgap : a ≤ 4*b) : 2*ε/3 ≤ b ∧ 8*ε/3 ≤ a := by
  constructor <;> linarith

end E86Gap
#print axioms E86Gap.corner
#print axioms E86Gap.affine_glue
#print axioms E86Gap.reversible
#print axioms E86Gap.shift_equal
#print axioms E86Gap.shift_contra
#print axioms E86Gap.union_price
#print axioms E86Gap.margin
