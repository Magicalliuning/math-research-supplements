import Mathlib

namespace E86Lift

theorem common_bijection {G : Type*} [Group G] (a b left right : G)
    (h : left * a = b * right) : b = left * a * right⁻¹ := by
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

theorem matched {G : Type*} [Group G] (a x y : G) (f : G → G)
    (hf : Function.Injective f) (h : f y * a = f a * x) :
    x = a ↔ y = a := by
  constructor
  · rintro rfl
    exact hf (mul_right_cancel h)
  · rintro rfl
    exact (mul_left_cancel h).symm

theorem gate (u v U V : ℝ) (h : min (u+v) (U+V) ≤ 1)
    (he : 0 < u+v-1) : U+V ≤ 1 := by
  rcases min_le_iff.mp h with k | k
  · linarith
  · exact k

theorem two_point (u v w y q : ℝ) (h : u+y ≤ q) :
    (u+v-q)+(w+y-q) ≤ -(u-v)+(w-y) := by linarith

theorem trigger (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 1) :
    u+v-1 ≤ if 0 < u+v-1 then (1:ℝ) else 0 := by
  split <;> linarith

theorem freeze_room (m i t : ℕ) (hi : i ≤ m) (ht : t < i) :
    t ≤ m ∧ m-t ≤ (2*m+1)-i-1 := by omega

theorem common_tail (M D b : ℝ) (hb : D*b < 1)
    (hd : D=16*M) :
    4*(M*b)<1 := by
  rw [hd] at hb
  linarith

theorem rank_price (density fixedMass invPow ε : ℝ)
    (h : density ≤ fixedMass + (1-fixedMass)/2)
    (hr : fixedMass ≤ 16 * invPow) (hd : 8 * invPow < ε/2) :
    density < 1/2 + ε/2 := by linarith

theorem row_zero (x a b c t : Bool) :
    ((a ^^ (t && b) ^^ c) ^^ (t && (x ^^ b))) =
      (a ^^ c ^^ (t && x)) := by
  revert x a b c t
  decide

theorem clear_upper (r f : Bool) (h : r = (!f)) : (f ^^ r) = true := by
  rw [h]
  cases f <;> rfl

theorem positive_pair (a b u v x y p : ℝ) (ha : a+b ≤ 1+x)
    (hb : u+v ≤ 1+y) (h : x*y/2 ≤ p) (hs : p ≤ 0) :
    min (a+b) (u+v) ≤ 1 := by
  by_contra! hbad
  have h₁ : 1 < a+b := (lt_min_iff.mp hbad).1
  have h₂ : 1 < u+v := (lt_min_iff.mp hbad).2
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  linarith [mul_pos hx hy]

theorem mean_restore (u v w : ℝ) (h : v+w=1) :
    ((u+v)/2+(u+w)/2)/2=(u+1/2)/2 := by linarith

end E86Lift
#print axioms E86Lift.common_bijection
#print axioms E86Lift.matched
#print axioms E86Lift.gate
#print axioms E86Lift.two_point
#print axioms E86Lift.trigger
#print axioms E86Lift.freeze_room
#print axioms E86Lift.common_tail
#print axioms E86Lift.rank_price
#print axioms E86Lift.row_zero
#print axioms E86Lift.clear_upper
#print axioms E86Lift.positive_pair
#print axioms E86Lift.mean_restore
