import Mathlib

/-! Finite checks for the hyperbola basis, optimization, and grid refinement. -/
namespace A402459.JointPowers

theorem axis_reduction {R : Type*} [CommRing R] (x y : R) (i j : ℕ) :
    x^i * y^j = (x*y)^min i j * x^(i-j) * y^(j-i) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one, mul_pow,
        mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · rw [min_eq_right h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one, mul_pow,
        mul_right_comm, ← pow_add, Nat.add_sub_of_le h]

theorem triangular_index (t i k : ℤ) (hi : i ≤ t)
    (hk : 0 < k) (hb : k ≤ t+i) :
    -t ≤ i-k ∧ i-k < i ∧ i-k ≤ t := by omega

theorem symmetric_gain (t i g : ℝ) :
    (t+i)*g + (t-i)*g = 2*t*g := by ring

theorem two_axes (s w : ℝ) (hs : 0 < s) :
    1/s - (w - s*w^2/4) = (s*w-2)^2/(4*s) := by
  field_simp
  ring

theorem one_axis (s w : ℝ) (hs : 0 < s) :
    1/(4*s) - (w - (w+s*w^2/2)/2) = (s*w-1)^2/(4*s) := by
  field_simp
  ring

theorem rank_cost (r : ℕ) (c : ℝ) (hr : r ≤ 4)
    (h0 : 0 ≤ c) (h1 : r = 1 → 1/8 ≤ c)
    (h2 : r = 2 → 1/4 ≤ c) (h3 : 3 ≤ r → 1/2 ≤ c) :
    (r : ℝ) ≤ 8*c := by
  interval_cases r <;> norm_num at * <;> linarith

theorem joint_gcd (u v delta : ℝ)
    (h : delta+(1-v)/2+(v-u)/4 ≤ 1/4) (hu : u ≤ v) (hv : v ≤ 1) :
    1 + 4*delta ≤ u+v ∧ 4*delta ≤ u ∧ 1/2 + 2*delta ≤ v := by
  constructor
  · linarith
  constructor <;> linarith

theorem refinement (B i j k l : ℕ) (hi : i < B) (hk : k < B)
    (h : B*j + i = B*l + k) : i = k ∧ j = l := by
  have he := congrArg (fun z => z % B) h
  change (B*j+i)%B = (B*l+k)%B at he
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at he
  subst k
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)⟩

theorem four_word_bound (B m s z delta : ℝ)
    (hb : 0 < B)
    (h : B*z ≤ s*(m*B)*(2-8*delta)) :
    (2+8*delta)*(s*m) ≤ 4*(s*m)-z := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [h]

theorem squares_and_product {R : Type*} [CommRing R] (x y : R) :
    (y-x)^2 + (y+x)^2 - 2*(y-x)*(y+x) = 4*x^2 ∧
    (y+x)^2 - (y-x)^2 = 4*x*y := by
  constructor <;> ring

#print axioms axis_reduction
#print axioms triangular_index
#print axioms symmetric_gain
#print axioms two_axes
#print axioms one_axis
#print axioms rank_cost
#print axioms joint_gcd
#print axioms refinement
#print axioms four_word_bound
#print axioms squares_and_product
end A402459.JointPowers
