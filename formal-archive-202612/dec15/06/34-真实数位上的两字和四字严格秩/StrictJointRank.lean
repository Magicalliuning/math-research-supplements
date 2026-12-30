import Mathlib

/-! Only the local algebra and the exact finite-rank deductions are covered. -/
namespace A402459.StrictJointRank

theorem product_excess (m t : ℝ) (ht : 3 ≤ t) (hm : t ≤ 3*m) :
    0 < m*(m+(t-1)/2)-((t-1)/2)^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 3*m+t+3*(t-1)/2 by linarith)
  nlinarith only [h, ht, sq_nonneg t]

theorem product_identity (t : ℝ) :
    36 * (t/3*(t/3+(t-1)/2) - ((t-1)/2)^2) = t^2+12*t-9 := by ring

theorem swap_square {R : Type*} [Field R] {a b s : R}
    (h : a = s*b) (k : b = s*a) :
    (a = 0 ∧ b = 0) ∨ s = 1 ∨ s = -1 := by
  by_cases ha : a = 0
  · simp [ha] at k
    exact Or.inl ⟨ha, k⟩
  right
  have hs : s^2 = (1:R)^2 := by
    rw [pow_two, one_pow]
    apply mul_right_cancel₀ ha
    rw [mul_assoc, ← k, ← h, one_mul]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hs

theorem no_twos {ι : Type*} [Fintype ι] (v : ι → ℕ)
    (h : ∑ i, (v i)^2 = ∑ i, v i) : ∀ i, v i ≤ 1 := by
  intro i
  by_contra! hi
  have hlt : (∑ j, v j) < ∑ j, (v j)^2 := by
    apply Finset.sum_lt_sum
    · intro j _
      exact Nat.le_self_pow (by decide) _
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      nlinarith
  omega

theorem compatible_sign {R : Type*} [Field R] {u a b : R}
    (hu : u ≠ 0) (h : a*u + b*u = 0) : a = -b := by
  apply eq_neg_of_add_eq_zero_left
  exact (mul_eq_zero.mp (by rw [add_mul]; exact h : (a+b)*u = 0)).resolve_right hu

theorem two_points {R : Type*} [CommRing R] (x y a b : R)
    (h : (x = -a ∧ y = 0) ∨ (x = 0 ∧ y = -b)) :
    b*x+a*y+a*b = 0 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring

theorem three_row_gap (r : ℕ) (c : ℝ) (hr : r = 3) (hc : 1/2 ≤ c) :
    (r:ℝ)/8 < c := by
  subst r
  norm_num
  linarith

theorem incidence_sum {ι : Type*} [Fintype ι] (p : ι → ℝ) (m : ℝ)
    (s : Finset ι) (hp : ∀ i, p i ≤ m) :
    ∑ i ∈ s, p i ≤ s.card*m := by
  calc
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum (fun i _ => hp i)
    _ = _ := by simp

theorem stabilizer_of_containment {G : Type*} [AddGroup G] [DecidableEq G]
    (s : Finset G) (k : G) (h : ∀ i ∈ s, i+k ∈ s) :
    s.image (fun i => i+k) = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact h j hj
  · rw [Finset.card_image_of_injective s (fun i j he => add_right_cancel he)]

theorem signed_swap {R : Type*} [CommRing R] (a b s : R)
    (hs : s*s = 1) (h : a + s*b = 0) : b + s*a = 0 := by
  have hx := congrArg (fun z : R => s*z) h
  change s*(a+s*b) = s*0 at hx
  rw [mul_add, ← mul_assoc, hs, one_mul, mul_zero, add_comm] at hx
  exact hx

#print axioms product_excess
#print axioms product_identity
#print axioms swap_square
#print axioms no_twos
#print axioms compatible_sign
#print axioms two_points
#print axioms three_row_gap
#print axioms incidence_sum
#print axioms stabilizer_of_containment
#print axioms signed_swap
end A402459.StrictJointRank
