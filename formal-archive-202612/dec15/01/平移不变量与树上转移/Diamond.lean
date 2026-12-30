import Mathlib

namespace E86Diamond

theorem gain (u a b : ℝ) :
    u*a^2 + (1-u)*b^2 - (u*a+(1-u)*b)^2 = u*(1-u)*(a-b)^2 := by ring

theorem forced_balance (u a b : ℝ) (hu : 0 < u) (hv : u < 1)
    (h : u*a^2 + (1-u)*b^2 ≤ (u*a+(1-u)*b)^2) : a = b := by
  by_contra hne
  have hp := mul_pos (mul_pos hu (sub_pos.mpr hv)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith [gain u a b]

section Table
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

-- Replacing one factor with the indicator of neither arm.
theorem product_update (a b c : ι → ℝ) (i : ι) :
    (∏ j, Function.update a i (1-b i-c i) j) =
    (∏ j, Function.update a i 1 j) - (∏ j, Function.update a i (b i) j) -
    (∏ j, Function.update a i (c i) j) := by
  have h (x : ℝ) : (∏ j, Function.update a i x j) =
      x * ∏ j ∈ Finset.univ.erase i, a j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [h, h, h, h]
  ring

-- Encode a random variable and its proposed mean in a single pair.
abbrev Test (Ω : Type*) := (Ω → ℝ) × ℝ

noncomputable def err (p : Ω → ℝ) (a : ι → Test Ω) : ℝ :=
  (∑ w, p w * ∏ i, (a i).1 w) - ∏ i, (a i).2

theorem err_update (p : Ω → ℝ) (a b c : ι → Test Ω) (i : ι) :
    err p (Function.update a i (1-b i-c i)) =
      err p (Function.update a i 1) - err p (Function.update a i (b i)) -
      err p (Function.update a i (c i)) := by
  have h (f : Test Ω → ℝ) (x : Test Ω) :
      (fun j => f (Function.update a i x j)) =
        Function.update (fun j => f (a j)) i (f x) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have hv (w : Ω) :
      (∏ j, (Function.update a i (1-b i-c i) j).1 w) =
      (∏ j, (Function.update a i 1 j).1 w) -
      (∏ j, (Function.update a i (b i) j).1 w) -
      (∏ j, (Function.update a i (c i) j).1 w) := by
    simp only [h (fun z => z.1 w)]
    exact product_update (fun j => (a j).1 w) (fun j => (b j).1 w)
      (fun j => (c j).1 w) i
  have hm :
      (∏ j, (Function.update a i (1-b i-c i) j).2) =
      (∏ j, (Function.update a i 1 j).2) -
      (∏ j, (Function.update a i (b i) j).2) -
      (∏ j, (Function.update a i (c i) j).2) := by
    simp only [h Prod.snd]
    exact product_update (fun j => (a j).2) (fun j => (b j).2)
      (fun j => (c j).2) i
  unfold err
  rw [hm]
  simp_rw [hv, mul_sub, Finset.sum_sub_distrib]
  ring

-- If all choices of one arm or no test give their product moments,
-- then the ternary atomic table is forced in every finite dimension.
theorem joint_atoms (p : Ω → ℝ) (b c : ι → Test Ω)
    (h : ∀ a : ι → Test Ω, (∀ i, a i = 1 ∨ a i = b i ∨ a i = c i) → err p a = 0)
    (s : Finset ι) (a : ι → Test Ω)
    (ha : ∀ i, (a i = 1 ∨ a i = b i ∨ a i = c i) ∨
               (i ∈ s ∧ a i = 1 - b i - c i)) : err p a = 0 := by
  induction s using Finset.induction_on generalizing a with
  | empty => exact h a (by simpa using ha)
  | @insert i s hi ih =>
    have ok (v : Test Ω) (hv : v = 1 ∨ v = b i ∨ v = c i) :
        err p (Function.update a i v) = 0 := by
      apply ih
      intro j
      by_cases hj : j = i
      · subst j; exact Or.inl (by simpa using hv)
      · simpa [hj] using ha j
    rcases ha i with h0|⟨_,h1⟩
    · simpa using ok _ h0
    · have he := err_update p a b c i
      rw [ok _ (Or.inl rfl), ok _ (Or.inr (Or.inl rfl)), ok _ (Or.inr (Or.inr rfl))] at he
      rw [← h1] at he
      simpa using he
end Table

theorem factor_exclusion (a b : ℝ) (h : a*b=0) : a=0 ∨ b=0 :=
  mul_eq_zero.mp h

theorem determinant (r : ℝ) (hr : 0 < r) :
    (1-2*r)*0-r*r < 0 := by nlinarith

theorem bits_floor (p d₂ : ℝ) (hp : 1/2 < p) (hv : p^2 ≤ d₂) :
    1/2 < 2*d₂ := by nlinarith

theorem degree_payment (x : ℝ) :
    max (2/5-x) 0 * x * (1-x) ≤ (1/5)*(2*x-1)^2 := by
  rcases le_total 0 (2/5-x) with hx | hx
  · rw [max_eq_left hx, mul_assoc]
    have h : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    calc
      _ ≤ (2/5-x) * (1/4) := mul_le_mul_of_nonneg_left h hx
      _ ≤ _ := by nlinarith [sq_nonneg (32*x-11)]
  · rw [max_eq_right hx, zero_mul, zero_mul]
    positivity

theorem face_account (δ t s z o D u : ℝ)
    (hs : 0 ≤ s) (ho : 0 ≤ o) (h : 4*δ = t-s-2*z)
    (hz : z-o = D-u) : δ + (D-u)/2 ≤ t/4 := by linarith

theorem combine (δ T D u C : ℝ) (hu : 0 ≤ u) (ht : T ≤ 1/4)
    (hface : δ + (D-u)/2 ≤ T)
    (hstem : (2/5)*T - D/5 - T*u ≤ C) :
    (2/5)*δ - 9*u/20 ≤ C := by nlinarith [mul_le_mul_of_nonneg_right ht hu]

theorem arm_exclusion (g k u v : ℝ) (h : g*k*u*v=0) :
    (g*k)*(u*v)=0 := by linear_combination h

theorem mod_four_return (x y : ZMod 4) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    (x+y = 0 ↔ x ≠ y) ∧ (x+y = 2 ↔ x = y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

end E86Diamond

#print axioms E86Diamond.gain
#print axioms E86Diamond.forced_balance
#print axioms E86Diamond.product_update
#print axioms E86Diamond.err_update
#print axioms E86Diamond.joint_atoms
#print axioms E86Diamond.factor_exclusion
#print axioms E86Diamond.determinant
#print axioms E86Diamond.bits_floor
#print axioms E86Diamond.degree_payment
#print axioms E86Diamond.face_account
#print axioms E86Diamond.combine
#print axioms E86Diamond.arm_exclusion
#print axioms E86Diamond.mod_four_return
