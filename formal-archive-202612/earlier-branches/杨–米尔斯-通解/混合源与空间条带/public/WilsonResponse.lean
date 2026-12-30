import Mathlib

/-!
Finite Hilbert space inequalities for translated responses. The Hilbert
spaces may have arbitrary dimension. No Wilson limit is assumed or checked.
-/

namespace WilsonResponse

open Finset
variable {I K : Type*} [Fintype I] [Fintype K]
variable {E : Type*} [NormedAddCommGroup E]

/-- The loss from adding the vectors before taking norms. -/
theorem envelope (y : I → K → E) :
    (∑ i, ‖∑ k, y i k‖ ^ 2) ≤ ∑ i, (∑ k, ‖y i k‖) ^ 2 := by
  apply sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _

/-- Finite cyclic rows, allowing any list of shifts. -/
theorem rowUpper (a : I → ℝ) (shift : K → Equiv.Perm I) :
    (∑ i, (∑ k, a (shift k i))^2) ≤
    (Fintype.card K : ℝ)^2 * ∑ i, (a i)^2 := by
  calc
    _ ≤ ∑ i, (Fintype.card K : ℝ) * ∑ k, (a (shift k i))^2 := by
      apply sum_le_sum
      intro i _
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1 : ℝ))
        (fun k => a (shift k i))
    _ = _ := by
      rw [← mul_sum, sum_comm]
      have h (k : K) : (∑ i, (a (shift k i))^2) = ∑ i, (a i)^2 :=
        Equiv.sum_comp (shift k) (fun i => (a i)^2)
      simp only [h, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Lower bound on the same envelope by its constant mode. -/
theorem rowLower (a : I → ℝ) (shift : K → Equiv.Perm I) :
    (Fintype.card K : ℝ)^2 * (∑ i, a i)^2 ≤
    (Fintype.card I : ℝ) * ∑ i, (∑ k, a (shift k i))^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ))
      (fun i => ∑ k, a (shift k i))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [sum_comm] at h
  simpa [Equiv.sum_comp, mul_pow] using h

/-- The lower bound on the constant mode in terms of the fourth moment. -/
theorem spread (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, (a i)^2)^3 ≤ (∑ i, a i)^2 * ∑ i, (a i)^4 := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * a i)
  have h2 := sum_mul_sq_le_sq_mul_sq univ a (fun i => (a i)^2)
  simp only [← mul_assoc, ← sq, Real.sq_sqrt (ha _), mul_pow] at h1
  have h3 : (∑ i, (a i)^3)^2 ≤ (∑ i, (a i)^2) * ∑ i, (a i)^4 := by
    simpa only [show ∀ x : ℝ, x * x^2 = x^3 by intro x; ring,
      show ∀ x : ℝ, (x^2)^2 = x^4 by intro x; ring] using h2
  have h4 : (∑ i, (a i)^2)^2 ≤ (∑ i, a i) * ∑ i, (a i)^3 := by
    simpa only [show ∀ x : ℝ, x * x^2 = x^3 by intro x; ring] using h1
  have hn : 0 ≤ ∑ i, (a i)^2 := by positivity
  rcases hn.eq_or_lt with he | hp
  · rw [← he]
    simp
    positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((∑ i, (a i)^2)^2)^2 := by ring
    _ ≤ ((∑ i, a i) * ∑ i, (a i)^3)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h4 2
    _ ≤ _ := by
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (∑ i, a i))]

/-- If the row is a window of distinct shifts, only one copy of the
window length is needed against the squared l1 cost. -/
theorem rowWindow (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (shift : K → Equiv.Perm I)
    (inj : ∀ i, Function.Injective fun k => shift k i) :
    (∑ i, (∑ k, a (shift k i))^2) ≤
    (Fintype.card K : ℝ) * (∑ i, a i)^2 := by
  have h (i : I) : (∑ k, a (shift k i)) ≤ ∑ j, a j := by
    classical
    rw [← sum_image (inj i).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => ha j)
  calc
    _ ≤ ∑ i, (∑ k, a (shift k i)) * ∑ j, a j := by
      apply sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (h i) (sum_nonneg fun k _ => ha _)
    _ = _ := by
      rw [← sum_mul, sum_comm]
      simp only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- A weighted local moment pays for the squared l1 cost. -/
theorem moment (a b : I → ℝ) (hb : ∀ i, b i ≠ 0) :
    (∑ i, a i)^2 ≤ (∑ i, ((b i)⁻¹)^2) * ∑ i, (b i * a i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => (b i)⁻¹) (fun i => b i * a i)
  simp only [← mul_assoc, inv_mul_cancel₀ (hb _), one_mul] at h
  exact h

/-- Exact averaging over independent choices of signs, with initial offset x. -/
noncomputable def signs (f : E → ℝ) : List E → E → ℝ
  | [], x => f x
  | y :: l, x => (signs f l (x+y) + signs f l (x-y)) / 2

noncomputable def cost : List E → ℝ
  | [] => 0
  | y :: l => ‖y‖^2 + cost l

variable [InnerProductSpace ℝ E]

theorem signStep (x y : E) :
    (‖x+y‖^4 + ‖x-y‖^4) / 2 ≤ ‖x‖^4 + 6 * ‖x‖^2 * ‖y‖^2 + ‖y‖^4 := by
  have h := abs_real_inner_le_norm x y
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hs
  rw [show ‖x+y‖^4 = (‖x+y‖^2)^2 by ring, show ‖x-y‖^4 = (‖x-y‖^2)^2 by ring,
    norm_add_sq_real,
    norm_sub_sq_real]
  nlinarith only [hs]

/-- Vector-valued fourth-moment estimate for all finite numbers of signs. -/
theorem signFourth (l : List E) (x : E) :
    signs (fun v : E => ‖v‖^4) l x ≤
    ‖x‖^4 + 6 * ‖x‖^2 * cost l + 3 * cost l ^ 2 := by
  induction l generalizing x with
  | nil => simp [signs, cost]
  | cons y l ih =>
    rw [signs, cost]
    have h : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    nlinarith only [ih (x+y), ih (x-y), signStep x y, congrArg (fun r : ℝ =>
      r * cost l) h, sq_nonneg (‖y‖^2)]

#print axioms envelope
#print axioms rowUpper
#print axioms rowLower
#print axioms spread
#print axioms rowWindow
#print axioms moment
#print axioms signStep
#print axioms signFourth

end WilsonResponse
