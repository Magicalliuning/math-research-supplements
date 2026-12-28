import Mathlib.Tactic

namespace Erdos564Anchor
open Finset

/-- The predictor's mass update given total mass that declared the
observed outcome, total active mass, and mass that abstained. -/
theorem active_update (a b r : ℝ) (ha : 0 < a) (hb : a ≤ b) :
    0 < a / b ∧ r + a / (a / b) = r + b := by
  have hp := ha.trans_le hb
  refine ⟨div_pos ha hp, ?_⟩
  field_simp

/-- Telescoping the mass of a compatible expert. q=1 on abstentions. -/
theorem cumulative (n : ℕ) (w q : ℕ → ℝ) (M : ℝ) (hM : 0 < M)
    (hw : ∀ i, 0 < w i) (h0 : w 0 = 1 / M) (hn : w n ≤ 1)
    (hq : ∀ i < n, 0 < q i)
    (step : ∀ i < n, w (i+1) = w i / q i) :
    ∑ i ∈ range n, -Real.log (q i) ≤ Real.log M := by
  have he : ∀ i ∈ range n, -Real.log (q i) =
      Real.log (w (i+1)) - Real.log (w i) := by
    intro i hi
    have h := mem_range.mp hi
    rw [step i h, Real.log_div (hw i).ne' (hq i h).ne']
    ring
  rw [sum_congr rfl he, sum_range_sub (fun i => Real.log (w i)), h0,
    Real.log_div one_ne_zero hM.ne', Real.log_one]
  linarith [Real.log_nonpos (hw n).le hn]

/-- Jensen for the wrong-majority test, by the tangent at 1/2. -/
theorem wrong_vote {I : Type*} (s : Finset I) (p : I → ℝ)
    (hp : ∀ i ∈ s, 0 < p i)
    (bad : 2 * ∑ i ∈ s, p i ≤ (s.card : ℝ)) :
    (s.card : ℝ) * Real.log 2 ≤ ∑ i ∈ s, -Real.log (p i) := by
  have h : ∑ i ∈ s, (Real.log 2 + 1 - 2 * p i) ≤ ∑ i ∈ s, -Real.log (p i) := by
    apply sum_le_sum
    intro i hi
    have ht := Real.log_le_sub_one_of_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) (hp i hi))
    rw [Real.log_mul (by norm_num) (hp i hi).ne'] at ht
    linarith
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  linarith

/-- Two samplings of a disjoint (anchor, face) pair have the same denominator. -/
theorem incidence (N t : ℕ) :
    N.choose (t+3) * (t+3).choose 3 = N.choose t * (N-t).choose 3 := by
  rw [show (t+3).choose 3 = (t+3).choose t by
    exact Nat.choose_symm_add.symm]
  rw [Nat.choose_mul (by omega : t ≤ t+3)]
  simp

theorem thin (z u loss : ℝ) (hu : 1 ≤ u) (hs : z * u^2 ≤ 1/10000)
    (hl : loss ≤ 1/4) :
    u / 2 ≤ u - 48*z*u^3 - loss := by
  have h := mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ u)
  nlinarith

/-- The two surviving faces in every test constrain all coordinatewise
splices, even when the other positions disagree. -/
theorem splice {E : Type*} (S : Set E) (X g f : E → Bool)
    (w : ∀ b, ∃ e ∈ S, X e = b ∧ g e = b)
    (hf : ∀ e ∈ S, f e = X e ∨ f e = g e) :
    ∀ b, ∃ e ∈ S, f e = b := by
  intro b
  obtain ⟨e, he, hx, hg⟩ := w b
  refine ⟨e, he, ?_⟩
  rcases hf e he with h|h
  · exact h.trans hx
  · exact h.trans hg

#print axioms active_update
#print axioms cumulative
#print axioms wrong_vote
#print axioms incidence
#print axioms thin
#print axioms splice
/-- Natural-log guard at the minimum host, with x = c*k. -/
theorem log_scale (x : ℝ) :
    Real.log (Real.log ((2 : ℝ) ^ ((2 : ℝ) ^ x))) =
      x * Real.log 2 + Real.log (Real.log 2) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2),
    Real.log_mul (by positivity) h.ne', Real.log_rpow (by norm_num : (0:ℝ) < 2)]

/-- The bare non-vacuity condition need not guarantee more than 2k. -/
theorem budget_guard (k z : ℝ) (hk : 0 < k)
    (hz : (1/(2000*k))^2 ≤ z) :
    (1 / 1000 : ℝ) / Real.sqrt z ≤ 2*k := by
  have hs := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_sq (by positivity)] at hs
  have hp : 0 < Real.sqrt z := lt_of_lt_of_le (by positivity) hs
  apply (div_le_iff₀ hp).mpr
  calc
    _ = 2*k*(1/(2000*k)) := by field_simp; ring
    _ ≤ 2*k*Real.sqrt z := mul_le_mul_of_nonneg_left hs (by positivity)

#print axioms log_scale
#print axioms budget_guard
end Erdos564Anchor
