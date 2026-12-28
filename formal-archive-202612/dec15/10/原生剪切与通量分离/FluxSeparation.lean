import Mathlib

/-!
Finite algebra and Hilbert-space checks for the accompanying note.
The lattice geometry, change of variables and limits are written proofs.
-/
namespace FluxSeparation

/-- Each end of a length-four slice has one face or at least five.
The length-six case has two faces at each end. -/
theorem slice_cases (s x y z : ℕ) (hs : s = 4 ∨ s = 6)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : z = 0 ∨ 6 ≤ z)
    (h4 : s = 4 → (x = 1 ∨ 5 ≤ x) ∧ (y = 1 ∨ 5 ≤ y))
    (h6 : s = 6 → 2 ≤ x ∧ 2 ≤ y) (h : s + x + y + z ≤ 10) :
    z = 0 ∧ ((s = 4 ∧ ((x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 5) ∨
      (x = 5 ∧ y = 1))) ∨ (s = 6 ∧ x = 2 ∧ y = 2)) := by
  rcases hs with h' | h'
  · obtain ⟨a, b⟩ := h4 h'
    omega
  · obtain ⟨a, b⟩ := h6 h'
    omega

/-- Old charged faces have residual action r, the shared neutral face has action s.
Units are c_N. The new residual six-face cap stays below 180. -/
theorem double_peel {r s t delta new : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hb : (11 / 12) * r + s + t ≤ 144)
    (hd : 5 - 1 - (3 / 800) * (r + s) ≤ delta)
    (hn : new ≤ t + 1 + (803 / 800) * s) :
    3 ≤ delta ∧ new ≤ 180 := by
  constructor <;> linarith

theorem last_peel {r delta : ℝ} (hb : (11 / 12) * r ≤ 180)
    (hd : 6 - (3 / 800) * r ≤ delta) : 5 ≤ delta := by
  linarith

/-- The conditional predictor is unchanged under a shift of a single updated link. -/
theorem predictor_split (x y p : ℝ) :
    x ^ 2 ≤ 2 * (x - p) ^ 2 + 4 * (y - p) ^ 2 + 4 * y ^ 2 := by
  nlinarith [sq_nonneg (x - 2*p), sq_nonneg (2*y - p)]

/-- The second layer is charged against the first, without a second volume factor. -/
theorem two_layers {s t en vol q : ℝ} (he : 0 ≤ en) (hv : 0 ≤ vol)
    (hq : 0 ≤ q) (hu : q ≤ 1)
    (hs : s ≤ 2 * en + 2 * vol)
    (ht : t ≤ 6 * en + 4 * q * s) : s + t ≤ 16 * en + 10 * vol := by
  have h1 : q * s ≤ q * (2 * en + 2 * vol) := mul_le_mul_of_nonneg_left hs hq
  have h2 : q * (2 * en + 2 * vol) ≤ 1 * (2 * en + 2 * vol) :=
    mul_le_mul_of_nonneg_right hu (by positivity)
  linarith

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restriction to a measurable subset carries exterior predictors to exterior
predictors. Norms on the subset use unnormalized restricted measure. -/
theorem restricted_prediction {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (R : V →ₗ[ℝ] W) (P : V → V) (Q : W → W)
    (hc : ∀ x, ‖R x‖ ≤ ‖x‖)
    (he : ∀ x, Q (R (P x)) = R (P x))
    (hb : ∀ x y, Q y = y → ‖x - Q x‖ ≤ ‖x - y‖) (f : V) :
    ‖R f - Q (R f)‖ ≤ ‖f - P f‖ := by
  have h := hb (R f) (R (P f)) (he f)
  rw [← map_sub] at h
  exact h.trans (hc _)

/-- Finite ordered sweep, with no commutation requirement. -/
theorem ordered_sweep (m : ℕ) (K : ℕ → E →ₗ[ℝ] E) (f : E) (v : ℕ → E)
    (hi : v 0 = f)
    (hstep : ∀ i < m, v (i+1) = K i (v i))
    (hsymm : ∀ i < m, ∀ x y, ⟪x, K i y⟫ = ⟪y, K i x⟫)
    (hq : ∀ i < m, ∀ x, 0 ≤ ⟪x, x - K i x⟫)
    (hp : ∀ i < m, ∀ x, ‖K i x‖ ^ 2 ≤ ⟪x, K i x⟫) :
    ‖f‖ ^ 2 - ‖v m‖ ^ 2 ≤
      4 * ∑ i ∈ Finset.range m, ⟪f, f - K i f⟫ := by
  have h : ∀ i ∈ Finset.range m,
      4 * (⟪f, v i⟫ - ⟪f, v (i+1)⟫) ≤
      4 * ⟪f, f - K i f⟫ + (‖v i‖ ^ 2 - ‖v (i+1)‖ ^ 2) := by
    intro i hmem
    have hm := Finset.mem_range.mp hmem
    have a := hq i hm (f + f - v i)
    simp only [map_sub, map_add, inner_sub_right, inner_sub_left, inner_add_left,
      inner_add_right, hsymm i hm (v i) f, real_inner_comm f (v i),
      real_inner_self_eq_norm_sq] at a
    rw [hstep i hm, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [hp i hm (v i)]
  have b := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_range_sub', Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_range_sub', hi, real_inner_self_eq_norm_sq] at b
  have c := sq_nonneg ‖f - v m‖
  rw [norm_sub_sq_real] at c
  linarith

end FluxSeparation
#print axioms FluxSeparation.slice_cases
#print axioms FluxSeparation.double_peel
#print axioms FluxSeparation.last_peel
#print axioms FluxSeparation.predictor_split
#print axioms FluxSeparation.two_layers
#print axioms FluxSeparation.restricted_prediction
#print axioms FluxSeparation.ordered_sweep
