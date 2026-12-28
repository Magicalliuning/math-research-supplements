import Mathlib

/- The common part and rare-change estimates for the P1 sign test.
   The SU(2) rotations, the lattice geometry and the plaquette moment
   are inputs, not proved by this file. -/
set_option autoImplicit false
namespace WilsonSignsP1
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

theorem common_point (p q c a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hpq : c ≤ p * q) :
    c * (2 * a - a ^ 2 * (1 + q)) ≤ min 1 p := by
  have h : c ≤ min 1 p * (1 + q) := by
    rcases le_total 1 p with h|h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + q)
  calc
    _ ≤ c := by nlinarith only [mul_nonneg hc (sq_nonneg (1 - a * (1 + q)))]
    _ ≤ _ := h

theorem common_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q e : Ω → ℝ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1)
    (hr : ∀ x, 0 ≤ p x ∧ 0 ≤ q x ∧ c ≤ p x * q x)
    (ie : Integrable e μ) (iq : Integrable q μ)
    (im : Integrable (fun x => e x * min 1 (p x)) μ)
    (hq : (∫ x, q x ∂μ) = 1) :
    c / 2 * (∫ x, e x ∂μ) ^ 2 ≤ ∫ x, e x * min 1 (p x) ∂μ := by
  let a := (∫ x, e x ∂μ) / 2
  have hpt : ∀ x, c * (2 * a * e x - a ^ 2 * (1 + q x)) ≤
      e x * min 1 (p x) := by
    intro x
    obtain ⟨hp, hn, hb⟩ := hr x
    have h := mul_le_mul_of_nonneg_left
      (common_point (p x) (q x) c a hp hn hc hc1 hb) (he x).1
    have h' := mul_nonneg (sub_nonneg.mpr (he x).2)
      (mul_nonneg (mul_nonneg hc (sq_nonneg a)) (by linarith : 0 ≤ 1 + q x))
    linarith
  have il : Integrable (fun x => 2 * a * e x) μ := ie.const_mul _
  have ir : Integrable (fun x => 1 + q x) μ := (integrable_const _).add iq
  have ik : Integrable (fun x => a ^ 2 * (1 + q x)) μ := ir.const_mul _
  have hs := integral_mono ((il.sub ik).const_mul c) im hpt
  change (∫ x, c * (2 * a * e x - a ^ 2 * (1 + q x)) ∂μ) ≤ _ at hs
  rw [integral_const_mul, integral_sub il ik, integral_const_mul, integral_const_mul,
    integral_add (integrable_const _) iq, integral_const, hq] at hs
  simp only [probReal_univ, one_smul] at hs
  unfold a at hs
  linarith

theorem paired_exp (x y b : ℝ) (h : 2*b ≤ x + y) :
    Real.exp b ≤ (Real.exp x + Real.exp y) / 2 := by
  have hxy : Real.exp b ^ 2 ≤ Real.exp x * Real.exp y := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  nlinarith [sq_nonneg (Real.exp x - Real.exp y), Real.exp_pos b,
    Real.exp_pos x, Real.exp_pos y]

theorem simultaneous_changes (μ : Measure Ω)
    (x y e : Ω → ℝ) (b M : ℝ)
    (hp : ∀ w, e w = 0 ∨ (e w = 1 ∧ 2*b ≤ x w + y w))
    (ie : Integrable e μ)
    (ix : Integrable (fun w => Real.exp (x w)) μ)
    (iy : Integrable (fun w => Real.exp (y w)) μ)
    (hx : ∫ w, Real.exp (x w) ∂μ ≤ M)
    (hy : ∫ w, Real.exp (y w) ∂μ ≤ M) :
    (∫ w, e w ∂μ) ≤ M / Real.exp b := by
  have ht : ∀ w, Real.exp b * e w ≤
      (2:ℝ)⁻¹ * (Real.exp (x w) + Real.exp (y w)) := by
    intro w
    rcases hp w with h|⟨h,hb⟩
    · rw [h, mul_zero]
      positivity
    · rw [h, mul_one]
      linarith [paired_exp (x w) (y w) b hb]
  have hi := integral_mono (ie.const_mul (Real.exp b))
    ((ix.add iy).const_mul (2:ℝ)⁻¹) ht
  change (∫ w, Real.exp b * e w ∂μ) ≤
      ∫ w, (2:ℝ)⁻¹ * (Real.exp (x w) + Real.exp (y w)) ∂μ at hi
  rw [integral_const_mul, integral_const_mul, integral_add ix iy] at hi
  apply (le_div_iff₀ (Real.exp_pos b)).mpr
  linarith

theorem small_component (s a b t u : ℕ)
    (hcov : s ≤ a + b + t + u) (hface : u ≤ 4 * t)
    (ha : 8*a < s) (hb : 8*b < s) (ht : 8*t < s) : False := by
  omega

theorem symmetric_trace {R : Type*} [Ring R] (P A B Q : R) :
    P * A * Q + P * B * Q = P * (A + B) * Q := by
  rw [mul_add, add_mul]

theorem product_transport {G : Type*} [Group G] (x y a b : G) :
    (a*x)⁻¹ * (a*b*y) = x⁻¹ * b * y := by
  group

#print axioms common_point
#print axioms common_mass
#print axioms paired_exp
#print axioms simultaneous_changes
#print axioms small_component
#print axioms symmetric_trace
#print axioms product_transport
end WilsonSignsP1
