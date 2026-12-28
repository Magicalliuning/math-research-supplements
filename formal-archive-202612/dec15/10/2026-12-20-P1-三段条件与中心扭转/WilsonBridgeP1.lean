import Mathlib

/- P1, 2026-12-20. Finite Hilbert and scalar tests.
   Conditional laws, Markov identities and continuum limits are separate. -/
set_option autoImplicit false
namespace WilsonBridgeP1
open Finset
open scoped RealInnerProductSpace
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orthogonal_cost (I : Finset ι) (d : ι → E) (w : ι → ℝ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪d i, d j⟫ = 0) :
    ‖∑ i ∈ I, w i • d i‖ ^ 2 = ∑ i ∈ I, w i ^ 2 * ‖d i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl ?_
  intro i hi
  rw [inner_sum, sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j hj hn
    rw [real_inner_smul_left, real_inner_smul_right, ho i hi j hj (Ne.symm hn)]
    ring
  · exact fun hn => False.elim (hn hi)

theorem endpoint_norm (I : Finset ι) (d : ι → E) (w : ι → ℝ) (z : E)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪d i, d j⟫ = 0)
    (he : ∀ i ∈ I, ⟪z, d i⟫ = 0) :
    ‖z + ∑ i ∈ I, w i • d i‖ ^ 2 = ‖z‖ ^ 2 + ∑ i ∈ I, w i ^ 2 * ‖d i‖ ^ 2 := by
  have h : ⟪z, ∑ i ∈ I, w i • d i⟫ = 0 := by
    rw [inner_sum]
    apply sum_eq_zero
    intro i hi
    rw [real_inner_smul_right, he i hi, mul_zero]
  rw [norm_add_sq_real, h, orthogonal_cost I d w ho]
  ring

theorem offset_pair (w z c s g R : ℝ) (hR : 0 ≤ R) (hz : z ^ 2 = w ^ 2 + R) :
    ((w - g * (w * c + z * s)) ^ 2 + (w - g * (w * c - z * s)) ^ 2) / 2
      ≤ (1 - 2 * g * c + g ^ 2 * (c ^ 2 + s ^ 2)) * (w ^ 2 + R) := by
  have h := mul_nonneg hR (sq_nonneg (1 - g * c))
  linear_combination h + g ^ 2 * s ^ 2 * hz

theorem paired_mean (K : Finset κ) (c s e : κ → ℝ) (w z R g a : ℝ)
    (hR : 0 ≤ R) (hz : z ^ 2 = w ^ 2 + R)
    (hplus : ∀ k ∈ K, e k = w - g * (w * c k + z * s k))
    (hsym : ∑ k ∈ K, (w - g * (w * c k - z * s k)) ^ 2 =
      ∑ k ∈ K, e k ^ 2)
    (hmean : ∑ k ∈ K, (1 - 2 * g * c k + g ^ 2 * (c k ^ 2 + s k ^ 2)) =
      (K.card : ℝ) * a) :
    ∑ k ∈ K, e k ^ 2 ≤ (K.card : ℝ) * a * (w ^ 2 + R) := by
  have haux : ∑ k ∈ K, (e k ^ 2 + (w - g * (w * c k - z * s k)) ^ 2) / 2 ≤
      ∑ k ∈ K, (1 - 2 * g * c k + g ^ 2 * (c k ^ 2 + s k ^ 2)) * (w ^ 2 + R) := by
    refine sum_le_sum fun k hk => ?_
    rw [hplus k hk]
    exact offset_pair w z (c k) (s k) g R hR hz
  rw [← Finset.sum_div, sum_add_distrib, hsym, ← sum_mul, hmean] at haux
  linarith

theorem coefficient_min (A B t : ℝ) (hB : 0 < B) :
    1 - A ^ 2 / B ≤ 1 - 2 * t * A + t ^ 2 * B := by
  have h := sq_nonneg (A - t * B)
  field_simp
  linarith

theorem hyperbolic_factor (h t : ℝ) (hh : 0 < h) (ht : 0 < t) :
    1 - (Real.sinh (h*t) / (h * Real.sinh t)) ^ 2 /
      (Real.sinh (2*(h*t)) / (h * Real.sinh (2*t))) =
    1 - Real.tanh (h*t) / (h * Real.tanh t) := by
  have ht' : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hp : 0 < Real.sinh (h*t) := Real.sinh_pos_iff.mpr (mul_pos hh ht)
  have hc := Real.cosh_pos t
  have hc' := Real.cosh_pos (h*t)
  rw [Real.sinh_two_mul, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem averaged_cost (I : Finset ι) (K : Finset κ) (d : ι → E) (w : ι → ℝ)
    (e : κ → ι → ℝ) (loss : κ → ℝ) (R a : ℝ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪d i, d j⟫ = 0)
    (hproj : ∀ k ∈ K, loss k ≤ ‖∑ i ∈ I, e k i • d i‖ ^ 2)
    (hcoef : ∀ i ∈ I, ∑ k ∈ K, (e k i) ^ 2 ≤ (K.card : ℝ) * a * (w i ^ 2 + R)) :
    ∑ k ∈ K, loss k ≤ (K.card : ℝ) * a *
       ((∑ i ∈ I, w i ^ 2 * ‖d i‖ ^ 2) + R * ∑ i ∈ I, ‖d i‖ ^ 2) := by
  calc
    _ ≤ ∑ k ∈ K, ∑ i ∈ I, e k i ^ 2 * ‖d i‖ ^ 2 := by
      refine sum_le_sum fun k hk => ?_
      rw [← orthogonal_cost I d (e k) ho]
      exact hproj k hk
    _ = ∑ i ∈ I, (∑ k ∈ K, e k i ^ 2) * ‖d i‖ ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (sum_mul ..).symm
    _ ≤ ∑ i ∈ I, (K.card : ℝ) * a * (w i ^ 2 + R) * ‖d i‖ ^ 2 := by
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hcoef i hi) (sq_nonneg _)
    _ = _ := by
      rw [mul_sum I (fun i => ‖d i‖ ^ 2) R, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring

theorem uniform_budget (I : Finset ι) (K : Finset κ) (d : ι → E) (w : ι → ℝ)
    (z : E) (e : κ → ι → ℝ) (loss : κ → ℝ) (R a : ℝ) (ha : 0 ≤ a)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪d i, d j⟫ = 0)
    (he : ∀ i ∈ I, ⟪z, d i⟫ = 0)
    (hproj : ∀ k ∈ K, loss k ≤ ‖∑ i ∈ I, e k i • d i‖ ^ 2)
    (hcoef : ∀ i ∈ I, ∑ k ∈ K, (e k i) ^ 2 ≤ (K.card : ℝ) * a * (w i ^ 2 + R))
    (hret : R * (∑ i ∈ I, ‖d i‖ ^ 2) ≤ ‖z‖ ^ 2) :
    ∑ k ∈ K, loss k ≤ (K.card : ℝ) * a * ‖z + ∑ i ∈ I, w i • d i‖ ^ 2 := by
  rw [endpoint_norm I d w z ho he]
  refine (averaged_cost I K d w e loss R a ho hproj hcoef).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) ha)
  rw [add_comm (‖z‖ ^ 2)]
  exact add_le_add_right hret _

theorem excess_retention (q0 qn c : ℝ) (hc : 1 < c) (h : q0 ≤ c ^ 2 * qn) :
    (q0 - qn) / (c ^ 2 - 1) ≤ qn := by
  apply (div_le_iff₀ (by nlinarith : 0 < c ^ 2 - 1)).mpr
  linarith

theorem no_excess (Q normSq a err k : ℝ) (hupper : Q ≤ a * normSq)
    (hlower : (a + k) * normSq - err ≤ Q) :
    k * normSq ≤ err := by
  linarith

theorem orbit_retention (x y z r : ℝ) (hx : 0 < x)
    (h : r * x ≤ y) (hy : 0 ≤ y) (hz : y ^ 2 ≤ x * z) :
    r * y ≤ z := by
  apply le_of_mul_le_mul_left _ hx
  nlinarith [mul_le_mul_of_nonneg_right h hy]

theorem tree_transport {G : Type*} [Group G] (p q a b u : G) :
    (a⁻¹ * p) * ((p⁻¹ * a * p) * u * (q⁻¹ * b * q)⁻¹) * (b⁻¹ * q)⁻¹
      = p * u * q⁻¹ := by
  group

theorem soft_sign (s t z D : ℝ) (ht : t ≤ 4 * s)
    (hz : 0 ≤ z) (h : s * z ≤ 2 + D / 2) :
    t * z ≤ 8 + 2 * D := by
  linarith [mul_le_mul_of_nonneg_right ht hz]

#print axioms orthogonal_cost
#print axioms endpoint_norm
#print axioms offset_pair
#print axioms paired_mean
#print axioms coefficient_min
#print axioms hyperbolic_factor
#print axioms averaged_cost
#print axioms uniform_budget
#print axioms excess_retention
#print axioms no_excess
#print axioms orbit_retention
#print axioms tree_transport
#print axioms soft_sign
end WilsonBridgeP1
