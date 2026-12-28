import Mathlib

namespace YangMillsElectricEnvelope
open MeasureTheory Set
noncomputable section

/-- Paying half of the available heat time allows arbitrary electric
Casimir spectral projections, including very high representations. -/
theorem heat_spectral_majorant {u k z : ℝ} (hu : 0 ≤ u) (hz : k ≤ z) :
    Real.exp (-u*z/2) ≤ Real.exp (-u*k/4)*Real.exp (-u*z/4) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hz hu]

/-- The same spectral comparison integrated against any joint vector's
spectral measure; no single-spin eigenvector assumption. -/
theorem spectral_tail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (energy : X → ℝ) (k u : ℝ) (hu : 0 ≤ u)
    (ht : Integrable (fun x => Real.exp (-u*energy x/4)) μ)
    (hf : Integrable (fun x => Real.exp (-u*energy x/2)) μ)
    (hm : MeasurableSet {x | k ≤ energy x}) :
    (∫ x in {x | k ≤ energy x}, Real.exp (-u*energy x/2) ∂μ) ≤
       Real.exp (-u*k/4)* ∫ x, Real.exp (-u*energy x/4) ∂μ := by
  let s := {x | k ≤ energy x}
  have i := integral_mono_ae hf.integrableOn
    (ht.integrableOn.const_mul (Real.exp (-u*k/4)))
    ((ae_restrict_mem (μ:=μ) hm).mono fun x hx => heat_spectral_majorant hu hx)
  rw [integral_const_mul] at i
  apply i.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact setIntegral_le_integral ht (ae_of_all _ fun x => (Real.exp_pos _).le)

/-- The bridge lower-tail price β/a and the retained heat exponent a*z²/β
are simultaneously large at every spin z, including beyond β. -/
theorem choose_clock {β z : ℝ} (hβ : 0<β) (hz : 0≤z) :
    ∃ a : ℝ, 0<a ∧ a≤1/4 ∧
      min (z^2/β) z /4 ≤ a*z^2/β ∧ min (z^2/β) z ≤ β/a := by
  by_cases h : z≤β
  · refine ⟨1/4,by norm_num,le_rfl,?_,?_⟩
    · have q := min_le_left (z^2/β) z
      calc
        _ ≤ (z^2/β)/4 := by linarith only [q]
        _ = _ := by ring
    · have q := (min_le_right (z^2/β) z).trans h
      linarith only [q,hβ]
  · have zpos : 0<z := hβ.trans (lt_of_not_ge h)
    refine ⟨β/(4*z), by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith),?_,?_⟩
    · have e : β/(4*z)*z^2/β=z/4 := by field_simp
      rw [e]
      linarith only [min_le_right (z^2/β) z]
    · have e : β/(β/(4*z))=4*z := by field_simp
      rw [e]
      linarith only [min_le_right (z^2/β) z,hz]

/-- A pointwise positive majorant may be multiplied before applying the
magnetic weights or gauge integration. The faces can share endpoints. -/
theorem joint_density {ι : Type*} (s : Finset ι) (major kernel bound : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ major i)
    (bd : ∀ i ∈ s, major i≤bound i*kernel i) :
    (∏ i ∈ s, major i) ≤ (∏ i ∈ s, bound i)*(∏ i ∈ s, kernel i) := by
  rw [←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod hm bd

/-- Exponential tilting of integer tail bins pays for connected animals
without any independence of their electric measurements. -/
theorem joint_bins {ι : Type*} (s : Finset ι) (n : ι → ℝ) {c M C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (large : M ≤ ∑ i ∈ s, n i) :
    (∏ i ∈ s, C*Real.exp (-c*n i)) ≤
      C^s.card * Real.exp (-c*M/2) * ∏ i ∈ s, Real.exp (-c*n i/2) := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum,←Real.exp_sum]
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  rw [Real.exp_le_exp]
  simp_rw [show ∀ x : ℝ, -c*x/2=(-c/2)*x by intro x; ring]
  rw [←Finset.mul_sum,←Finset.mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left large hc]

end
end YangMillsElectricEnvelope
