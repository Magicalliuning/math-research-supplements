import ChargeRows

/-! A two-rim coupling pays for any dominated satellite and its two copies
at negative half scale, with universal constant 17. -/
noncomputable section
open MeasureTheory Set
namespace ConeRows

variable {C K : Set (E 2)} {μ ν η : Law} {f : Test 2}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]

structure Rim (C K : Set (E 2)) (μ ν : Law) : Prop where
  polar : Polar μ ν
  frame : Triple C μ ν ν
  supp : ∀ᵐ x ∂μ, x ∈ C
  symm : scaled μ (-1) = μ
  inside : ∀ r : ℝ, |r| ≤ 1 → ∀ x ∈ C, r • x ∈ K

omit [IsProbabilityMeasure ν] in
lemma dominated (hf : NonnegOnTriples K f)
    (hs : ∀ᵐ x ∂μ, x ∈ C) (hc : ∀ r : ℝ, |r| ≤ 1 → ∀ x ∈ C, r • x ∈ K)
    {b : ℝ} (hb : 0 ≤ b) (hd : η ≤ ENNReal.ofReal b • μ) :
    (∫ x, f x ∂η) + 2 * value η f (-1/2) ≤
      b * ((∫ x, f x ∂μ) + 2 * value μ f (-1/2)) := by
  let g := f.compContinuous (⟨fun x => ((-1:ℝ)/2) • x,by fun_prop⟩ : C(E 2,E 2))
  let F := fun x => f x + 2 * g x
  have hi (ρ : Law) [IsProbabilityMeasure ρ] : Integrable F ρ :=
    (f.integrable _).add ((g.integrable _).const_mul _)
  have hnn : 0 ≤ᵐ[μ] F := by
    filter_upwards [hs] with x hx
    exact hf.repeat x (by simpa using hc 1 (by norm_num) x hx) (hc _ (by norm_num) x hx)
  have hh : 0 ≤ᵐ[ENNReal.ofReal b • μ] F := by
    rw [Filter.EventuallyLE,ae_iff,Measure.smul_apply]
    rw [Filter.EventuallyLE,ae_iff] at hnn
    rw [hnn,smul_zero]
  have he (ρ : Law) [IsProbabilityMeasure ρ] :
      (∫ x, F x ∂ρ) = (∫ x, f x ∂ρ) + 2 * value ρ f (-1/2) := by
    rw [show F = (fun x => f x + 2 * g x) from rfl,
      integral_add (f.integrable _) ((g.integrable _).const_mul _),integral_const_mul]
    rfl
  have h := integral_mono_measure hd hh ((hi μ).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hb,smul_eq_mul,he,he] at h
  exact h

omit [IsProbabilityMeasure η] in
lemma Rim.budget (h : Rim C K μ ν) (hf : NonnegOnTriples K f) :
    0 ≤ (∫ x, f x ∂μ) ∧
      (∫ x, f x ∂μ) + 2 * value μ f (-1/2) ≤ 17 * (∫ x, f x ∂μ) := by
  have hr (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      0 ≤ value μ f r + 2 * value ν f r := by
    have ht := h.frame.test hf r (h.inside r (by rw [abs_of_pos hr.1]; exact hr.2.le))
    linarith
  have hv := h.polar.half_budget f hr
  rw [neg_div,minus_value h.symm]
  simpa [value] using hv

theorem Rim.charge (h : Rim C K μ ν) (hf : NonnegOnTriples K f)
    {b : ℝ} (hb : 0 ≤ b) (hd : η ≤ ENNReal.ofReal b • μ) :
    (∫ x, f x ∂η) + 2 * value η f (-1/2) ≤ 17*b*(∫ x, f x ∂μ) := by
  refine (dominated hf h.supp h.inside hb hd).trans ?_
  rw [mul_comm 17 b,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.budget hf).2 hb

theorem Rim.remove (h : Rim C K μ ν) (hf : NonnegOnTriples K f)
    {b : ℝ} (hb : 0 ≤ b) (hd : η ≤ ENNReal.ofReal b • μ)
    (ht : Triple C η η η) : (∫ x, f x ∂η) ≤ 17*b*(∫ x, f x ∂μ) := by
  have hn := ht.test hf (-1/2) (h.inside _ (by norm_num))
  linarith [h.charge hf hb hd]

#print axioms dominated
#print axioms Rim.charge
#print axioms Rim.remove
end ConeRows
