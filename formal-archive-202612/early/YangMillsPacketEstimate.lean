import Mathlib

namespace YangMillsPacketEstimate
open MeasureTheory Set
noncomputable section

/-- Point-to-exterior covariance from the L1 conditional mean bound.
The conditional-expectation identities are explicit, allowing any
bounded exterior observable and any conditioning box. -/
theorem exterior {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (M G : α → ℝ) (c C ε : ℝ) (hC : 0 ≤ C)
    (hG : ∀ x, |G x| ≤ C) (intg : Integrable (fun x => |M x-c|) μ)
    (budget : ∫ x, |M x-c| ∂μ ≤ ε) :
    |∫ x, (M x-c)*G x ∂μ| ≤ C*ε := by
  calc
    _ ≤ ∫ x, |(M x-c)*G x| ∂μ := by simpa using (norm_integral_le_integral_norm (μ:=μ) (fun x => (M x-c)*G x))
    _ ≤ ∫ x, C*|M x-c| ∂μ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (intg.const_mul C) (Filter.Eventually.of_forall fun x => by
        change |(M x-c)*G x| ≤ C*|M x-c|
        rw [abs_mul,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hG x) (abs_nonneg _))
    _ ≤ C*ε := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left budget hC

/-- A lower Riesz bound for the bare probes controls every normalized
superposition through its coefficients and the one-probe projections. -/
theorem projected_superposition {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} [Fintype ι] (P : V →L[ℂ] V) (v : ι → V) (a : ι → ℂ)
    {s κ : ℝ} (small : ∀ i, ‖P (v i)‖ ≤ s) (hs : 0 ≤ s) (hk : 0 < κ)
    (lower : κ*(∑ i, ‖a i‖^2) ≤ ‖∑ i, a i • v i‖^2) :
    κ * ‖P (∑ i, a i • v i)‖^2 ≤ (Fintype.card ι : ℝ)*s^2*‖∑ i, a i • v i‖^2 := by
  have tri : ‖P (∑ i, a i • v i)‖ ≤ ∑ i, ‖a i‖*s := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (small i) (norm_nonneg _)
  have pos : 0 ≤ ∑ i, ‖a i‖*s := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) hs
  have sq := (sq_le_sq₀ (norm_nonneg _) pos).mpr tri
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun _ : ι => s)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at cs
  have bound := mul_le_mul_of_nonneg_left (sq.trans cs) hk.le
  have rhs := mul_le_mul_of_nonneg_left lower (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg s))
  nlinarith only [bound,rhs]

/-- Counting excited modes also gives an upper bound on thermal purity.
This direction can be measured by high-rank spectral packets. -/
theorem purity_upper {R p t : ℝ} {k : ℕ} (hr : R ≤ p) (ht : 0 ≤ t)
    (budget : p + (k:ℝ)*t*p ≤ 1) : R ≤ 1/(1+(k:ℝ)*t) := by
  have h : 0 < 1+(k:ℝ)*t := by positivity
  apply (le_div_iff₀ h).mpr
  calc
    _ ≤ p*(1+(k:ℝ)*t) := mul_le_mul_of_nonneg_right hr h.le
    _ ≤ 1 := by linarith only [budget, show p*(1+(k:ℝ)*t) = p+(k:ℝ)*t*p by ring]

/-- Pointwise symmetric form of the two independently sampled
half-period kernels. Both weights may be very different. -/
theorem swap_defect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)^2 = (a^2+b^2)*(1-2*(b/a)/(1+(b/a)^2)) := by
  have h : 1+(b/a)^2 ≠ 0 := by positivity
  field_simp
  ring

end
end YangMillsPacketEstimate
