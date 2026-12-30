import YangMillsWilsonTransfer

/-! Time reversal of the finite Wilson slab and its ground-state quadratic form. -/
namespace YangMillsGroundForm
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer MeasureTheory Set
open scoped Matrix.Norms.Frobenius BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private instance countableImage (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private theorem haar_inv (C : WilsonFamily g) : C.haar.IsInvInvariant := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := by
    constructor
    intro a
    let ν := C.haar.map (· * a)
    let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const a).aemeasurable
    change ν = C.haar
    simpa using (measure_eq_div_smul ν C.haar (s := univ) (by simp) (by simp))
  let : IsProbabilityMeasure C.haar.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  constructor
  simpa using (measure_eq_div_smul C.haar.inv C.haar (s := univ) (by simp) (by simp))

private theorem trace_rev (a x : g.image) :
    (a⁻¹ * x⁻¹ * a).val.val.trace.re = x.val.val.trace.re := by
  change (((a⁻¹).val.val * (x⁻¹).val.val * a.val.val).trace).re = _
  rw [Matrix.trace_mul_cycle]
  have ha := congrArg (fun z : g.image => z.val.val) (mul_inv_cancel a)
  change a.val.val * (a⁻¹).val.val = 1 at ha
  rw [ha, one_mul]
  change x.val.val.conjTranspose.trace.re = _
  rw [Matrix.trace_conjTranspose]
  rfl

theorem temporalEnergy_reverse (U V : Slice g l) (τ : Temporal g l) :
    temporalEnergy V U τ⁻¹ = temporalEnergy U V τ := by
  unfold temporalEnergy
  apply Finset.sum_congr rfl
  intro e _
  have h : mixed V U τ⁻¹ e = (τ e.1)⁻¹ * (mixed U V τ e)⁻¹ * τ e.1 := by
    simp [mixed, mul_assoc]
  rw [h, trace_rev]

theorem slabWeight_symmetric (C : WilsonFamily g) (β : ℝ) (U V : Slice g l) :
    slabWeight C β V U = slabWeight C β U V := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsInvInvariant := haar_inv C
  unfold slabWeight
  rw [← integral_inv_eq_self (fun τ => Real.exp (-β * temporalEnergy V U τ))]
  simp_rw [temporalEnergy_reverse]

def kernel (C : WilsonFamily g) (β : ℝ) (U V : Slice g l) : ℝ :=
  halfWeight β U * slabWeight C β U V * halfWeight β V

theorem kernel_symmetric (C : WilsonFamily g) (β : ℝ) (U V : Slice g l) :
    kernel C β V U = kernel C β U V := by
  unfold kernel
  rw [slabWeight_symmetric C β U V]
  ring

def edge (C : WilsonFamily g) (β : ℝ) (ψ : Slice g l → ℝ)
    (p : Slice g l × Slice g l) : ℝ := kernel C β p.1 p.2 * ψ p.1 * ψ p.2

/-- Exact identity for the interacting Wilson kernel. The two integrability
assumptions refer to the diagonal and mixed terms of the same energy form. -/
theorem ground_identity (C : WilsonFamily g) (β rho : ℝ) (ψ f : Slice g l → ℝ)
    (hψ : ∀ U, (∫ V, kernel C β U V * ψ V ∂boundaryHaar C l) = rho * ψ U)
    (hL : Integrable (fun p => edge C β ψ p * f p.1 ^ 2)
      ((boundaryHaar C l).prod (boundaryHaar C l)))
    (hB : Integrable (fun p => edge C β ψ p * (f p.1 * f p.2))
      ((boundaryHaar C l).prod (boundaryHaar C l))) :
    (1/2 : ℝ) * (∫ p, edge C β ψ p * (f p.1 - f p.2)^2
        ∂(boundaryHaar C l).prod (boundaryHaar C l)) =
      rho * (∫ U, ψ U ^ 2 * f U ^ 2 ∂boundaryHaar C l) -
        ∫ p, edge C β ψ p * (f p.1 * f p.2) ∂(boundaryHaar C l).prod (boundaryHaar C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let μ := boundaryHaar C l
  let L (p : Slice g l × Slice g l) := edge C β ψ p * f p.1 ^ 2
  let B (p : Slice g l × Slice g l) := edge C β ψ p * (f p.1 * f p.2)
  have hs (p : Slice g l × Slice g l) : edge C β ψ p.swap = edge C β ψ p := by
    dsimp [edge]
    rw [kernel_symmetric C β p.1 p.2]
    ring
  have hR : Integrable (fun p => L p.swap) (μ.prod μ) := hL.swap
  have hrow (U : Slice g l) :
      (∫ V, L (U,V) ∂μ) = rho * (ψ U ^ 2 * f U ^ 2) := by
    have he (V : Slice g l) : L (U,V) = (ψ U * f U ^ 2) * (kernel C β U V * ψ V) := by
      dsimp [L, edge]
      ring
    simp_rw [he]
    rw [integral_const_mul, show (∫ V, kernel C β U V * ψ V ∂μ) = rho * ψ U from hψ U]
    ring
  have hrowInt : (∫ p, L p ∂μ.prod μ) = rho * ∫ U, ψ U ^ 2 * f U ^ 2 ∂μ := by
    calc
      _ = ∫ U, ∫ V, L (U,V) ∂μ ∂μ := integral_prod L hL
      _ = ∫ U, rho * (ψ U ^ 2 * f U ^ 2) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hrow)
      _ = _ := integral_const_mul ..
  have hex (p : Slice g l × Slice g l) : edge C β ψ p * (f p.1 - f p.2)^2 =
      (L p + L p.swap) - 2 * B p := by
    dsimp only [L,B]
    rw [hs]
    change _ = edge C β ψ p * f p.1 ^ 2 + edge C β ψ p * f p.2 ^ 2 - _
    ring
  change (1/2 : ℝ) * (∫ p, _ ∂μ.prod μ) = rho * (∫ U, _ ∂μ) - ∫ p, B p ∂μ.prod μ
  simp_rw [hex]
  have hA : Integrable (fun p => L p + L p.swap) (μ.prod μ) := hL.add hR
  have hC : Integrable (fun p => 2 * B p) (μ.prod μ) := hB.const_mul 2
  have hL' : Integrable L (μ.prod μ) := hL
  rw [integral_sub hA hC, integral_add hL' hR, integral_const_mul 2 B,
    integral_prod_swap L, hrowInt]
  ring

end
end YangMillsGroundForm
