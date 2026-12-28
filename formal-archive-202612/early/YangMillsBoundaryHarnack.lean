import YangMillsWilsonTransfer
import YangMillsCut

/-! Boundary Harnack comparison for Wilson slabs with an arbitrary nonnegative
future weight. Spatial endpoint factors are stripped before comparing rows. -/
namespace YangMillsBoundaryHarnack
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer MeasureTheory Filter Set
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private instance imageCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

def AgreesOff (B : Finset (SpatialEdge l)) (U W : Slice g l) : Prop :=
  ∀ e, e ∉ B → U e = W e

theorem temporal_diff (B : Finset (SpatialEdge l)) {U W : Slice g l} (h : AgreesOff B U W)
    (V : Slice g l) (τ : Temporal g l) :
    temporalEnergy W V τ - temporalEnergy U V τ ≤ 2 * (B.card : ℝ) := by
  let A (S : Slice g l) (e : SpatialEdge l) :=
    1 - (mixed S V τ e).val.val.trace.re / ((g.n+1:ℕ):ℝ)
  change (∑ e, A W e) - (∑ e, A U e) ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ e ∈ B, (A W e - A U e) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      simp only [A,mixed,h e he,sub_self]
    _ ≤ ∑ _e ∈ B, (2 : ℝ) := Finset.sum_le_sum fun e _ => by
      have hU := (YangMillsWilsonLink.unitary_trace_cost_bounds (mixed U V τ e)).1
      have hW := (YangMillsWilsonLink.unitary_trace_cost_bounds (mixed W V τ e)).2
      dsimp [A]
      linarith
    _ = _ := by simp [mul_comm]

private theorem weight_int (C : WilsonFamily g) (β : ℝ) (U V : Slice g l) :
    Integrable (fun τ => Real.exp (-β * temporalEnergy U V τ)) (timeHaar C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : OpensMeasurableSpace (Temporal g l) :=
    Pi.opensMeasurableSpace (ι := SpatialSite l) (X := fun _ => g.image)
  have h : Continuous (fun τ => Real.exp (-β * temporalEnergy U V τ)) := by
    unfold temporalEnergy mixed
    apply Real.continuous_exp.comp
    apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro e _
    apply continuous_const.sub
    apply Continuous.div_const
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro i _
    apply Continuous.matrix_elem
    exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_const.mul ((continuous_apply _).mul (continuous_const.mul (continuous_apply _).inv))))
  exact h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem slab_compare (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (SpatialEdge l)) {U W : Slice g l} (h : AgreesOff B U W) (V : Slice g l) :
    slabWeight C β U V ≤ Real.exp (2*β*B.card) * slabWeight C β W V := by
  unfold slabWeight
  rw [← integral_const_mul]
  apply integral_mono (weight_int C β U V) ((weight_int C β W V).const_mul _)
  intro τ
  dsimp only
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (temporal_diff B h V τ) hβ]

def future (C : WilsonFamily g) (β : ℝ) (J : Slice g l → ℝ) (U : Slice g l) : ℝ :=
  ∫ V, slabWeight C β U V * J V ∂boundaryHaar C l

theorem future_compare (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (SpatialEdge l)) {U W : Slice g l} (h : AgreesOff B U W)
    (J : Slice g l → ℝ) (hn : ∀ V, 0 ≤ J V)
    (hi : ∀ S, Integrable (fun V => slabWeight C β S V * J V) (boundaryHaar C l)) :
    future C β J U ≤ Real.exp (2*β*B.card) * future C β J W := by
  unfold future
  rw [← integral_const_mul]
  apply integral_mono (hi U) ((hi W).const_mul _)
  intro V
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (slab_compare C hβ B h V) (hn V)

/-- The positive right eigenfunction after division by the local spatial
half-action has a log oscillation at most 2β per modified link. -/
theorem ground_compare (C : WilsonFamily g) {β rho : ℝ} (hβ : 0 ≤ β) (hr : 0 < rho)
    (B : Finset (SpatialEdge l)) {U W : Slice g l} (h : AgreesOff B U W)
    (ψ : Slice g l → ℝ) (hn : ∀ V, 0 ≤ ψ V)
    (hi : ∀ S, Integrable (fun V => slabWeight C β S V * (halfWeight β V * ψ V)) (boundaryHaar C l))
    (he : ∀ S, halfWeight β S * future C β (fun V => halfWeight β V * ψ V) S = rho * ψ S) :
    ψ U / halfWeight β U ≤ Real.exp (2*β*B.card) * (ψ W / halfWeight β W) := by
  have eqn (S : Slice g l) : rho * (ψ S / halfWeight β S) =
      future C β (fun V => halfWeight β V * ψ V) S := by
    rw [← mul_div_assoc, ← he S]
    field_simp [(halfWeight_bounds hβ S).1.ne']
  apply le_of_mul_le_mul_left (a := rho) _ hr
  rw [eqn, mul_left_comm rho, eqn]
  exact future_compare C hβ B h _ (fun V => mul_nonneg (halfWeight_bounds hβ V).1.le (hn V)) hi

/-- Normalized, future-tilted Markov rows admit a local likelihood comparison,
including the ground-state tilt. The exponent uses the number of changed links. -/
theorem normalized_compare (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (SpatialEdge l)) {U W : Slice g l} (h : AgreesOff B U W)
    (J : Slice g l → ℝ) (hn : ∀ V, 0 ≤ J V)
    (hi : ∀ S, Integrable (fun V => slabWeight C β S V * J V) (boundaryHaar C l))
    (hpos : ∀ S, 0 < future C β J S) (V : Slice g l) :
    slabWeight C β U V * J V / future C β J U ≤
      Real.exp (4*β*B.card) * (slabWeight C β W V * J V / future C β J W) := by
  let c := Real.exp (2*β*B.card)
  have cs : Real.exp (4*β*B.card) = c*c := by
    dsimp [c]
    rw [← Real.exp_add]
    congr 1
    ring
  have hnW : 0 ≤ slabWeight C β W V * J V := mul_nonneg
    ((Real.exp_pos _).le.trans (slabWeight_bounds C hβ W V).1) (hn V)
  have h1 : slabWeight C β U V * J V ≤ c * (slabWeight C β W V * J V) := by
    simpa only [c, mul_assoc] using mul_le_mul_of_nonneg_right (slab_compare C hβ B h V) (hn V)
  have h2 : future C β J W ≤ c * future C β J U :=
    future_compare C hβ B (fun e he => (h e he).symm) J hn hi
  rw [cs, ← mul_div_assoc, div_le_div_iff₀ (hpos U) (hpos W)]
  calc
    _ ≤ (c * (slabWeight C β W V * J V)) * (c * future C β J U) :=
      mul_le_mul h1 h2 (hpos W).le (mul_nonneg (Real.exp_pos _).le hnW)
    _ = _ := by ring

end
end YangMillsBoundaryHarnack
