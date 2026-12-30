import YangMillsPeriodicTransfer
import Mathlib.Tactic

/-! Cutting high magnetic costs on the actual periodic Wilson time slices. -/
namespace YangMillsMagneticCut
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsPeriodicTransfer YangMillsPlaquette
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def openChain (C : WilsonFamily g) (β : ℝ) : ℕ → Slice g l → ℝ
  | 0, _ => 1
  | n+1, U => ∫ V, slabWeight C β U V * openChain C β n V ∂boundaryHaar C l

/-- Exact open-chain numerator after discarding all spatial faces and the
wraparound time layer. Gauge group and coefficients are the original ones. -/
theorem openChain_eq (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (U : Slice g l) :
    openChain C β n U = (∫ x, incrementWeight β x ∂C.haar)^(3*l.val^3*n) := by
  induction n generalizing U with
  | zero => simp [openChain]
  | succ n ih =>
    simp only [openChain, ih,integral_mul_const,slab_row_mass C hβ,spatialEdge_count]
    rw [Nat.mul_succ,pow_add]
    ring

/-- The periodic trace integrand of the two-sided compression. The cut is
a slice event, so its two endpoint indicators appear exactly once in effect. -/
theorem projected_ring (C : WilsonFamily g) (β : ℝ) (Good : Slice g l → Prop)
    [DecidablePred Good] (U : Paths g l) :
    (∏ t : Time l,
      (if Good (U t) ∧ Good (U (t+1)) then
        halfWeight β (U t)*slabWeight C β (U t) (U (t+1))*halfWeight β (U (t+1))
       else 0)) =
       (if ∀ t, Good (U t) then slabRing C β U else 0) := by
  classical
  by_cases h : ∀ t, Good (U t)
  · simp [h,slabRing]
  · obtain ⟨t,ht⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

/-- The cost of rejecting one or more time layers needs only the one-cut
marginals. It applies directly to the original finite Wilson probability. -/
theorem any_cut {X I : Type*} [MeasurableSpace X] [Fintype I] (μ : Measure X)
    [IsFiniteMeasure μ] (bad : I → Set X) {ε : ℝ} (h : ∀ i, μ.real (bad i) ≤ ε) :
    μ.real (⋃ i, bad i) ≤ (Fintype.card I : ℝ)*ε := by
  exact (measureReal_iUnion_fintype_le bad).trans (by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)))

/-- Unnormalized error even for source insertions depending on temporal links. -/
theorem cut_reading {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (μ : Measure X) [IsFiniteMeasure μ] {bad : Set X}
    (hm : MeasurableSet bad) (F : X → V) (hi : Integrable F μ) {b : ℝ}
    (hb : ∀ x ∈ bad, ‖F x‖ ≤ b) :
    ‖(∫ x, F x ∂μ) - (∫ x in badᶜ, F x ∂μ)‖ ≤ b*μ.real bad := by
  rw [← integral_add_compl hm hi, add_sub_cancel_right]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hb

/-- Every flat torus holonomy satisfies every positive average-cost ceiling,
regardless of how many plaquettes are tested. -/
theorem flat_passes (i : SpaceAxis) (u : g.image)
    (S : Finset (SpatialSite l × SpatialDirections)) :
    ∑ p ∈ S, penalty (spatialFace (flatCut l i u) p.1 p.2.val.1 p.2.val.2) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  rw [flatCut_face i u p.1 _ _ p.2.property, YangMillsPlaquette.penalty_one]

end
end YangMillsMagneticCut
