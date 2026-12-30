import Converse
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Measure
namespace Attain
open Shadow Chord Ambient
noncomputable section

open MeasureTheory

/-- Any compact convex body of positive volume has its volume centre in the interior. -/
theorem centreInterior {K : Set E} (comp : IsCompact K) (cv : Convex ℝ K)
    (pos : 0 < volume.real K) : centre3 K ∈ interior K := by
  have h₀ : volume (interior K) ≠ 0 := by
    rw [measure_interior_of_null_frontier (cv.addHaar_frontier volume)]
    exact (measureReal_ne_zero_iff comp.measure_lt_top.ne).mp pos.ne'
  obtain ⟨x,hx⟩ := show (interior K).Nonempty from
    Set.nonempty_iff_ne_empty.mpr (fun e => h₀ (by rw [e, measure_empty]))
  obtain ⟨ε,hε,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  let μ : Measure E := volume.restrict K
  let _ : IsFiniteMeasure μ := ⟨by simpa [μ] using comp.measure_lt_top (μ := volume)⟩
  have hμ : μ (Metric.closedBall x ε) ≠ 0 := by
    rw [show μ = volume.restrict K from rfl,Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_left.mpr (hB.trans interior_subset)]
    exact (Metric.measure_closedBall_pos volume x hε).ne'
  have hI : Integrable (fun x : E => x) μ :=
    ContinuousOn.integrableOn_compact comp continuous_id.continuousOn
  have h : (⨍ x in K, x ∂volume) ∈ interior K := by
    apply cv.average_mem_interior_of_set (μ:=μ) (f:=fun x => x) hμ
      (ae_restrict_mem comp.measurableSet) hI
    exact hB ((convex_closedBall x ε).set_average_mem (f:=fun y => y)
      Metric.isClosed_closedBall hμ (measure_ne_top _ _) (ae_restrict_mem measurableSet_closedBall)
      hI.integrableOn)
  rw [setAverage_eq] at h
  exact h

end
end Attain
