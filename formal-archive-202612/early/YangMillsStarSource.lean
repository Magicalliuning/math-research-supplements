import YangMillsStarCover

namespace YangMillsStarSource
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPlaquette YangMillsReplica YangMillsStarCover MeasureTheory
open scoped BigOperators
noncomputable section
variable {l : ℕ+} {g : GaugeGroup}

abbrev Retained (hl : 2 ∣ l.val) := {e : Edge l // ¬chosen hl e}

def split (hl : 2 ∣ l.val) := MeasurableEquiv.piEquivPiSubtypeProd
  (fun _ : Edge l => g.image) (chosen hl)

def exterior (hl : 2 ∣ l.val) (v : Retained hl → g.image) : Configuration g l :=
  (split hl).symm ((fun _ => 1),v)

theorem assemble (hl : 2 ∣ l.val) (v : Retained hl → g.image) (z : Pivot hl → g.image) :
    (split hl).symm (z,v) = fill hl (exterior hl v) z := by
  funext e
  change (if h : chosen hl e then z ⟨e,h⟩ else v ⟨e,h⟩) = _
  by_cases h : chosen hl e
  · simp [h,fill]
  · simp [h,fill,exterior,split,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd]

/-- Joint, complex-valued source insertions are allowed with arbitrary overlap.
The two Haar factors in this disintegration live on disjoint coordinate sets. -/
theorem split_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hl : 2 ∣ l.val) (C : WilsonFamily g) (F : Configuration g l → E)
    (hi : Integrable F (prior C l)) :
    (∫ U, F U ∂prior C l) = ∫ v, ∫ z, F (fill hl (exterior hl v) z)
      ∂Measure.pi (fun _ : Pivot hl => C.haar) ∂Measure.pi (fun _ : Retained hl => C.haar) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let e := split (g := g) hl
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : Edge l => C.haar) (chosen hl)
  have hs := MeasurePreserving.symm e hp
  rw [← hs.integral_comp' F,integral_prod_symm]
  · simp only [e,assemble]
  · exact (hs.integrable_comp_emb e.symm.measurableEmbedding).mpr hi

/-- A normalized finite Wilson reading expressed entirely with the simultaneous
star weights and the very same joint source. -/
theorem wilson_reading (hl : 2 ∣ l.val) (C : WilsonFamily g) (β : ℝ)
    (F : Configuration g l → ℝ) (hF : Continuous F) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) =
      (∫ v, ∫ z, (∏ e, Real.exp (-β*localAction hl (exterior hl v) e (z e))) *
        F (fill hl (exterior hl v) z) ∂Measure.pi (fun _ : Pivot hl => C.haar)
          ∂Measure.pi (fun _ : Retained hl => C.haar)) /
      (∫ v : Retained hl → g.image, ∏ e, ∫ u, Real.exp (-β*localAction hl (exterior hl v) e u)
        ∂C.haar ∂Measure.pi (fun _ : Retained hl => C.haar)) := by
  have cR : Continuous (raw (g := g) (l := l) β) :=
    Real.continuous_exp.comp (continuous_const.mul energy_cont)
  rw [gibbs_integral,part,split_integral hl C (fun U => raw β U * F U) (prior_int C (cR.mul hF)),
      split_integral hl C _ (prior_int C cR)]
  simp_rw [marginal_weight,weight_split]

end
end YangMillsStarSource
