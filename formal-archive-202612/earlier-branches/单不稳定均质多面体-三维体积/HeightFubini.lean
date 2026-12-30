import FlatFubini

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

variable (w : ℕ → P) (n : ℕ) (t : V)

def byHeight (f : Stack → ℝ) (z : ℝ) :=
  ∫ q in fiber w n t z, f (z,q)

/-- Fubini applies to a compact solid even with empty or singular slices. -/
theorem heights (f : Stack → ℝ) (hf : Continuous f) :
    Integrable (byHeight w n t f) ∧
    (∫ p in cone w n t, f p) = ∫ z : ℝ, byHeight w n t f z := by
  have K := coneCompact w n t
  have h : Integrable ((cone w n t).indicator f) (volume.prod volume) :=
    (integrable_indicator_iff K.measurableSet).mpr
      (ContinuousOn.integrableOn_compact K hf.continuousOn)
  have e : byHeight w n t f =
      fun z => ∫ q : Plane, (cone w n t).indicator f (z,q) := by
    funext z
    have m : MeasurableSet (fiber w n t z) :=
      K.measurableSet.preimage (measurable_const.prodMk measurable_id)
    rw [byHeight,← integral_indicator m]
    rfl
  rw [e,← integral_indicator K.measurableSet,Measure.volume_eq_prod]
  exact ⟨h.integral_prod_left,integral_prod _ h⟩

theorem scaled (H : ℝ) (high : 0<H) (g : ℝ → ℝ)
    (hz : ∀ z, z ∉ Set.Icc 0 H → g z=0) :
    (∫ z : ℝ, g z) = H * ∫ s in (0:ℝ)..1, g (H*s) := by
  have eq : (Set.Icc 0 H).indicator g = g := by
    funext z
    by_cases h : z ∈ Set.Icc 0 H
    · exact Set.indicator_of_mem h _
    rw [Set.indicator_of_notMem h,hz _ h]
  calc
    _ = ∫ z in Set.Icc 0 H, g z := by rw [← integral_indicator measurableSet_Icc,eq]
    _ = ∫ z in (0:ℝ)..H, g z := by
      rw [intervalIntegral.integral_of_le high.le,integral_Icc_eq_integral_Ioc]
    _ = _ := by
      simpa using (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) g H).symm

theorem slices (high : 0<t.z) (f : Stack → ℝ) (hf : Continuous f) :
    (∫ p in cone w n t, f p) =
      t.z * ∫ s in (0:ℝ)..1, ∫ q in planar (Chord.layer w t.p s) n, f (t.z*s,q) := by
  rw [(heights w n t f hf).2,scaled t.z high]
  · congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [byHeight,sectionAt w n t high hs]
  intro z hz
  simp [byHeight,sectionOutside w n t high hz]

def test3 (F : Form) (d : ℝ) (p : Stack) := test2 F (d*p.1) p.2

theorem testContinuous (F : Form) (d : ℝ) : Continuous (test3 F d) := by
  unfold test3 test2 Form.eval
  fun_prop

theorem stackMass (high : 0<t.z) : volume.real (cone w n t)=vol w n t := by
  simpa [setIntegral_const,planarArea,vol] using
    slices w n t high (fun _ => 1) continuous_const

theorem stackMoment (high : 0<t.z) (F : Form) (d : ℝ) :
    (∫ p in cone w n t, test3 F d p)=total w n t F d := by
  rw [slices w n t high _ (testContinuous F d)]
  simp only [test3,planarMoment,total,mul_assoc]

end
end Ambient
