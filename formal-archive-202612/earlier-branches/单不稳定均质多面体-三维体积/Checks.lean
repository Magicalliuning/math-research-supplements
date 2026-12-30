import Rigid
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

variable (w : ℕ → P) (n : ℕ) (t : V)

theorem firstSlice (high : 0<t.z) : fiber w n t 0=planar w n := by
  have h := sectionAt w n t high (s:=0) (Set.left_mem_Icc.mpr zero_le_one)
  have e : Chord.layer w t.p 0=w := by
    funext i
    simp [Chord.layer,mixP]
  simpa [e] using h

theorem lastSlice (high : 0<t.z) : fiber w n t t.z={xy t.p} := by
  have h := sectionAt w n t high (s:=1) (Set.right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at h
  rw [h,planarHull]
  have e : points (Chord.layer w t.p 1) n={xy t.p} := by
    simp [points,Chord.layer,mixP]
  rw [e,convexHull_singleton]

theorem lastNull (high : 0<t.z) : volume (fiber w n t t.z)=0 := by
  rw [lastSlice w n t high,xy,← Set.singleton_prod_singleton,Measure.volume_eq_prod,
    Measure.prod_prod,measure_singleton,zero_mul]

theorem integrableSlices (high : 0<t.z) (f : Stack → ℝ) (hf : Continuous f) :
    IntervalIntegrable (fun s =>
      ∫ q in planar (Chord.layer w t.p s) n, f (t.z*s,q)) volume 0 1 := by
  have h := (heights w n t f hf).1.comp_mul_left' high.ne'
  apply IntervalIntegrable.congr _ h.intervalIntegrable
  intro s hs
  rw [Set.uIoc_of_le zero_le_one] at hs
  simp only [byHeight,sectionAt w n t high (Set.Ioc_subset_Icc_self hs)]

theorem integrableTotal (high : 0<t.z) (F : Form) (d : ℝ) :
    IntervalIntegrable (fun s => inputMoment (Chord.layer w t.p s) n F +
      d*t.z*s*inputArea (Chord.layer w t.p s) n) volume 0 1 := by
  simpa only [test3,planarMoment,mul_assoc] using
    integrableSlices w n t high (test3 F d) (testContinuous _ _)

theorem integrableVol (high : 0<t.z) :
    IntervalIntegrable (fun s => inputArea (Chord.layer w t.p s) n) volume 0 1 := by
  simpa [setIntegral_const,planarArea] using
    integrableSlices w n t high (fun _ => 1) continuous_const

theorem worldMoment (K : Set E) (c : IsCompact K) (pos : 0<volume.real K)
    (F : Form) (d : ℝ) :
    (∫ x in K, affine3 F d x) = volume.real K * affine3 F d (centre3 K) := by
  have ok (g : E → ℝ) (hg : Continuous g) : IntegrableOn g K :=
    ContinuousOn.integrableOn_compact c hg.continuousOn
  simp only [affine3,Form.eval,coord K c]
  rw [integral_add (ok _ (by fun_prop)) (ok _ (by fun_prop)),
    integral_add (ok _ (by fun_prop)) (ok _ continuous_const),
    integral_add (ok _ (by fun_prop)) (ok _ (by fun_prop)),integral_const_mul,
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul]
  field_simp

end
end Ambient
