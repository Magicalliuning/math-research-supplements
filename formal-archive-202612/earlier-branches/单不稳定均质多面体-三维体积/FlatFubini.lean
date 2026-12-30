import FiniteCone

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

variable (w : ℕ → P) (n : ℕ)

/-- A weighted strip, with the integral taken in the outer variable y. -/
theorem alongY (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in planar w n, f p.2) = ∫ y : ℝ, f y * width w n y := by
  have K := planarCompact w n
  let g (p : Plane) := f p.2
  have h : Integrable ((planar w n).indicator g) (volume.prod volume) :=
    (integrable_indicator_iff K.measurableSet).mpr
      (ContinuousOn.integrableOn_compact K (hf.comp continuous_snd).continuousOn)
  change (∫ p in planar w n, g p) = _
  rw [← integral_indicator K.measurableSet,Measure.volume_eq_prod,integral_prod_symm _ h]
  congr 1
  funext y
  have m : MeasurableSet (slice w n y) :=
    K.measurableSet.preimage (measurable_id.prodMk measurable_const)
  change (∫ x : ℝ, (slice w n y).indicator (fun _ => f y) x) = _
  rw [integral_indicator_const _ m,smul_eq_mul,mul_comm]
  rfl

theorem reflected (x : ℝ) :
    {y : ℝ | (x,y) ∈ planar w n} = Neg.neg ⁻¹' slice (rotated w) n x := by
  ext y
  exact (spinBody w n ⟨x,y⟩).symm

theorem alongX (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in planar w n, f p.1) = ∫ x : ℝ, f x * xwidth w n x := by
  have K := planarCompact w n
  let g (p : Plane) := f p.1
  have h : Integrable ((planar w n).indicator g) (volume.prod volume) :=
    (integrable_indicator_iff K.measurableSet).mpr
      (ContinuousOn.integrableOn_compact K (hf.comp continuous_fst).continuousOn)
  change (∫ p in planar w n, g p) = _
  rw [← integral_indicator K.measurableSet,Measure.volume_eq_prod,integral_prod _ h]
  congr 1
  funext x
  have m : MeasurableSet {y : ℝ | (x,y) ∈ planar w n} :=
    K.measurableSet.preimage (measurable_const.prodMk measurable_id)
  change (∫ y : ℝ, {y : ℝ | (x,y) ∈ planar w n}.indicator (fun _ => f x) y) = _
  rw [integral_indicator_const _ m,smul_eq_mul,mul_comm,Measure.real,reflected]
  have neg (s : Set ℝ) : volume (Neg.neg ⁻¹' s) = volume s := by
    simpa using Real.volume_preimage_mul_left (a:=-1) (by norm_num) s
  rw [neg]
  rfl

theorem planarArea : volume.real (planar w n) = inputArea w n := by
  simpa [setIntegral_const,inputArea] using alongY w n (fun _ => 1) continuous_const

def test2 (F : Form) (c : ℝ) (p : Plane) := F.eval ⟨p.1,p.2⟩ + c

theorem planarMoment (F : Form) (c : ℝ) :
    (∫ p in planar w n, test2 F c p) = inputMoment w n F + c * inputArea w n := by
  let K := planar w n
  have ok (g : Plane → ℝ) (hg : Continuous g) : IntegrableOn g K :=
    ContinuousOn.integrableOn_compact (planarCompact w n) hg.continuousOn
  simp only [test2,Form.eval]
  rw [integral_add (ok _ (by fun_prop)) (ok _ continuous_const),
    integral_add (ok _ (by fun_prop)) (ok _ continuous_const),
    integral_add (ok _ (by fun_prop)) (ok _ (by fun_prop)),
    integral_const_mul,integral_const_mul,setIntegral_const,setIntegral_const,
    alongX w n (fun x => x) continuous_id,alongY w n (fun y => y) continuous_id,
    planarArea,smul_eq_mul,smul_eq_mul,inputMoment]
  ring

end
end Ambient
