import YangMillsCycleGeometry
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse YangMillsLeafActivity
open MeasureTheory Filter Set
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
variable {g : GaugeGroup}

theorem right_invariant (C : WilsonFamily g) : C.haar.IsMulRightInvariant := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  constructor
  intro a
  let ν := C.haar.map (· * a)
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const a).aemeasurable
  change ν = C.haar
  simpa using (measure_eq_div_smul ν C.haar (s := univ) (by simp) (by simp))

def spread {E : Type*} [PseudoMetricSpace E] (C : WilsonFamily g) (r : g.image → ℝ) (f : g.image → E) (y : E) :=
  ∫ u, r u * dist (f u) y ^ 2 ∂C.haar

/-- Only the ratio of the density to a short translate enters this comparison.
The density need neither be central nor have a useful global Haar floor. -/
theorem translation_bound {E : Type*} [PseudoMetricSpace E] (C : WilsonFamily g)
    (r : g.image → ℝ) (cr : Continuous r) (nr : ∀ u, 0 ≤ r u) (ir : (∫ u, r u ∂C.haar) = 1)
    (f : g.image → E) (cf : Continuous f) (iso : ∀ h x, dist (f (h*x)) (f h) = dist (f x) (f 1))
    (y : E) {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) {x : g.image}
    (hr : ∀ h, v*r h ≤ r (h*x)) : v * dist (f x) (f 1)^2 ≤ 4 * spread C r f y := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  let : C.haar.IsMulRightInvariant := right_invariant C
  let L (h : g.image) := r h * dist (f h) y ^ 2
  have hL : Continuous L := cr.mul ((cf.dist continuous_const).pow 2)
  have hI := compact_int C.haar hL
  have hJ : Integrable (fun h => L (h*x)) C.haar := compact_int _ (hL.comp (continuous_mul_const x))
  have hsum : Integrable (fun h => 2*(L (h*x)+L h)) C.haar := (hJ.add hI).const_mul _
  have bound (h : g.image) : r h * (v*dist (f x) (f 1)^2) ≤ 2*(L (h*x)+L h) := by
    have ht : dist (f x) (f 1) ≤ dist (f (h*x)) y + dist (f h) y := by
      rw [← iso h x,dist_comm (f h) y]
      exact dist_triangle ..
    have hpos : 0 ≤ dist (f x) (f 1) := dist_nonneg
    have hs := mul_self_le_mul_self hpos ht
    have hs' : dist (f x) (f 1)^2 ≤ 2*(dist (f (h*x)) y ^2 + dist (f h) y ^2) := by
      nlinarith [sq_nonneg (dist (f (h*x)) y - dist (f h) y)]
    have he := mul_le_mul_of_nonneg_left hs' (mul_nonneg hv (nr h))
    have ha := mul_le_mul_of_nonneg_right (hr h) (sq_nonneg (dist (f (h*x)) y))
    have hd := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (nr h) hv1) (sq_nonneg (dist (f h) y))
    dsimp only [L]
    linarith
  have hm := measurePreserving_mul_right C.haar x
  have ht : (∫ h, L (h*x) ∂C.haar) = ∫ h, L h ∂C.haar := by
    conv_rhs => rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hL.aestronglyMeasurable]
  have h := integral_mono ((compact_int C.haar cr).mul_const _) hsum bound
  rw [integral_mul_const,ir,one_mul,integral_const_mul,integral_add hJ hI,ht] at h
  change _ ≤ 4*(∫ h, L h ∂C.haar)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def barycenter (C : WilsonFamily g) (r : g.image → ℝ) (f : g.image → E) := ∫ z, r z • f z ∂C.haar

theorem spread_center (C : WilsonFamily g) (r : g.image → ℝ) (cr : Continuous r)
    (ir : (∫ u, r u ∂C.haar) = 1) (f : g.image → E) (cf : Continuous f) (hf : ∀ u, ‖f u‖ = 1) :
    spread C r f (barycenter C r f) = 1 - ‖barycenter C r f‖^2 := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let y := barycenter C r f
  let v (z : g.image) := r z • f z
  have cv : Continuous v := cr.smul cf
  have hinner := integral_inner (𝕜 := ℝ) (compact_int C.haar cv) y
  have hv : (∫ z, inner ℝ y (v z) ∂C.haar) = ‖y‖^2 := hinner.trans (real_inner_self_eq_norm_sq y)
  have pi (z : g.image) : r z * dist (f z) y ^2 =
      (r z + r z * ‖y‖^2) - 2 * inner ℝ y (v z) := by
    rw [dist_eq_norm,norm_sub_sq_real,hf,real_inner_comm y (f z)]
    simp only [v,real_inner_smul_right]
    ring
  have ia := compact_int C.haar cr
  have ib : Integrable (fun z => r z * ‖y‖^2) C.haar := ia.mul_const _
  have ic : Integrable (fun z => r z + r z * ‖y‖^2) C.haar := ia.add ib
  have he : Integrable (fun z => 2 * inner ℝ y (v z)) C.haar :=
    (compact_int C.haar (continuous_const.inner cv)).const_mul _
  change (∫ z, r z * dist (f z) y ^2 ∂C.haar) = 1-‖y‖^2
  simp_rw [pi]
  rw [integral_sub ic he,integral_add ia ib,integral_const_mul,integral_mul_const,hv,ir]
  ring

/-- Uniform on all unit orbits with unit displacement somewhere in the identity
component. The number of factors in the neighborhood depends only on the group and W. -/
theorem word_gap (C : WilsonFamily g) {W : Set g.image} {K : ℕ} (hK : 0 < K)
    (hcov : connectedComponent (1:g.image) ⊆ W^K) :
    ∀ (r : g.image → ℝ), Continuous r → (∀ u, 0 ≤ r u) → (∫ u, r u ∂C.haar) = 1 →
    ∀ v : ℝ, 0 < v → v ≤ 1 → (∀ x ∈ W, ∀ h, v*r h ≤ r (h*x)) →
    ∀ f : g.image → E, Continuous f → (∀ u, ‖f u‖ = 1) →
      (∀ h x, dist (f (h*x)) (f h) = dist (f x) (f 1)) →
      (∃ z ∈ connectedComponent (1:g.image), 1 ≤ dist (f z) (f 1)) →
      ‖barycenter C r f‖ ≤ 1-(1/(8*(K:ℝ)^2))*v := by
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  intro r cr nr ir v vp hv1 hr f cf hf iso hz
  let y := barycenter C r f
  let B := 4*spread C r f y / v
  have nn : 0 ≤ spread C r f y := integral_nonneg fun u => mul_nonneg (nr u) (sq_nonneg _)
  have bp : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) nn) vp.le
  have small (x : g.image) (hx : x ∈ W) : dist (f x) (f 1) ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ vp).mpr
    simpa only [mul_comm v] using translation_bound C r cr nr ir f cf iso y vp.le hv1 (hr x hx)
  obtain ⟨z,hz,hm⟩ := hz
  have hlong := hm.trans (word_displacement f iso small K z (hcov hz))
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hlong
  have hroot := Real.sq_sqrt bp
  have hstep : 1 ≤ (K:ℝ)^2 * B := by
    calc
      (1:ℝ) = 1*1 := by ring
      _ ≤ _ := hs
      _ = (K:ℝ)^2 * (Real.sqrt B)^2 := by ring
      _ = _ := by rw [hroot]
  have hvar : v ≤ (K:ℝ)^2 * (4*spread C r f y) := by
    dsimp only [B] at hstep
    rw [← mul_div_assoc] at hstep
    simpa using (le_div_iff₀ vp).mp hstep
  rw [show spread C r f y = 1-‖y‖^2 from spread_center C r cr ir f cf hf] at hvar
  change ‖y‖ ≤ 1-1/(8*(K:ℝ)^2)*v
  rw [one_div_mul_eq_div]
  suffices v/(8*(K:ℝ)^2) ≤ 1-‖y‖ by linarith
  apply (div_le_iff₀ (by positivity : 0 < 8*(K:ℝ)^2)).mpr
  nlinarith [mul_nonneg (sq_nonneg (1-‖y‖)) (sq_nonneg (K:ℝ))]

end
end YangMillsCycle
