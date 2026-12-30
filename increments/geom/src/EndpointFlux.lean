import CoordinateRoof

/-! A finite-difference boundary estimate. The lower estimate works
even if both endpoints of a coordinate slice are positive. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open Wang.Steiner
namespace Wang.Radial

lemma endpoint_identity {f : ℝ → ℝ} (hf : Continuous f) (a b s : ℝ) (hab : a ≤ b) :
    (∫ t in Icc a b, f t - s * f (s*t)) =
      ∫ r in s..1, (b * f (b*r) - a * f (a*r)) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      ((show Continuous fun t => s * f (s*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub
      ((show Continuous fun t => b * f (b*t) by fun_prop).intervalIntegrable _ _)
      ((show Continuous fun t => a * f (a*t) by fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.mul_integral_comp_mul_left,
    mul_one,mul_comm b s,mul_comm a s]
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (s*a) a) (hf.intervalIntegrable a b),
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (s*a) (s*b)) (hf.intervalIntegrable (s*b) b)]

lemma endpoint_bounds {f : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f)
    {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ _ : ℝ in Icc a b, (1-s)*f (s*b)) ≤ (∫ t in Icc a b, f t - s * f (s*t)) ∧
    (a = 0 → (∫ t in Icc a b, f t - s * f (s*t)) ≤
      ∫ _ : ℝ in Icc a b, (1-s)*f b) := by
  have hc : Continuous (fun r => b * f (b*r) - a * f (a*r)) := by fun_prop
  have he (z : ℝ) : (∫ _ : ℝ in Icc a b, (1-s)*z) =
      ∫ _ in s..1, (b-a)*z := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    ring
  rw [endpoint_identity hf a b s hab, he, he]
  constructor
  · apply intervalIntegral.integral_mono_on hs.2 (intervalIntegrable_const)
      (hc.intervalIntegrable _ _)
    intro r hr
    have hr' := hs.1.trans hr.1
    have h1 := mul_le_mul_of_nonneg_left (hm (show s*b ≤ b*r by
        rw [mul_comm s]; exact mul_le_mul_of_nonneg_left hr.1 (ha.trans hab)))
      (sub_nonneg.mpr hab)
    have h2 := mul_le_mul_of_nonneg_left (hm (mul_le_mul_of_nonneg_right hab hr')) ha
    linarith
  · intro ha0
    apply intervalIntegral.integral_mono_on hs.2 (hc.intervalIntegrable _ _)
      (intervalIntegrable_const)
    intro r hr
    rw [ha0,zero_mul,sub_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (hm (mul_le_of_le_one_right (ha.trans hab) hr.2))
      (ha.trans hab)

variable {k : ℕ} {K : Set (Vec (k+1))}

def step (i : Fin (k+1)) (s : ℝ) (x : Vec (k+1)) :=
  line i (omitCoord i x) (s * x i)

lemma step_line (i : Fin (k+1)) (s : ℝ) (u : Vec k) (t : ℝ) :
    step i s (line i u t) = line i u (s*t) := by rw [step,omit_line,same]

lemma step_cont (i : Fin (k+1)) (s : ℝ) : Continuous (step i s) := by
  apply continuous_pi
  intro j
  refine i.succAboveCases ?_ (fun _ => ?_) j
  · simp only [step,same]; fun_prop
  · simp only [step,other,omitCoord]; fun_prop

lemma line_mono (i : Fin (k+1)) (u : Vec k) : Monotone (line i u) := by
  intro a b hab j
  refine i.succAboveCases ?_ (fun _ => ?_) j
  · simpa only [same] using hab
  · rw [other,other]

def Grounded (K : Set (Vec (k+1))) : Prop :=
  ∀ i : Fin (k+1), ∀ u : Vec k, ∀ t : ℝ, line i u t ∈ K → line i u 0 ∈ K

lemma flux_slices (hk : IsCompact K) (hv : Convex ℝ K) (hn : ∀ x ∈ K, 0 ≤ x)
    (i : Fin (k+1)) (u : Vec k) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {f : Vec (k+1) → ℝ} (hf : Continuous f) (hm : Monotone f) :
    (∫ t in line i u ⁻¹' K, (1-s)*f (step i s (roof K i (line i u t)))) ≤
      (∫ t in line i u ⁻¹' K, f (line i u t) - s*f (step i s (line i u t))) ∧
    (Grounded K →
      (∫ t in line i u ⁻¹' K, f (line i u t) - s*f (step i s (line i u t))) ≤
        ∫ t in line i u ⁻¹' K, (1-s)*f (roof K i (line i u t))) := by
  rcases (line i u ⁻¹' K).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨a,ha,hab,he⟩ := slice_bounds hk hv hn i u h
  simp only [he,roof_line,step_line]
  have hu := endpoint_bounds (hf.comp (line_cont i u)) (hm.comp (line_mono i u)) ha hab hs
  refine ⟨hu.1,fun hg => hu.2 (le_antisymm ?_ ha)⟩
  obtain ⟨t,ht⟩ := h
  have h0 : 0 ∈ line i u ⁻¹' K := hg i u t ht
  rw [he] at h0
  exact h0.1

lemma flux (hk : IsCompact K) (hv : Convex ℝ K) (hn : ∀ x ∈ K, 0 ≤ x)
    (i : Fin (k+1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (f : Test (Vec (k+1))) (hm : Monotone f) :
    (1-s)*(∫ x, f (step i s (roof K i x)) ∂uniform volume K) ≤
      (∫ x, f x ∂uniform volume K) - s * (∫ x, f (step i s x) ∂uniform volume K) ∧
    (Grounded K → (∫ x, f x ∂uniform volume K) - s * (∫ x, f (step i s x) ∂uniform volume K)
      ≤ (1-s)*(∫ x, f (roof K i x) ∂uniform volume K)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hi {g : Vec (k+1) → Vec (k+1)} (hg : Measurable g) :
      Integrable (fun x => f (g x)) (volume.restrict K) :=
    Integrable.of_bound (f.continuous.measurable.comp hg).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have h1 := (hi ((step_cont i s).measurable.comp (roof_meas hk i))).const_mul (1-s)
  have h2 := (f.integrable (volume.restrict K)).sub
    ((hi (step_cont i s).measurable).const_mul s)
  have h3 := (hi (roof_meas hk i)).const_mul (1-s)
  obtain ⟨hl,hil⟩ := split_lines hk i h1
  obtain ⟨hc,hic⟩ := split_lines hk i h2
  obtain ⟨hr,hir⟩ := split_lines hk i h3
  simp only [Pi.sub_apply,Function.comp_apply] at hc hl
  rw [integral_const_mul] at hl hr
  rw [integral_sub (f.integrable _) ((hi (step_cont i s).measurable).const_mul s),
    integral_const_mul] at hc
  simp only [uniform,integral_smul_measure,smul_eq_mul,mul_left_comm s
    ((volume K)⁻¹).toReal,mul_left_comm (1-s) ((volume K)⁻¹).toReal,← mul_sub,hl,hc,hr]
  constructor
  · exact mul_le_mul_of_nonneg_left (integral_mono hil hic
      (fun u => (flux_slices hk hv hn i u hs f.continuous hm).1)) ENNReal.toReal_nonneg
  · intro hg
    exact mul_le_mul_of_nonneg_left (integral_mono hic hir
      (fun u => (flux_slices hk hv hn i u hs f.continuous hm).2 hg)) ENNReal.toReal_nonneg

end Wang.Radial
