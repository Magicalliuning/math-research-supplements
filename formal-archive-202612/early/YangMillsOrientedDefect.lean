import YangMillsOSDefect
import YangMillsPeriodicHeat

/-! A positive three-time violation on a finite circle certifies forward
transition weight. The reverse orientation may have an unrelated spectral
measure. Its entire contribution has a definite sign. -/
namespace YangMillsOrientedDefect
open MeasureTheory Set Filter YangMillsOSRatio YangMillsPeriodicHeat
noncomputable section

def kernel (s E : ℝ) := Real.exp (-s*max E 0)

def oriented (σ τ : FiniteMeasure ℝ) (b L s : ℝ) :=
  b + heat σ s + heat τ (L-s)

private theorem kint (σ : FiniteMeasure ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (kernel s) (σ : Measure ℝ) := by
  apply (integrable_const (μ := (σ:Measure ℝ)) (1:ℝ)).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))).aestronglyMeasurable
  filter_upwards with E
  change ‖Real.exp (-s*max E 0)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right ..))

private theorem kadd (s t E : ℝ) : kernel (s+t) E = kernel s E * kernel t E := by
  unfold kernel
  rw [← Real.exp_add]
  congr 1
  ring

private theorem integral_defect (σ : FiniteMeasure ℝ) (m : ℝ) {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    defect m (heat σ s) (heat σ t) (heat σ u) =
      ∫ E, defect m (kernel s E) (kernel t E) (kernel u E) ∂(σ : Measure ℝ) := by
  have a : Integrable (fun E => kernel t E-kernel u E) (σ : Measure ℝ) := (kint σ ht).sub (kint σ hu)
  have b : Integrable (fun E => kernel s E-kernel t E) (σ : Measure ℝ) := (kint σ hs).sub (kint σ ht)
  unfold defect
  rw [integral_sub (a.const_mul (Real.exp m)) b,integral_const_mul,integral_sub (kint σ ht) (kint σ hu),
    integral_sub (kint σ hs) (kint σ ht)]
  rfl

private theorem factor (m a x : ℝ) :
    defect m a (a*x) (a*x*x) = a*((1-x)*(Real.exp m*x-1)) := by unfold defect; ring

/-- Reverse thermal propagation always decreases the signed reading. -/
theorem backward_nonpos (τ : FiniteMeasure ℝ) {m L s : ℝ} (hm : 0 ≤ m) (hL : s+2 ≤ L) :
    defect m (heat τ (L-s)) (heat τ (L-(s+1))) (heat τ (L-(s+2))) ≤ 0 := by
  rw [integral_defect _ _ (by linarith) (by linarith) (by linarith)]
  apply integral_nonpos
  intro E
  change defect m (kernel (L-s) E) (kernel (L-(s+1)) E) (kernel (L-(s+2)) E) ≤ 0
  let a := kernel (L-s) E
  let x := kernel (-1) E
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr (by simp)
  have hr := Real.one_le_exp_iff.mpr hm
  rw [show L-(s+1) = (L-s)+(-1) by ring,show L-(s+2) = ((L-s)+(-1))+(-1) by ring,
    kadd ((L-s)+(-1)) (-1), kadd (L-s) (-1),factor]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hr hx)))

theorem forward_window (σ : FiniteMeasure ℝ) (m : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    4*Real.exp m * defect m (heat σ s) (heat σ (s+1)) (heat σ (s+2)) ≤
      (Real.exp m-1)^2 * (σ : Measure ℝ).real (Ioo 0 m) := by
  let r := Real.exp m
  have hr : 0 < r := Real.exp_pos _
  have h1 : 0 ≤ s+1 := by linarith
  have h2 : 0 ≤ s+2 := by linarith
  rw [integral_defect _ _ hs h1 h2,← integral_const_mul]
  calc
    _ ≤ ∫ E, (Ioo 0 m).indicator (fun _ => (r-1)^2) E ∂(σ : Measure ℝ) := by
      apply integral_mono (((((kint σ h1).sub (kint σ h2)).const_mul r).sub
        ((kint σ hs).sub (kint σ h1))).const_mul _) ((integrable_const _).indicator measurableSet_Ioo)
      intro E
      change 4*r * defect m (kernel s E) (kernel (s+1) E) (kernel (s+2) E) ≤ (Ioo 0 m).indicator (fun _ => (r-1)^2) E
      rw [show s+2=(s+1)+1 by ring,kadd (s+1) 1,kadd s 1,factor]
      let x := kernel 1 E
      let a := kernel s E
      have ha : 0 ≤ a := (Real.exp_pos _).le
      have hA : a ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (le_max_right ..))
      have hx : x ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right ..))
      by_cases hE : E ∈ Ioo 0 m
      · rw [indicator_of_mem hE]
        have sharp := YangMillsOSDefect.scalar_window r x hr.le (Real.exp_pos _).le hx 0
        simp only [pow_zero,one_mul] at sharp
        by_cases h : 0 ≤ (1-x)*(r*x-1)
        · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h hA) (by positivity : 0 ≤ 4*r)).trans sharp
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*r)
            (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge h))).trans (sq_nonneg _)
      · rw [indicator_of_notMem hE]
        by_cases he : E ≤ 0
        · simp [kernel,max_eq_right he]
        · have hme : m ≤ E := le_of_not_gt (fun h => hE ⟨lt_of_not_ge he,h⟩)
          have p : r*x ≤ 1 := by
            dsimp [r,x,kernel]
            rw [max_eq_left (le_of_not_ge he),← Real.exp_add,Real.exp_le_one_iff]
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*r)
            (mul_nonpos_of_nonneg_of_nonpos ha
              (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr p)))
    _ = _ := by rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,mul_comm]

/-- Valid at each finite circumference, at all allowed starting times. -/
theorem oriented_window (σ τ : FiniteMeasure ℝ) (b : ℝ) {m s L : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hL : s+2 ≤ L) :
    4*Real.exp m * defect m (oriented σ τ b L s) (oriented σ τ b L (s+1)) (oriented σ τ b L (s+2)) ≤
      (Real.exp m-1)^2 * (σ : Measure ℝ).real (Ioo 0 m) := by
  have hb := backward_nonpos τ hm hL
  have hf := forward_window σ m hs
  have h : defect m (oriented σ τ b L s) (oriented σ τ b L (s+1)) (oriented σ τ b L (s+2)) =
      defect m (heat σ s) (heat σ (s+1)) (heat σ (s+2)) +
      defect m (heat τ (L-s)) (heat τ (L-(s+1))) (heat τ (L-(s+2))) := by
    unfold oriented defect
    ring
  rw [h, mul_add]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb)).trans hf

end
end YangMillsOrientedDefect
