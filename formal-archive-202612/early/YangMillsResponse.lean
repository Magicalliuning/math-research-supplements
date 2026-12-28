import YangMillsGibbs
namespace YangMillsResponse
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

def weight (A S : X → ℝ) (t : ℝ) (x : X) := Real.exp (A x-t*S x)
def num (A S : X → ℝ) (t : ℝ) (F : X → ℂ) := ∫ x, (weight A S t x : ℂ)*F x ∂μ
def avg (A S : X → ℝ) (t : ℝ) (F : X → ℂ) := num μ A S t F / num μ A S t 1
def cov (E : (X → ℂ) → ℂ) (F G : X → ℂ) := E (F*G)-E F*E G
def third (E : (X → ℂ) → ℂ) (F G J : X → ℂ) :=
  E ((F*G)*J)-E (F*G)*E J-E (F*J)*E G-E (G*J)*E F+2*E F*E G*E J

theorem compact_int {Y : Type*} [NormedAddCommGroup Y] {F : X → Y} (h : Continuous F) : Integrable F μ :=
  h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem weight_cont {A S : X → ℝ} (hA : Continuous A) (hS : Continuous S) (t : ℝ) :
    Continuous (weight A S t) := Real.continuous_exp.comp (hA.sub (continuous_const.mul hS))

theorem num_one_ne {A S : X → ℝ} (hA : Continuous A) (hS : Continuous S) (t : ℝ) :
    num μ A S t 1 ≠ 0 := by
  have h : 0 < ∫ x, weight A S t x ∂μ := integral_exp_pos (compact_int μ (weight_cont hA hS t))
  simpa [num, integral_complex_ofReal] using (Complex.ofReal_ne_zero.mpr h.ne')

theorem num_deriv {A S : X → ℝ} (hA : Continuous A) (hS : Continuous S) {F : X → ℂ}
    (hF : Continuous F) (t : ℝ) : HasDerivAt (fun s => num μ A S s F)
      (-num μ A S t (F*(fun x => (S x:ℂ)))) t := by
  let f (s : ℝ) (x : X) := (weight A S s x : ℂ)*F x
  let df (s : ℝ) (x : X) := -(f s x*(S x:ℂ))
  have cf (s) : Continuous (f s) := (Complex.continuous_ofReal.comp (weight_cont hA hS s)).mul hF
  have cd (s) : Continuous (df s) := ((cf s).mul (Complex.continuous_ofReal.comp hS)).neg
  let b (x : X) := Real.exp (|A x|+(|t|+1)*|S x|)*‖F x‖*|S x|
  have cb : Continuous b := ((Real.continuous_exp.comp (hA.abs.add (continuous_const.mul hS.abs))).mul hF.norm).mul hS.abs
  have hb (x : X) (s : ℝ) (hs : s ∈ Metric.ball t 1) : ‖df s x‖ ≤ b x := by
    have hst : |s-t| < 1 := hs
    have hs' : |s| ≤ |t|+1 := by
      calc
        |s| = |s-t+t| := by rw [sub_add_cancel]
        _ ≤ |s-t|+|t| := abs_add_le .. 
        _ ≤ _ := by linarith
    have he : A x-s*S x ≤ |A x|+(|t|+1)*|S x| := by
      have h := neg_abs_le (s*S x)
      rw [abs_mul] at h
      linarith [le_abs_self (A x), mul_le_mul_of_nonneg_right hs' (abs_nonneg (S x))]
    simp only [df, f, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), weight, b]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _)) (abs_nonneg _)
  have hd (x : X) (s : ℝ) : HasDerivAt (fun v => f v x) (df s x) s := by
    have hh := (((hasDerivAt_const s (A x)).sub ((hasDerivAt_id s).mul_const (S x))).exp.ofReal_comp).mul_const (F x)
    convert hh using 1 <;> first | rfl | (simp [f,df,weight,mul_assoc]; ring)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Metric.ball_mem_nhds t zero_lt_one) (Eventually.of_forall fun s => (cf s).aestronglyMeasurable)
    (compact_int μ (cf t)) (cd t).aestronglyMeasurable (Eventually.of_forall hb)
    (compact_int μ cb) (Eventually.of_forall fun x s _ => hd x s)).2
  simpa only [df,f,integral_neg,num,Pi.mul_apply,mul_assoc] using h

theorem avg_deriv {A S : X → ℝ} (hA : Continuous A) (hS : Continuous S) {F : X → ℂ}
    (hF : Continuous F) (t : ℝ) : HasDerivAt (fun s => avg μ A S s F)
      (-cov (avg μ A S t) F (fun x => (S x:ℂ))) t := by
  have h := (num_deriv μ hA hS hF t).div (num_deriv μ hA hS (F := 1) continuous_const t) (num_one_ne μ hA hS t)
  convert h using 1 <;> try rfl
  unfold cov avg
  rw [one_mul]
  field_simp [num_one_ne μ hA hS t]
  ring

theorem cov_deriv {A S : X → ℝ} (hA : Continuous A) (hS : Continuous S) {F G : X → ℂ}
    (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun s => cov (avg μ A S s) F G)
      (-third (avg μ A S t) F G (fun x => (S x:ℂ))) t := by
  have h := (avg_deriv μ hA hS (hF.mul hG) t).sub ((avg_deriv μ hA hS hF t).mul (avg_deriv μ hA hS hG t))
  convert h using 1 <;> try rfl
  unfold cov third
  ring

theorem response_integral {A S : X → ℝ} (hA : Continuous A) (hS : Continuous S) {F G : X → ℂ}
    (hF : Continuous F) (hG : Continuous G) (a b : ℝ) :
    cov (avg μ A S b) F G - cov (avg μ A S a) F G =
      -(∫ t in a..b, third (avg μ A S t) F G (fun x => (S x:ℂ))) := by
  have hc {H : X → ℂ} (hh : Continuous H) : Continuous (fun s => avg μ A S s H) :=
    continuous_iff_continuousAt.mpr fun t => (avg_deriv μ hA hS hh t).continuousAt
  have hJ := Complex.continuous_ofReal.comp hS
  have ht : Continuous (fun t => third (avg μ A S t) F G (fun x => (S x:ℂ))) := by
    unfold third
    fun_prop (disch := first | apply hc; fun_prop | assumption)
  rw [← intervalIntegral.integral_neg]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => cov_deriv μ hA hS hF hG t)
    (ht.neg.intervalIntegrable a b)).symm

end
end YangMillsResponse
