import YangMillsSurface
namespace YangMillsNeutralSource
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def mass (J : Face l → ℂ) := ∑ p, ‖J p‖
def source (J : Face l → ℂ) (U : Configuration g l) : ℂ := ∑ p, J p * (cost U p : ℂ)
def majorant (J : Face l → ℂ) (U : Configuration g l) : ℝ := ∑ p, ‖J p‖ * cost U p

theorem source_cont (J : Face l → ℂ) : Continuous (source (g := g) J) := continuous_finsetSum _ fun p _ =>
  continuous_const.mul (Complex.continuous_ofReal.comp (cost_cont p))

theorem majorant_cont (J : Face l → ℂ) : Continuous (majorant (g := g) J) := continuous_finsetSum _ fun p _ =>
  continuous_const.mul (cost_cont p)

theorem norm_source (J : Face l → ℂ) (U : Configuration g l) : ‖source J U‖ ≤ majorant J U := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cost U p from (unitary_trace_cost_bounds _).1)]

private theorem norm_cap (J : Face l → ℂ) (U : Configuration g l) : majorant J U ≤ 2*mass J := by
  unfold majorant mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left (unitary_trace_cost_bounds _).2 (norm_nonneg _)).trans_eq (mul_comm ..)

private theorem exp_loss {R : ℝ} (z : ℂ) (hz : ‖z‖ ≤ 2*R) :
    ‖Complex.exp z-1‖ ≤ (2+Real.exp (2*R))*‖z‖ := by
  by_cases hs : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le hs).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (norm_nonneg _))
  · have h := norm_sub_le (Complex.exp z) 1
    rw [Complex.norm_exp,norm_one] at h
    have he := Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
    calc
      _ ≤ 2+Real.exp (2*R) := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_of_not_ge hs)

def loss (C : WilsonFamily g) (t : ℝ) (J : Face l → ℂ) :=
  ∫ U, ‖Complex.exp (source J U)-1‖ ∂wilsonLaw g l t C.haar

theorem majorant_mean (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) (J : Face l → ℂ) :
    (∫ U, majorant J U ∂wilsonLaw g l t C.haar) = ∑ p, ‖J p‖ * ∫ U, cost U p ∂wilsonLaw g l t C.haar := by
  unfold majorant
  rw [integral_finsetSum _ (fun p _ => (law_int C ht (cost_cont p)).const_mul ‖J p‖)]
  simp only [integral_const_mul]

/-- Uniform in the number and locations of faces carrying a complex source. -/
theorem loss_bound (C : WilsonFamily g) {t R δ : ℝ} (ht : 0 ≤ t) (J : Face l → ℂ)
    (hJ : mass J ≤ R) (hδ : 0 ≤ δ) (small : ∀ p : Face l, (∫ U, cost U p ∂wilsonLaw g l t C.haar) ≤ δ) :
    loss C t J ≤ (2+Real.exp (2*R))*R*δ := by
  let A := 2+Real.exp (2*R)
  let μ := wilsonLaw g l t C.haar
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs : (∫ U, majorant J U ∂μ) ≤ R*δ := by
    rw [majorant_mean C ht J]
    calc
      _ ≤ ∑ p, ‖J p‖*δ := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (small p) (norm_nonneg _)
      _ = mass J*δ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ hδ
  calc
    loss C t J ≤ ∫ U, A*majorant J U ∂μ := integral_mono (law_int C ht
      (((Complex.continuous_exp.comp (source_cont J)).sub continuous_const).norm))
      ((law_int C ht (majorant_cont J)).const_mul _) (fun U =>
        (exp_loss _ ((norm_source J U).trans ((norm_cap J U).trans (by linarith)))).trans
          (mul_le_mul_of_nonneg_left (norm_source J U) hA))
    _ ≤ A*(R*δ) := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hs hA
    _ = _ := (mul_assoc ..).symm

theorem running_loss (C : WilsonFamily g) (W : WilsonRegularity C) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (J : Face l → ℂ), mass J ≤ R → loss C (C.beta N p) J < ε := by
  let K := (2+Real.exp (2*R))*(R+1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨b,hb⟩ := uniform_face_mean C (div_pos hε hK)
  filter_upwards [YangMillsInfrared.beta_eventually_exceeds W (max 0 b)] with N hn
  intro p l J hj
  have d := loss_bound C ((le_max_left ..).trans (hn p).le) J hj (div_pos hε hK).le
    (fun j => (hb _ ((le_max_right ..).trans (hn p).le) l j).le)
  apply d.trans_lt
  calc
    _ < K*(ε/K) := by
      apply mul_lt_mul_of_pos_right _ (div_pos hε hK)
      dsimp [K]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ _ hK.ne'

def partitionRatio (C : WilsonFamily g) (t : ℝ) (J : Face l → ℂ) : ℂ :=
  ∫ U, Complex.exp (source J U) ∂wilsonLaw g l t C.haar

theorem partition_close (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) (J : Face l → ℂ) :
    ‖partitionRatio C t J-1‖ ≤ loss C t J := by
  let μ := wilsonLaw g l t C.haar
  let : IsProbabilityMeasure μ := law_probability C ht
  have hi : Integrable (fun U => Complex.exp (source J U)) μ :=
    finite_continuous_integrable C ht (Complex.continuous_exp.comp (source_cont J))
  have h : (∫ U, Complex.exp (source J U)-1 ∂μ) = partitionRatio C t J-1 := by
    rw [integral_sub hi (integrable_const (1:ℂ)),integral_const,probReal_univ,one_smul]; rfl
  rw [← h]
  exact norm_integral_le_integral_norm _

theorem running_zero_free (C : WilsonFamily g) (W : WilsonRegularity C) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (J : Face l → ℂ), mass J ≤ R → partitionRatio C (C.beta N p) J ≠ 0 := by
  filter_upwards [running_loss C W hR zero_lt_one,YangMillsInfrared.beta_eventually_exceeds W 0] with N hn h₀
  intro p l J hj hz
  have h := (partition_close C (h₀ p).le J).trans_lt (hn p l J hj)
  simp [hz] at h

end
end YangMillsNeutralSource
