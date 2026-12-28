import YangMillsSurface
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace YangMillsBulkResponse
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def mean (C : WilsonFamily g) (t : ℝ) (F : Configuration g l → ℝ) :=
  ∫ U, F U ∂wilsonLaw g l t C.haar

def covariance (C : WilsonFamily g) (t : ℝ) (F G : Configuration g l → ℝ) :=
  mean C t (F*G) - mean C t F * mean C t G

private theorem avg_real (C : WilsonFamily g) (t : ℝ) (F : Configuration g l → ℝ) :
    avg (prior C l) (fun _ => 0) wilsonEnergy t (fun U => (F U : ℂ)) = (mean C t F : ℂ) := by
  have hw (U : Configuration g l) : YangMillsResponse.weight (fun _ => 0) wilsonEnergy t U = raw t U := by simp [YangMillsResponse.weight,raw,neg_mul]
  unfold avg num mean
  simp_rw [hw]
  rw [gibbs_integral]
  simp only [Pi.one_apply,mul_one,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_div,part]

theorem mean_deriv (C : WilsonFamily g) {F : Configuration g l → ℝ} (cf : Continuous F) (t : ℝ) :
    HasDerivAt (fun b => mean C b F) (-covariance C t F wilsonEnergy) t := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have h := avg_deriv (prior C l) (A := fun _ => 0) continuous_const energy_cont
    (Complex.continuous_ofReal.comp cf) t
  have he : (fun U => (F U : ℂ)) * (fun U => (wilsonEnergy U : ℂ)) =
      fun U => ((F U * wilsonEnergy U : ℝ) : ℂ) := by ext U; simp
  simp only [cov,Function.comp_def,he,avg_real] at h
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def,covariance,Pi.mul_def] using hr

def faces (l : ℕ+) : ℝ := Fintype.card (Face l)
private theorem faces_pos (l : ℕ+) : 0 < faces l := by
  let : Nonempty (Face l) := ⟨(0,⟨(0,1),by decide⟩)⟩
  unfold faces
  exact_mod_cast Fintype.card_pos (α := Face l)

def energyDensity (C : WilsonFamily g) (l : ℕ+) (t : ℝ) := mean C t (wilsonEnergy (l := l)) / faces l

def bulkSusceptibility (C : WilsonFamily g) (l : ℕ+) (t : ℝ) :=
  covariance C t (wilsonEnergy (l := l)) wilsonEnergy / faces l

private theorem mean_sum (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) {ι : Type*} [Fintype ι]
    (F : ι → Configuration g l → ℝ) (cF : ∀ i, Continuous (F i)) :
    mean C t (fun U => ∑ i, F i U) = ∑ i, mean C t (F i) :=
  integral_finsetSum _ (fun i _ => law_int C ht (cF i))

theorem susceptibility_sum (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) :
    bulkSusceptibility C l t =
      (∑ p : Face l, ∑ q : Face l, covariance C t (fun U => cost U p) (fun U => cost U q)) / faces l := by
  let f (p : Face l) (U : Configuration g l) := cost U p
  have hs : wilsonEnergy (g := g) (l := l) = fun U => ∑ p, f p U := rfl
  have h₂ : (wilsonEnergy (g := g) (l := l)) * wilsonEnergy = fun U => ∑ p, ∑ q, f p U * f q U := by
    ext U
    change (∑ p, f p U)*(∑ q, f q U) = _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hpair : mean (l := l) C t (wilsonEnergy * wilsonEnergy) = ∑ p, ∑ q, mean C t (f p * f q) := by
    rw [h₂, mean_sum C ht (fun p U => ∑ q, f p U * f q U)
      (fun p => continuous_finsetSum _ (fun q _ => (cost_cont p).mul (cost_cont q)))]
    exact Finset.sum_congr rfl fun p _ => mean_sum C ht (fun q U => f p U*f q U)
      (fun q => (cost_cont p).mul (cost_cont q))
  have hmul : (∑ p, mean C t (f p))*(∑ q, mean C t (f q)) =
      ∑ p, ∑ q, mean C t (f p) * mean C t (f q) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  unfold bulkSusceptibility covariance
  rw [hpair,hs,mean_sum C ht f cost_cont,hmul]
  simp only [f,Finset.sum_sub_distrib]

theorem susceptibility_nonneg (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ bulkSusceptibility C l t := by
  let μ := wilsonLaw g l t C.haar
  let : IsProbabilityMeasure μ := law_probability C ht
  let S := wilsonEnergy (g := g) (l := l)
  let a := mean C t S
  have ci : Continuous S := energy_cont
  have h (U) : (S U-a)^2 = S U*S U-2*a*S U+a^2 := by ring
  have hh : 0 ≤ ∫ U, (S U-a)^2 ∂μ := integral_nonneg (fun U => sq_nonneg (S U-a))
  simp_rw [h] at hh
  have c₂ : Integrable (fun U => S U*S U) μ := law_int C ht (ci.mul ci)
  have c₃ : Integrable (fun U => 2*a*S U) μ := (law_int C ht ci).const_mul _
  have cd : Integrable (fun U => S U*S U-2*a*S U) μ := c₂.sub c₃
  rw [integral_add cd (integrable_const (μ := μ) (a^2)), integral_sub c₂ c₃,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  apply div_nonneg _ (faces_pos l).le
  change 0 ≤ (∫ U, S U * S U ∂μ) - a*a
  change 0 ≤ (∫ U, S U * S U ∂μ) - 2*a*a + a^2 at hh
  nlinarith

theorem energy_density_small (C : WilsonFamily g) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, ∀ t, b ≤ t → ∀ l : ℕ+, |energyDensity C l t| < ε := by
  obtain ⟨b,hb⟩ := uniform_face_mean C hε
  refine ⟨max 0 b,fun t ht l => ?_⟩
  have h₀ := (le_max_left 0 b).trans ht
  have hp := faces_pos l
  have hs : mean C t (wilsonEnergy (l := l)) = ∑ p, mean C t (fun U => cost U p) :=
    mean_sum C h₀ _ cost_cont
  have hn : ∀ p : Face l, 0 ≤ mean C t (fun U => cost U p) :=
    fun p => integral_nonneg fun U => (unitary_trace_cost_bounds _).1
  rw [energyDensity,hs,abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun p _ => hn p) hp.le),div_lt_iff₀ hp]
  let : Nonempty (Face l) := ⟨(0,⟨(0,1),by decide⟩)⟩
  calc
    _ < ∑ _ : Face l, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hb t ((le_max_right ..).trans ht) l p)
    _ = _ := by simp [faces,mul_comm]

theorem susceptibility_tail (C : WilsonFamily g) (l : ℕ+) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (bulkSusceptibility C l) (Ioi a) ∧
    (∫ t in Ioi a, bulkSusceptibility C l t) = energyDensity C l a := by
  have hd (t : ℝ) : HasDerivAt (fun b => -energyDensity C l b) (bulkSusceptibility C l t) t := by
    have h := ((mean_deriv C (l := l) energy_cont t).div_const (faces l)).neg
    change HasDerivAt (fun b => -(mean C b wilsonEnergy / faces l)) (-(-covariance C t (wilsonEnergy (l := l)) wilsonEnergy / faces l)) t at h
    unfold energyDensity bulkSusceptibility
    simpa only [neg_div,neg_neg] using h
  have hl : Tendsto (energyDensity C l) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b,hb⟩ := energy_density_small C hε
    filter_upwards [eventually_ge_atTop b] with t ht
    simpa only [Real.dist_eq,sub_zero] using hb t ht l
  have hl' : Tendsto (fun t => -energyDensity C l t) atTop (𝓝 0) := by simpa using hl.neg
  have nn (t : ℝ) (ht : t ∈ Ioi a) := susceptibility_nonneg (l := l) C (ha.trans ht.le)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t) nn hl',by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t) nn hl'⟩

theorem running_tail (C : WilsonFamily g) (W : WilsonRegularity C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+), (∫ t in Ioi (C.beta N p), bulkSusceptibility C l t) < ε := by
  obtain ⟨b,hb⟩ := energy_density_small C hε
  filter_upwards [YangMillsInfrared.beta_eventually_exceeds W (max 0 b)] with N hN
  intro p l
  rw [(susceptibility_tail C l ((le_max_left ..).trans (hN p).le)).2]
  exact (le_abs_self _).trans_lt (hb _ ((le_max_right ..).trans (hN p).le) l)

end
end YangMillsBulkResponse
