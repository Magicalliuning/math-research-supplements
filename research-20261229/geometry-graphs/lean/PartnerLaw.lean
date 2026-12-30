import JointMoment
import PartnerDual

noncomputable section
open MeasureTheory Set
namespace CentralInterval

def uniformI (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2*R)⁻¹ • volume.restrict (Ioc (-R) R)

def halfMix (μ ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • (μ+ν)

theorem uniform_prob {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (uniformI R) := by
  constructor
  rw [uniformI,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,Real.volume_Ioc,← ENNReal.ofReal_mul (by positivity),
    show R- -R=2*R by ring,inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem uniform_expect {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformI R) = mass f R / (2*R) := by
  rw [uniformI,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    mass,intervalIntegral.integral_of_le (by linarith : -R ≤ R),div_eq_inv_mul]

theorem half_prob (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (halfMix μ ν) := by
  constructor
  rw [halfMix,Measure.smul_apply,smul_eq_mul,Measure.add_apply,measure_univ,measure_univ,
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem half_expect (μ ν : Measure ℝ) {f : ℝ → ℝ} (hf : Integrable f μ) (hj : Integrable f ν) :
    (∫ x, f x ∂halfMix μ ν) = ((∫ x, f x ∂μ)+(∫ x, f x ∂ν))/2 := by
  rw [halfMix,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,
    integral_add_measure hf hj]
  ring

def partnerLaw (R : ℝ) (μ : Measure ℝ) : Fin 3 → Measure ℝ :=
  ![halfMix μ (uniformI R),uniformI R,uniformI R]

lemma partners_test {R : ℝ} (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hm : (∫ x, x ∂μ) = 0) (F : Fin 3 → BoundedContinuousFunction ℝ ℝ) (b : ℝ)
    (hb : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R,
      x+y+z = 0 → b ≤ F 0 x + F 1 y + F 2 z) :
    b ≤ ∑ i, ∫ y, F i y ∂partnerLaw R μ i := by
  let f := fun x => F 0 x - b
  let g := fun y => (F 1 y + F 2 y)/2
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h : Partners R f g := by
    intro x hx y hy z hz he
    unfold f g
    linarith only [hb x hx y hy z hz he,hb x hx z hz y hy (by linarith only [he])]
  have hp := partners_dual hR hf hg h μ hs hm
  have hu := uniform_prob hR
  have hzero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      (∫ x, f x ∂ν) = (∫ x, F 0 x ∂ν)-b := by
    unfold f
    rw [integral_sub ((F 0).integrable ν) (integrable_const _),integral_const,probReal_univ,
      one_smul]
  have hother : (∫ x, g x ∂uniformI R) =
      ((∫ x, F 1 x ∂uniformI R)+(∫ x, F 2 x ∂uniformI R))/2 := by
    unfold g
    rw [integral_div,integral_add ((F 1).integrable _) ((F 2).integrable _)]
  rw [probReal_univ,one_mul,hzero,add_div,mul_div_assoc,
    ← uniform_expect hR f,← uniform_expect hR g,hzero,hother] at hp
  rw [Fin.sum_univ_three]
  change b ≤ (∫ x, F 0 x ∂halfMix μ (uniformI R)) +
    (∫ x, F 1 x ∂uniformI R) + (∫ x, F 2 x ∂uniformI R)
  rw [half_expect μ _ ((F 0).integrable _) ((F 0).integrable _)]
  linarith

/-- One half of any centred distribution on the interval, topped up with
uniform measure, can be balanced by two entirely uniform partners. -/
theorem partners_coupling {R : ℝ} (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hm : (∫ x, x ∂μ) = 0) :
    ∃ π : Measure (Fin 3 → ℝ), IsProbabilityMeasure π ∧
       (∀ᵐ x ∂π, (∀ i, x i ∈ Icc (-R) R) ∧ ∑ i, x i = 0) ∧
       ∀ i, π.map (fun x => x i) = partnerLaw R μ i := by
  let K := {x : Fin 3 → ℝ | (∀ i, x i ∈ Icc (-R) R) ∧ ∑ i, x i = 0}
  have hc : IsCompact K :=
    (isCompact_pi_infinite (fun _ : Fin 3 => isCompact_Icc (a := -R) (b := R))).inter_right
      (isClosed_eq (by fun_prop : Continuous (fun x : Fin 3 → ℝ => ∑ i, x i)) continuous_const)
  have hu := uniform_prob hR
  have hpr : ∀ i, IsProbabilityMeasure (partnerLaw R μ i) := by
    intro i
    fin_cases i
    · exact half_prob _ _
    · exact hu
    · exact hu
  apply JointMoment.joint hc (partnerLaw R μ)
  intro F
  let φ := fun x : Fin 3 → ℝ => ∑ i, F i (x i)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hne : K.Nonempty := ⟨fun _ => 0,fun _ => ⟨by linarith,by linarith⟩,by simp⟩
  obtain ⟨Y,hY,hmin⟩ := hc.exists_isMinOn hne hφ.continuousOn
  refine ⟨Y,hY,partners_test hR μ hs hm F (φ Y) ?_⟩
  intro x hx y hy z hz he
  have hx' : ![x,y,z] ∈ K := by
    refine ⟨?_,?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · rw [Fin.sum_univ_three]
      exact he
  have hh := hmin hx'
  change φ Y ≤ ∑ i, F i (![x,y,z] i) at hh
  rw [Fin.sum_univ_three] at hh
  exact hh

#print axioms partners_test
#print axioms partners_coupling
end CentralInterval
