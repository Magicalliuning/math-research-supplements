import YangMillsDampedGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace YangMillsFiniteShift
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance YangMillsLightfrontWindow YangMillsDampedGradient
open Set MeasureTheory
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

def response (p : Spacetime) := Real.exp (-time p)*(1-Real.cos (p 0))
private def profile (x : ℝ) := Real.exp (-x)*(1-Real.cos x)

private theorem slope (x : ℝ) : HasDerivAt profile
    (Real.exp (-x)*(Real.sin x+Real.cos x-1)) x := by
  unfold profile
  convert! (((hasDerivAt_id x).neg.exp).mul ((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x))) using 1; simp; ring

theorem profile_le {x : ℝ} (hx : 0 ≤ x) : profile x ≤ Real.exp (-(Real.pi/2)) := by
  let s := Real.pi/2
  have hs : 0 < s := Real.pi_div_two_pos
  have endpt : profile s=Real.exp (-s) := by simp [profile,s]
  have diff : Differentiable ℝ profile := fun t => (slope t).differentiableAt
  by_cases hxs : x ≤ s
  · have hinc : MonotoneOn profile (Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) diff.continuous.continuousOn diff.differentiableOn
      intro t ht
      obtain ⟨hl,hr⟩ := interior_subset ht
      have sn := Real.sin_nonneg_of_nonneg_of_le_pi hl (hr.trans (by dsimp [s]; linarith [Real.pi_pos]))
      have cs := Real.cos_nonneg_of_mem_Icc (x := t) ⟨by dsimp [s] at *; linarith [Real.pi_pos],hr⟩
      rw [(slope t).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have hh : 1 ≤ Real.sin t+Real.cos t := by
        apply (sq_le_sq₀ zero_le_one (add_nonneg sn cs)).mp
        nlinarith [Real.sin_sq_add_cos_sq t,mul_nonneg sn cs]
      linarith
    exact (hinc ⟨hx,hxs⟩ ⟨hs.le,le_rfl⟩ hxs).trans_eq endpt
  by_cases hxp : x ≤ Real.pi
  · have hdec : AntitoneOn profile (Icc s Real.pi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) diff.continuous.continuousOn diff.differentiableOn
      intro t ht
      obtain ⟨hl,hr⟩ := interior_subset ht
      rw [(slope t).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hl (by linarith [Real.pi_pos] : t ≤ Real.pi+Real.pi/2)
      linarith [Real.sin_le_one t]
    exact (hdec ⟨le_rfl,by dsimp [s]; linarith [Real.pi_pos]⟩ ⟨le_of_not_ge hxs,hxp⟩ (le_of_not_ge hxs)).trans_eq endpt
  · have big : 2 ≤ Real.exp (x-s) := by
      have hh := Real.add_one_le_exp (x-s)
      dsimp [s] at *; linarith [Real.pi_gt_three]
    calc
      profile x ≤ Real.exp (-x)*2 := mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos x]) (Real.exp_pos _).le
      _ ≤ Real.exp (-x)*Real.exp (x-s) := mul_le_mul_of_nonneg_left big (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem cone_ceiling {p : Spacetime} (hc : p ∈ forwardCone) : response p ≤ Real.exp (-(Real.pi/2)) := by
  have hx := YangMillsAxialLorentz.axial_le_time hc
  calc
    _ ≤ Real.exp (-|p 0|)*(1-Real.cos (p 0)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) (sub_nonneg.mpr (Real.cos_le_one _))
    _ = profile |p 0| := by simp [profile]
    _ ≤ _ := profile_le (abs_nonneg _)

/-- A three-translation Gram estimate gives the indicated open mass band
on the same theory, without differentiating the fields. -/
theorem band_of_gram (T : WightmanTheory H L) (w : T.W0) {m : ℝ} (hm : 0 < m)
    (gram : ∀ v, (∫ p, response p ∂T.energyMomentum.diagonal v) ≤
      Real.exp (-Real.sqrt ((Real.pi/2)^2+m^2)) * ‖v‖^2) :
    T.energyMomentum.projection (band m) = 0 := by
  let s := Real.pi/2
  have hs : 0 < s := Real.pi_div_two_pos
  have cf : Continuous response := by unfold response time; fun_prop
  have inte (v : H.carrier) : Integrable response (T.energyMomentum.diagonal v) := by
    apply (integrable_const (μ := T.energyMomentum.diagonal v) (Real.exp (-s))).mono' cf.aestronglyMeasurable
    have supp : ∀ᵐ p ∂T.energyMomentum.diagonal v, p ∈ (T.energyMomentum.diagonal v).support := Measure.support_mem_ae
    filter_upwards [supp] with p hp
    have pos : 0 ≤ response p := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))
    simpa only [Real.norm_eq_abs,abs_of_nonneg pos] using cone_ceiling (in_cone T w (mem_iUnion.mpr ⟨v,hp⟩))
  have point := (YangMillsSpectralCompression.readings_iff T.energyMomentum response cf inte (Real.exp (-Real.sqrt (s^2+m^2)))).mp
    (fun v => by simpa only [integral_const,YangMillsSpectralCompression.total_mass,smul_eq_mul,mul_comm] using gram v)
  apply (open_zero _ (band_open m)).mpr
  intro p hp hlow
  obtain ⟨ht,hl⟩ := hlow
  have hx := (sq_le_sq₀ (abs_nonneg (p 0)) ht.le).mpr (YangMillsAxialLorentz.axial_le_time (in_cone T w hp))
  rw [sq_abs] at hx
  have hn : 0 ≤ transverseSq p := sub_nonneg.mpr hx
  have lt : transverseSq p < m^2 := by unfold transverseSq; nlinarith [(sq_lt_sq₀ ht.le hm.le).mpr hl,sq_nonneg (p 0)]
  let r := Real.sqrt (s^2+transverseSq p)
  have positive : 0 < s^2+transverseSq p := add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) hn
  have hr : 0 < r := Real.sqrt_pos.mpr positive
  have hh : r^2=s^2+transverseSq p := Real.sq_sqrt positive.le
  obtain ⟨y,hy,ey,xy⟩ := at_energy T w hp ht hr (by nlinarith [sq_nonneg s] : transverseSq p ≤ r^2)
  have htest := point y hy
  unfold response at htest
  rw [ey,xy,hh,add_sub_cancel_right,Real.sqrt_sq hs.le,show Real.cos s=0 from Real.cos_pi_div_two,sub_zero,mul_one] at htest
  have lhs := Real.sqrt_lt_sqrt positive.le (add_lt_add_right lt (s^2))
  exact (not_le_of_gt (Real.exp_lt_exp.mpr (neg_lt_neg lhs))) htest
end
end YangMillsFiniteShift
