import PositiveMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! One-dimensional absolute-deviation potentials. Their integral
over a sufficiently wide interval records the second moment, and
their right derivative recovers the full distribution. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Width

variable {μ ν : Measure ℝ} {B : ℝ}

def pot (μ : Measure ℝ) (t : ℝ) := ∫ x, |x-t| ∂μ

lemma abs_int [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) (t : ℝ) :
    Integrable (fun x => |x-t|) μ := by
  apply Integrable.of_bound (by fun_prop) (B+|t|)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans (add_le_add hx le_rfl)

lemma sq_int [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) :
    Integrable (fun x => x^2) μ := by
  apply Integrable.of_bound (by fun_prop) (B^2)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx _)

lemma pot_cont [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) : Continuous (pot μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,pot,pot,
    ← integral_sub (abs_int hμ s) (abs_int hμ t),← Real.norm_eq_abs]
  have ht := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => |x-s| - |x-t|) (C := |s-t|) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_left,
        abs_sub_comm]))
  simpa only [probReal_univ,mul_one] using ht

lemma area_id {x : ℝ} (hx : |x| ≤ B) :
    (∫ t in -B..B, |x-t|) = x^2+B^2 := by
  have hc : Continuous (fun t => |x-t|) := by fun_prop
  obtain ⟨l,r⟩ := abs_le.mp hx
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-B) x) (hc.intervalIntegrable x B)]
  have h1 : (∫ t in -B..x, |x-t|) = ∫ t in -B..x, x-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le l] at ht
    exact abs_of_nonneg (sub_nonneg.mpr ht.2)
  have h2 : (∫ t in x..B, |x-t|) = ∫ t in x..B, t-x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le r] at ht
    exact (abs_of_nonpos (sub_nonpos.mpr ht.1)).trans (neg_sub _ _)
  rw [h1,h2,intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_sub
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  change (x - -B)*x - (∫ t in -B..x, t) + ((∫ t in x..B, t) - (B-x)*x) = _
  rw [integral_id,integral_id]
  ring

lemma area_pot [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) (hb : 0 < B) :
    (∫ t in -B..B, pot μ t) = (∫ x, x^2 ∂μ) + B^2 := by
  have hle : -B ≤ B := by linarith
  let ρ : Measure ℝ := volume.restrict (Ioc (-B) B)
  have : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hi : Integrable (Function.uncurry fun t x : ℝ => |x-t|) (ρ.prod μ) := by
    apply Integrable.of_bound (by unfold Function.uncurry; fun_prop) (B+B)
    have hh : ∀ᵐ t ∂ρ, |t| ≤ B := (ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => abs_le.mpr ⟨ht.1.le,ht.2⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
      Measure.quasiMeasurePreserving_snd.ae hμ] with p hp hq
    rw [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add hq hp)
  rw [intervalIntegral.integral_of_le hle]
  unfold pot
  rw [integral_integral_swap hi]
  have he : (∫ x, ∫ t, |x-t| ∂ρ ∂μ) = (∫ x, x^2+B^2 ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    rw [← area_id hx,intervalIntegral.integral_of_le hle]
  rw [he,integral_add (sq_int hμ) (integrable_const _),integral_const,probReal_univ,one_smul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem square_le (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t, pot μ t ≤ pot ν t) : (∫ x, x^2 ∂μ) ≤ ∫ x, x^2 ∂ν := by
  let R := |B|+1
  have hr : 0 < R := by unfold R; positivity
  have hb : B ≤ R := (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)
  have he := intervalIntegral.integral_mono_on (μ := volume) (show -R ≤ R by linarith)
    ((pot_cont hm).intervalIntegrable _ _) ((pot_cont hn).intervalIntegrable _ _)
    (fun t _ => h t)
  rw [area_pot (hm.mono fun _ hx => hx.trans hb) hr,
    area_pot (hn.mono fun _ hx => hx.trans hb) hr] at he
  exact le_of_add_le_add_right he

theorem pot_exact (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t, pot μ t ≤ pot ν t)
    (hs : (∫ x, x^2 ∂ν) ≤ ∫ x, x^2 ∂μ) (t : ℝ) : pot μ t = pot ν t := by
  let R := |B|+|t|+1
  have hr : 0 < R := by unfold R; positivity
  have hb : B ≤ R := by unfold R; linarith [le_abs_self B,abs_nonneg t]
  have ht : t ∈ Icc (-R) R := abs_le.mp (by unfold R; linarith [abs_nonneg B])
  refine (h t).eq_or_lt.resolve_right fun hlt => ?_
  have he := intervalIntegral.integral_pos (f := fun u => pot ν u - pot μ u)
    (show -R < R by linarith) ((pot_cont hn).sub (pot_cont hm)).continuousOn
    (fun u _ => sub_nonneg.mpr (h u)) ⟨t,ht,sub_pos.mpr hlt⟩
  rw [intervalIntegral.integral_sub ((pot_cont hn).intervalIntegrable _ _)
    ((pot_cont hm).intervalIntegrable _ _),area_pot (hn.mono fun _ hx => hx.trans hb) hr,
      area_pot (hm.mono fun _ hx => hx.trans hb) hr] at he
  linarith

end Wang.Width
