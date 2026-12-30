import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace YangMillsStressShell
open MeasureTheory Set Filter
open scoped Topology Interval
noncomputable section

/-- The radial invariant mass-shell measure in 3+1 dimensions, after a
change of radial variable to energy (the common coefficient is 2π). -/
def radius (s E : ℝ) := Real.sqrt (E^2-s)

theorem radius_cap {s E : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E) : radius s E ≤ E := by
  apply (Real.sqrt_le_left hE).mpr
  linarith

/-- Upper bound for the inverse sixth energy moment on one massive shell.
This bound is integrable against a mass law with finite inverse second
moment. Both integrability and the bound are proved. -/
theorem shell_sixth {s : ℝ} (hs : 0<s) :
    IntegrableOn (fun E => radius s E/E^6) (Ioi (Real.sqrt s)) ∧
    (∫ E in Ioi (Real.sqrt s), radius s E/E^6) ≤ 1/(4*s^2) := by
  let a := Real.sqrt s
  have ha : 0<a := Real.sqrt_pos.mpr hs
  have ia : IntegrableOn (fun E : ℝ => E^(-5:ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have le (E : ℝ) (h : E ∈ Ioi a) : ‖radius s E/E^6‖ ≤ E^(-5:ℝ) := by
    have pos : 0<E := ha.trans h
    have rn : 0 ≤ radius s E := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg rn (pow_nonneg pos.le _))]
    rw [Real.rpow_neg pos.le]; norm_num only [Real.rpow_ofNat]
    calc
      _ ≤ E/E^6 := div_le_div_of_nonneg_right (radius_cap hs.le pos.le) (pow_nonneg pos.le _)
      _ = _ := by field_simp
  have ae := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono le
  have me : Measurable (fun E : ℝ => radius s E/E^6) :=
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)).measurable.div
      (measurable_id.pow_const 6)
  have ir := ia.mono' me.aestronglyMeasurable ae
  refine ⟨ir,?_⟩
  calc
    _ ≤ ∫ E in Ioi a, E^(-5:ℝ) := integral_mono_ae ir ia (ae.mono fun _ h => (Real.le_norm_self _).trans h)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
      norm_num
      have hsq : a^2=s := Real.sq_sqrt hs.le
      have hfour : a^4=s^2 := calc
        a^4=(a^2)^2 := by ring
        _=s^2 := by rw [hsq]
      rw [hfour]
      ring

/-- Uniform shell bound for cumulative energy-density weight, before
integrating over the scalar longitudinal mass measure. -/
theorem longitudinal_cap {s e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) :
    (∫ E in (0:ℝ)..e, (radius s E)^5) ≤ e^6/6 := by
  have ic : Continuous (fun E : ℝ => (radius s E)^5) :=
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)).pow 5
  calc
    _ ≤ ∫ E in (0:ℝ)..e, E^5 := intervalIntegral.integral_mono_on he
      (ic.intervalIntegrable ..) ((continuous_id.pow 5).intervalIntegrable ..)
      (fun x hx => pow_le_pow_left₀ (Real.sqrt_nonneg _) (radius_cap hs hx.1) 5)
    _ = _ := by rw [integral_pow]; norm_num

theorem massless_weight {e : ℝ} (he : 0 ≤ e) :
    (∫ E in (0:ℝ)..e, (radius 0 E)^5)=e^6/6 := by
  calc
    _ = ∫ E in (0:ℝ)..e, E^5 := by
      apply intervalIntegral.integral_congr
      intro E hE
      rw [uIcc_of_le he] at hE
      simp [radius,Real.sqrt_sq hE.1]
    _ = _ := by rw [integral_pow]; norm_num
end
end YangMillsStressShell
