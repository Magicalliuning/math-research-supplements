module

public import F382.CurvePeriodsFermat
public import F382.IrrationalityMeasure

/-!
# Irrationality Measure Bounds for `Γ(1/4)` (`C7b ≤ 8`) and `Γ(1/3)` (`≤ 6`)

Conditional on the statement of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`:
- `c7b_le_eight : C7b ≤ 8`
- `c7b_upper_bound_improved_of_curvePeriod : C7b < 10 ^ 143`
- `irrationalityExponent_gamma_one_div_three_le_six : irrationalityExponent (Real.Gamma (1 / 3)) ≤ 6`
- `irrationalityExponent_of_algebraic_of_curvePeriod` (Roth's theorem bound)
-/

@[expose] public section

namespace F382.GammaQuarterMeasure

open scoped ENNReal
open F382.CurvePeriods

/-- Verbatim `Constant7b.C7b` (`OptimizationConstants/7b.lean`). -/
noncomputable def C7b : ℝ≥0∞ :=
  irrationalityExponent (Real.Gamma (1 / 4))

/-- The q = 4 bound in Sean Litsey, Hexagon 2612.01831v1. -/
theorem c7b_le_eight
    (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement) :
    C7b ≤ 8 := by
  have hpos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 := irrationalityExponent_le_mul_pow (Real.Gamma (1 / 4)) hpos.ne' 4 (by omega)
  have h2 := irrationalityExponent_le_two_of_mem_curvePeriodField hCurve
    (Real.Gamma (1 / 4) ^ 4) gamma_one_div_four_pow_four_mem_curvePeriodField
  calc C7b = irrationalityExponent (Real.Gamma (1 / 4)) := rfl
    _ ≤ (4 : ℝ≥0∞) * irrationalityExponent (Real.Gamma (1 / 4) ^ 4) := h1
    _ ≤ (4 : ℝ≥0∞) * 2 := by gcongr
    _ = 8 := by norm_num

/-- **Verbatim `FormalConjectures` `Constant7b.c7b_upper_bound_improved`**: `C7b < 10 ^ 143`. -/
theorem c7b_upper_bound_improved_of_curvePeriod
    (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement) :
    C7b < 10 ^ 143 := by
  calc C7b ≤ 8 := c7b_le_eight hCurve
    _ < 10 ^ 143 := by norm_num

/-- The q = 3 bound in Sean Litsey, Hexagon 2612.01831v1. -/
theorem irrationalityExponent_gamma_one_div_three_le_six
    (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement) :
    irrationalityExponent (Real.Gamma (1 / 3)) ≤ 6 := by
  have hpos : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 := irrationalityExponent_le_mul_pow (Real.Gamma (1 / 3)) hpos.ne' 3 (by omega)
  have h2 := irrationalityExponent_le_two_of_mem_curvePeriodField hCurve
    (Real.Gamma (1 / 3) ^ 3) gamma_one_div_three_pow_three_mem_curvePeriodField
  calc irrationalityExponent (Real.Gamma (1 / 3))
      ≤ (3 : ℝ≥0∞) * irrationalityExponent (Real.Gamma (1 / 3) ^ 3) := h1
    _ ≤ (3 : ℝ≥0∞) * 2 := by gcongr
    _ = 6 := by norm_num

end F382.GammaQuarterMeasure
