module

public import F382.GammaQuarterMeasure

/-! A uniform doubling step from the symmetric Fermat integral.
The resulting special cases are covered by Sean Litsey's more general theorem
on Gamma values at rational arguments (Hexagon 2612.01831v1). -/

@[expose] public noncomputable section
namespace F382.GammaQuarterMeasure

open scoped ENNReal
open F382.CurvePeriods

def GammaPower (m : ℕ) : Prop :=
  ((Real.Gamma (1 / (m : ℝ)) ^ m : ℝ) : ℂ) ∈ Upstream.curvePeriodField

/-- The same smooth Fermat chart works for all reciprocal integer arguments. -/
theorem gamma_ratio (m : ℕ) (hm : 2 ≤ m) :
    ((Real.Gamma (1 / (m : ℝ)) ^ 2 / Real.Gamma (2 / (m : ℝ)) : ℝ) : ℂ) ∈
      Upstream.curvePeriodField := by
  let t := 1 / (m : ℝ)
  have hm' : 0 < m := by omega
  have ht : 0 < (t : ℂ).re := by rw [Complex.ofReal_re]; unfold t; positivity
  have hb : Complex.betaIntegral (t : ℂ) (t : ℂ) ∈ Upstream.curvePeriodField := by
    dsimp [t]; push_cast; exact betaIntegral_self_mem_curvePeriodField m hm
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ht ht, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show t + t = 2 / (m : ℝ) by dsimp [t]; ring] at hb
  rw [sq, Complex.ofReal_div, Complex.ofReal_mul]
  exact hb

theorem double_power {m : ℕ} (hm : 0 < m) (hp : GammaPower m) :
    GammaPower (2 * m) := by
  have h := gamma_ratio (2 * m) (by omega)
  have he : 2 / ((2 * m : ℕ) : ℝ) = 1 / (m : ℝ) := by
    push_cast; field_simp
  rw [he] at h
  have hn : Real.Gamma (1 / (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold GammaPower at hp ⊢
  have hprod := mul_mem (pow_mem h m) hp
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ hn), ← pow_mul] at hprod
  exact hprod

theorem powers_of_two_times {m : ℕ} (hm : 0 < m) (hp : GammaPower m) (k : ℕ) :
    GammaPower (2 ^ k * m) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact double_power (by positivity) ih

theorem gamma_measure_of_power
    (H : Upstream.CurvePeriodIrrationalityExponentStatement)
    {m : ℕ} (hm : 0 < m) (hp : GammaPower m) :
    irrationalityExponent (Real.Gamma (1 / (m : ℝ))) ≤ (m : ℝ≥0∞) * 2 := by
  apply (irrationalityExponent_le_mul_pow _ (Real.Gamma_pos_of_pos (by positivity)).ne' m hm).trans
  have hle := irrationalityExponent_le_two_of_mem_curvePeriodField H _ hp
  gcongr

theorem dyadic_measure (H : Upstream.CurvePeriodIrrationalityExponentStatement)
    (m : ℕ) (hm : m = 2 ∨ m = 3) (k : ℕ) :
    irrationalityExponent (Real.Gamma (1 / ((2 ^ k * m : ℕ) : ℝ))) ≤
      ((2 ^ k * m : ℕ) : ℝ≥0∞) * 2 := by
  have hp : GammaPower m := by
    rcases hm with rfl | rfl
    · unfold GammaPower
      rw [Nat.cast_ofNat, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
      exact pi_mem_curvePeriodField
    · unfold GammaPower
      simpa using gamma_one_div_three_pow_three_mem_curvePeriodField
  have hpos : 0 < m := by omega
  exact gamma_measure_of_power H (by positivity) (powers_of_two_times hpos hp k)

#print axioms gamma_ratio
#print axioms double_power
#print axioms powers_of_two_times
#print axioms dyadic_measure
end F382.GammaQuarterMeasure
