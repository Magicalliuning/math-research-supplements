import YangMillsLinkDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A two-set bound on a single-link exponential tilt. A fixed variation of
the character in the bare Wilson weight amplifies as beta increases. -/
namespace YangMillsConditionalTilt
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def mass (F : X → ℝ) (β : ℝ) (A : Set X) :=
  (∫ x in A, Real.exp (β*F x) ∂μ) / ∫ x, Real.exp (β*F x) ∂μ

theorem event_bound (F : X → ℝ) {A B : Set X} {a b β : ℝ} (hβ : 0 ≤ β)
    (hB : MeasurableSet B) (pB : 0 < μ.real B)
    (lo : ∀ x ∈ A, F x ≤ a) (hi : ∀ x ∈ B, b ≤ F x)
    (iF : Integrable (fun x => Real.exp (β*F x)) μ) (hA : MeasurableSet A) :
    mass μ F β A ≤ μ.real A / μ.real B * Real.exp (β*(a-b)) := by
  let w (x : X) := Real.exp (β*F x)
  have supA : (∫ x in A, w x ∂μ) ≤ μ.real A * Real.exp (β*a) := by
    have h := integral_mono_ae (μ := μ.restrict A) iF.integrableOn
      (integrable_const (Real.exp (β*a))) ((ae_restrict_mem hA).mono fun x hx =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (lo x hx) hβ))
    simpa only [setIntegral_const,smul_eq_mul] using h
  have subB : μ.real B * Real.exp (β*b) ≤ ∫ x, w x ∂μ := by
    have hh := integral_mono_ae (μ := μ.restrict B) (integrable_const (Real.exp (β*b)))
      iF.integrableOn ((ae_restrict_mem hB).mono fun x hx =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi x hx) hβ))
    rw [setIntegral_const,smul_eq_mul] at hh
    exact hh.trans (setIntegral_le_integral iF (Eventually.of_forall fun x => (Real.exp_pos _).le))
  have H : 0 < μ.real B * Real.exp (β*b) := mul_pos pB (Real.exp_pos _)
  unfold mass
  calc
    _ ≤ (μ.real A * Real.exp (β*a))/(μ.real B * Real.exp (β*b)) :=
      div_le_div₀ (by positivity) supA H subB
    _ = _ := by
      rw [mul_sub,Real.exp_sub]
      ring

theorem vanishes (F : X → ℝ) {A B : Set X} {a b : ℝ} (hab : a < b)
    (hB : MeasurableSet B) (pB : 0 < μ.real B)
    (lo : ∀ x ∈ A, F x ≤ a) (hi : ∀ x ∈ B, b ≤ F x)
    (iF : ∀ β : ℝ, Integrable (fun x => Real.exp (β*F x)) μ) (hA : MeasurableSet A) :
    Tendsto (fun β : ℝ => mass μ F β A) atTop (𝓝 0) := by
  have hx := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hab))
  have hz : Tendsto (fun β : ℝ => μ.real A / μ.real B * Real.exp (β*(a-b))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_def, mul_zero] using hx.const_mul (μ.real A / μ.real B)
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall fun _ => div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  · exact (eventually_ge_atTop 0).mono fun β hβ => event_bound μ F hβ hB pB lo hi (iF β) hA

/-- Three independent neighbors, each capable of the same change of
one event from its baseline probability at least 1/2, already force
the row sum of their influence coefficients to exceed one. -/
theorem three_influences (F : X → ℝ) {A B : Set X} {a b : ℝ} (hab : a < b)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (pB : 0 < μ.real B)
    (pA : 1/2 ≤ μ.real A)
    (lo : ∀ x ∈ A, F x ≤ a) (hi : ∀ x ∈ B, b ≤ F x)
    (iF : ∀ β : ℝ, Integrable (fun x => Real.exp (β*F x)) μ)
    (c : Fin 3 → ℝ → ℝ)
    (lower : ∀ i β, μ.real A - mass μ F β A ≤ c i β) :
    ∀ᶠ β : ℝ in atTop, 1 < ∑ i, c i β := by
  have he := (vanishes μ F hab hB pB lo hi iF hA).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/7))
  filter_upwards [he] with β hβ
  rw [Fin.sum_univ_three]
  linarith [lower 0 β,lower 1 β,lower 2 β]

end
end YangMillsConditionalTilt
