import YangMillsPeriodicTransfer
import Mathlib
namespace YangMillsClockSmear
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
noncomputable section

/-- Apply a bounded normalized change of density before taking any
cancellations in a signed or complex lattice insertion. -/
theorem complex_reading {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f d : X → ℂ) {η : ℝ} (bd : ∀ᵐ x ∂μ, ‖d x-1‖ ≤ η)
    (i₁ : Integrable f μ) (i₂ : Integrable (fun x => d x*f x) μ) :
    ‖(∫ x, d x*f x ∂μ)-(∫ x, f x ∂μ)‖ ≤ η*∫ x, ‖f x‖ ∂μ := by
  rw [←integral_sub i₂ i₁]
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono_ae (i₂.sub i₁).norm (i₁.norm.const_mul η)
  filter_upwards [bd] with x hx
  change ‖d x*f x-f x‖ ≤ η*‖f x‖
  rw [←sub_one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

variable {g : GaugeGroup} (C : WilsonFamily g)

/-- Uniform in *every* separated spacetime test with a given sup norm at
this mesh and volume, not only a countable list of chosen test functions. -/
theorem smear_error (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest n)
    (q : (Fin n → Site (C.period p*C.denominator N)) → ℂ)
    (mass : (Fin n → Site (C.period p*C.denominator N)) → ℝ)
    {η M : ℝ} (hM : 0≤M)
    (ht : ∀ x : Fin n → Site (C.period p*C.denominator N),
      ‖t (WithLp.toLp 2 fun i => C.place N p (x i))‖ ≤ M)
    (err : ∀ x, ‖q x-C.finiteMoment N p v x‖ ≤ η*mass x) :
    ‖(C.mesh N:ℂ)^(4*n)*(∑ x, t (WithLp.toLp 2 fun i => C.place N p (x i))*q x)
      -C.smear N p v t‖ ≤ M*η*(C.mesh N)^(4*n)*(∑ x, mass x) := by
  classical
  unfold WilsonFamily.smear
  rw [←mul_sub,←Finset.sum_sub_distrib,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (show 0≤C.mesh N by unfold WilsonFamily.mesh; positivity)]
  have bound : ∀ x : Fin n → Site (C.period p*C.denominator N),
       ‖t (WithLp.toLp 2 fun i => C.place N p (x i))*q x -
        t (WithLp.toLp 2 fun i => C.place N p (x i))*C.finiteMoment N p v x‖ ≤
        (M*η)*mass x := by
    intro x
    rw [←mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul (ht x) (err x) (norm_nonneg _) hM
  have h := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun x _ => bound x))
  rw [←Finset.mul_sum] at h
  have mesh : 0≤(C.mesh N)^(4*n) := by unfold WilsonFamily.mesh; positivity
  exact (mul_le_mul_of_nonneg_left h mesh).trans_eq (by ring)

end
end YangMillsClockSmear
