import Mathlib
namespace YangMillsEndpointWeights
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Reversibility on a marked transition identifies the two endpoint
squares. Its cross term is bounded by the one-face transfer operator. -/
theorem marked_edge {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Set X) (f g : X → ℝ) (u v : ℝ)
    (i₁ : IntegrableOn (fun x => (f x)^2) s μ)
    (i₂ : IntegrableOn (fun x => (g x)^2) s μ)
    (ic : IntegrableOn (fun x => f x*g x) s μ)
    (swap : (∫ x in s, (f x)^2 ∂μ) = ∫ x in s, (g x)^2 ∂μ)
    (cross : (∫ x in s, f x*g x ∂μ) ≤ u)
    (loss : (∫ x in s, (f x-g x)^2 ∂μ) ≤ v) :
    (∫ x in s, (g x)^2 ∂μ) ≤ u+v/2 := by
  have eqn : (fun x => (f x-g x)^2) =
      fun x => ((f x)^2+(g x)^2)-2*(f x*g x) := by funext x; ring
  have ix : Integrable (fun x => (f x)^2+(g x)^2) (μ.restrict s) := i₁.add i₂
  have iy : Integrable (fun x => 2*(f x*g x)) (μ.restrict s) := ic.const_mul 2
  rw [eqn, integral_sub (f:=fun x => (f x)^2+(g x)^2) (g:=fun x => 2*(f x*g x)) ix iy,
    integral_add i₁ i₂,integral_const_mul,swap] at loss
  linarith

/-- Transport the weighted probability from the face's own time to the
endpoint of a fixed stencil. The cost depends on the energy, not on the
path test's amplitude or its fourth moment. -/
theorem endpoint_shift {X V : Type*} [MeasurableSpace X] [SeminormedAddCommGroup V]
    (μ : Measure X) (s : Set X) (f g : X → V) (b e : ℝ)
    (ifn : IntegrableOn (fun x => ‖f x‖^2) s μ)
    (ign : IntegrableOn (fun x => ‖g x‖^2) s μ)
    (idiff : Integrable (fun x => ‖f x-g x‖^2) μ)
    (near : (∫ x in s, ‖g x‖^2 ∂μ) ≤ b)
    (motion : (∫ x, ‖f x-g x‖^2 ∂μ) ≤ e) :
    (∫ x in s, ‖f x‖^2 ∂μ) ≤ 2*b+2*e := by
  have q := integral_mono ifn ((ign.add idiff.integrableOn).const_mul 2) (fun x => by
    change ‖f x‖^2 ≤ 2*(‖g x‖^2+‖f x-g x‖^2)
    have h := norm_sub_le (f x-g x) (-g x)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
    nlinarith only [(sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h,
      sq_nonneg (‖f x-g x‖-‖g x‖)])
  change (∫ x in s, ‖f x‖^2 ∂μ) ≤ ∫ x in s, 2*(‖g x‖^2+‖f x-g x‖^2) ∂μ at q
  rw [integral_const_mul,integral_add ign idiff.integrableOn] at q
  have h := (setIntegral_le_integral (s:=s) idiff (ae_of_all μ fun x => sq_nonneg ‖f x-g x‖)).trans motion
  linarith

/-- Hilbert adjoints turn a terminal-state tail into uniform control of
even a rare-event-normalized path source. No inversion of the preparation. -/
theorem prepared_tail {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : H →L[ℂ] V) {b : ℝ} (hb : 0≤b)
    (terminal : ∀ v, ‖A.adjoint v‖ ≤ b*‖v‖) (f : H) :
    ‖A f‖ ≤ b*‖f‖ := by
  have h := ContinuousLinearMap.opNorm_le_bound _ hb terminal
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact (A.le_opNorm f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg f))

end
end YangMillsEndpointWeights
