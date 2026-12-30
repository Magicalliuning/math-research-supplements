import Mathlib

namespace YangMillsWallModes
open Finset

/-- Squared Hilbert--Schmidt norm of a centered conditional kernel. Here
r is the density relative to the product of the two cell marginals. -/
theorem centered_density {ι : Type*} (s : Finset ι) (p r : ι → ℝ)
    (mass : ∑ i∈s, p i=1) (density : ∑ i∈s, p i*r i=1) :
    ∑ i∈s, p i*(r i-1)^2 = (∑ i∈s, p i*(r i)^2)-1 := by
  calc
    _ = ∑ i∈s, ((p i*(r i)^2 - p i*r i*2)+p i) := by
      apply sum_congr rfl; intro i _; ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,←sum_mul,density,mass]; ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One observation channel sees the whole low band: invert one time step
on the band and use the single-step conditional variance loss. -/
theorem observed_band (S : E →L[ℝ] E) (B : E →L[ℝ] F) {e a : ℝ}
    (h : ∀ x, ‖S x‖^2-‖B (S x)‖^2 ≤ e^2*‖x‖^2)
    (y x : E) (hy : S x=y) (hx : ‖x‖≤a*‖y‖) :
    (1-e^2*a^2)*‖y‖^2 ≤ ‖B y‖^2 := by
  have step := h x
  rw [hy] at step
  have aux := pow_le_pow_left₀ (norm_nonneg x) hx 2
  nlinarith only [step,mul_le_mul_of_nonneg_left aux (sq_nonneg e)]

/-- Rayleigh lower bound for a normalized code vector. Its overlap with
a norm-one physical eigenvector is the norm of the encoded vector. -/
theorem code_rayleigh {rho e mass a : ℝ} (n : ℕ) (hr : 0<rho)
    (obs : (1-e^2/rho^2) ≤ mass) (test : rho^n*mass≤a) :
    rho^n*(1-e^2/rho^2) ≤ a :=
  (mul_le_mul_of_nonneg_left obs (pow_nonneg hr.le _)).trans test

end YangMillsWallModes
