import Mathlib

namespace YangMillsPhysicalTubes
open Finset
noncomputable section

/-- Three ordered axial boosts produce a triangular spatial Jacobian.
Previous energies are controlled backwards from the measured energy. -/
theorem jacobian_floor {a e₁ e₂ e₃ η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (last : η ≤ e₃) (middle : a*e₃ ≤ e₂) (first : a*e₂ ≤ e₁) :
    a^3*η^3 ≤ e₁*e₂*e₃ := by
  have e3 := hη.le.trans last
  have e2 := (mul_nonneg ha.le e3).trans middle
  have h2 := (mul_le_mul_of_nonneg_left last ha.le).trans middle
  have h1 := (mul_le_mul_of_nonneg_left h2 ha.le).trans first
  calc
    _ = (a*(a*η))*(a*η)*η := by ring
    _ ≤ e₁*e₂*e₃ := mul_le_mul (mul_le_mul h1 h2 (by positivity)
      ((mul_nonneg ha.le e2).trans first)) last hη.le
        (mul_nonneg ((mul_nonneg ha.le e2).trans first) e2)

/-- Input low-energy mass O(eta^2), angular Jacobian O(eta^-3)
and a two-coordinate physical tube of volume O(eta*w^2). -/
theorem shell_tube {m area seed J η w C K V : ℝ}
    (hη : 0<η) (hJ : 0≤J) (ha : 0≤area) (hs : 0 ≤ seed)
    (hj : J ≤ K/η^3) (hv : area ≤ V*η*w^2)
    (energy : seed ≤ C*η^2) (estimate : m ≤ J*area*seed) :
    m ≤ K*V*C*w^2 := by
  have hp := (mul_le_mul hj hv ha (hJ.trans hj)).trans_eq rfl
  have bound := mul_le_mul hp energy hs (mul_nonneg (hJ.trans hj) (ha.trans hv))
  calc
    _ ≤ _ := estimate.trans bound
    _ = _ := by field_simp

/-- There are n dyadic shells between the tube width and the energy
cutoff. The low core is counted only once. -/
theorem shells_plus_core (n : ℕ) (shell : ℕ → ℝ) (core w C K : ℝ)
    (small : core ≤ C*w^2) (bound : ∀ j∈range n, shell j ≤ K*w^2) :
    core + ∑ j∈range n, shell j ≤ (C+n*K)*w^2 := by
  have h := sum_le_sum bound
  calc
    _ ≤ C*w^2 + ∑ _j∈range n, K*w^2 := add_le_add small h
    _ = _ := by simp; ring

/-- On [0,w]^2 at height z>=w the massless shell density is bounded
below by 1/(2 sqrt(3) z), giving the logarithmic lower comparison. -/
theorem massless_lower {x y z w : ℝ} (hx : |x|≤w) (hy : |y|≤w) (hz : w≤z)
    (hpos : 0<z) :
    1/(2*Real.sqrt 3*z) ≤ 1/(2*Real.sqrt (x^2+y^2+z^2)) := by
  have a : x^2≤z^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) (hx.trans hz) 2
  have b : y^2≤z^2 := by simpa using pow_le_pow_left₀ (abs_nonneg y) (hy.trans hz) 2
  have h : Real.sqrt (x^2+y^2+z^2) ≤ Real.sqrt 3*z := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
    linarith
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end
end YangMillsPhysicalTubes
