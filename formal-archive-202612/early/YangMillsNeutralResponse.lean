import YangMillsHaarPacking

namespace YangMillsNeutralResponse
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def amplitude (s cosine : ℝ) := 1+2*s*cosine+s^2
def reading (s cm cp z : ℝ) :=
  2*amplitude s cm*z/(amplitude s cm*z+amplitude s cp*(1-z))-1

set_option backward.isDefEq.respectTransparency false in
/-- Exact slope of the normalized axis correlation for a shared SU(2) transporter. -/
theorem reading_derivative (α γ z : ℝ) :
    HasDerivAt (fun s => reading s (Real.cos (α-γ)) (Real.cos (α+γ)) z)
      (8*Real.sin α*Real.sin γ*z*(1-z)) 0 := by
  have h (c : ℝ) : HasDerivAt (fun s => amplitude s c) (2*c) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => 1+2*s*c) (2*c) 0 := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const c).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => s^2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0:ℝ)
    simpa only [add_zero,amplitude,Pi.add_def] using h0.add h2
  let m := Real.cos (α-γ)
  let p := Real.cos (α+γ)
  have den : amplitude 0 m*z + amplitude 0 p*(1-z) ≠ 0 := by simp [amplitude]
  have hd := (((h m).const_mul 2).mul_const z).div (((h m).mul_const z).add ((h p).mul_const (1-z))) den
  have hzero : amplitude 0 m*z + amplitude 0 p*(1-z) = 1 := by simp [amplitude]
  have deriv := hd.sub_const 1
  simp only [Pi.add_apply,Pi.div_apply] at deriv
  rw [hzero,show amplitude 0 m = 1 by simp [amplitude]] at deriv
  have eqn : 8*Real.sin α*Real.sin γ*z*(1-z) =
      (2*(2*m)*z*1 - 2*1*z*(2*m*z+2*p*(1-z)))/1^2 := by
    dsimp only [m,p]
    rw [Real.cos_sub,Real.cos_add]
    ring
  rw [eqn]
  exact deriv

/-- The derivative with *unnormalized* traceless Hermitian axes is polynomial
in the adjoint overlap, including when one endpoint holonomy is central. -/
theorem polynomial_reading (x y z : ℝ) :
    x*y*(8*x*y*z*(1-z)) = 2*(x^2*y^2-(x*y*(2*z-1))^2) := by ring

theorem polynomial_bounded {f g z : ℝ} (hf : f ∈ Icc 0 1) (hg : g ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    0 ≤ 8*f*g*(z*(1-z)) ∧ 8*f*g*(z*(1-z)) ≤ 2 := by
  have h1 := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have h2 : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
  have fg := mul_le_mul hf.2 hg.2 hg.1 zero_le_one
  constructor
  · positivity [hf.1,hg.1]
  · nlinarith [mul_le_mul fg h2 h1 (by norm_num)]

/-- Z is uniform on [0,1] under the Haar law in independently chosen SU(2)
endpoint eigenframes. The sole moment used in the polynomial response is 1/6. -/
theorem uniform_moment : (∫ z in (0:ℝ)..1, z*(1-z)) = 1/6 := by
  have e (z : ℝ) : z*(1-z) = z^1-z^2 := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..), integral_pow, integral_pow]
  norm_num

theorem haar_axis_response {X : Type*} [MeasurableSpace X] (μ : Measure X) (Z : X → ℝ)
    (uniformMoment : (∫ x, Z x*(1-Z x) ∂μ) = 1/6) (f g : ℝ) :
    (∫ x, 8*f*g*(Z x*(1-Z x)) ∂μ) = (4/3)*f*g := by
  rw [integral_const_mul,uniformMoment]; ring

/-- Compare the same Wilson covariance with the polar response after subtracting
the product of the endpoint means. The input is an absolute error bound on
the uncentered response relative to its conditional Haar value. -/
theorem covariance_error {X : Type*} [MeasurableSpace X] (μ : Measure X) (F G D : X → ℝ)
    {ε : ℝ} (defect : |(∫ x, D x ∂μ)-(4/3)*(∫ x, F x*G x ∂μ)| ≤ 2*ε) :
    |((3/4)*(∫ x, D x ∂μ)-(∫ x, F x ∂μ)*(∫ x, G x ∂μ))-
      ((∫ x, F x*G x ∂μ)-(∫ x, F x ∂μ)*(∫ x, G x ∂μ))| ≤ (3/2)*ε := by
  have h := abs_le.mp defect
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

end
end YangMillsNeutralResponse
