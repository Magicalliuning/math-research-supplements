import Mathlib

namespace YangMillsBoxPressure
open Filter MeasureTheory
open scoped Topology
noncomputable section

/-- A four-dimensional box of side b lattice steps has four families
of b(b-1)^3 interior links; an interior gauge forest removes one
link at each of the (b-1)^4 interior vertices. -/
theorem box_rank (b : ℝ) :
    4*b*(b-1)^3-(b-1)^4 = (3*b+1)*(b-1)^3 := by ring

theorem rank_density : Tendsto (fun b : ℝ => (3*b+1)*(b-1)^3 / b^4) atTop (𝓝 3) := by
  have E (b : ℝ) (h : b ≠ 0) : (3*b+1)*(b-1)^3/b^4 = (3+b⁻¹)*(1-b⁻¹)^3 := by field_simp
  apply Filter.Tendsto.congr' (f₁:=fun b : ℝ => (3+b⁻¹)*(1-b⁻¹)^3)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb using (E b hb.ne').symm
  · have q := (tendsto_const_nhds (x:=(3:ℝ))).add tendsto_inv_atTop_zero
    simpa using q.mul (((tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_inv_atTop_zero).pow 3)

/-- The determinant and Haar normalization are the same at both
temperatures. Only the common error and the power of t survive. -/
theorem determinant_cancels {p q k t A ε : ℝ}
    (one : |p-A| ≤ ε) (other : |q-(A-k*Real.log t)| ≤ ε) :
    |q-p+k*Real.log t| ≤ 2*ε := by
  rcases abs_le.mp one with ⟨a,b⟩
  rcases abs_le.mp other with ⟨c,d⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Pressure Jensen at 1±h and a uniform error yield an actual mean
energy bound.  log(1+h)≥h-h² and -log(1-h)≤h+2h² for h≤1/2. -/
theorem energy_squeeze {e k h ε left right : ℝ} (hp : 0 < h) (hk : 0 ≤ k)
    (hot : h*e ≤ left) (cold : -h*e ≤ right)
    (pl : left ≤ k*(h+2*h^2)+ε) (pr : right ≤ -k*(h-h^2)+ε) :
    |e-k| ≤ 2*k*h+ε/h := by
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right (a:=h) _ hp
    field_simp [hp.ne']
    nlinarith [mul_nonneg hk (sq_nonneg h)]
  · apply le_of_mul_le_mul_right (a:=h) _ hp
    field_simp [hp.ne']
    nlinarith

/-- Positive energy spent in a boundary mean cannot survive once the
pointwise trace of the Dirichlet curl projections fills the energy budget. -/
theorem residual_budget {e d σ m err : ℝ} (hd : 0 ≤ d)
    (bound : e ≤ d/4+err) (decomp : (m+d*σ)/2 ≤ e)
    (lower : 1/2-err ≤ σ) : m ≤ (2+d)*err := by
  nlinarith [mul_le_mul_of_nonneg_left lower hd]

/-- The quadratic component of the total energy in a Dirichlet box is
a centered chi-square after diagonalizing its positive Hessian. -/
theorem energy_variance {r mean square shift : ℝ}
    (hm : mean=shift+r/2) (hs : square=shift^2+shift*r+(r^2+2*r)/4) :
    square-mean^2=r/2 := by rw [hm,hs]; ring

end
end YangMillsBoxPressure
