import Mathlib

namespace YangMillsMaxwellWindow
open MeasureTheory Filter
open scoped Topology
noncomputable section

/-- Even when the two one-point factors are subtracted, Wick pairing
leaves the square of the transported Maxwell covariance. -/
theorem wick_energy {d a g var mean : ℝ}
    (h₁ : mean = d*a/2)
    (h₂ : var = ((d^2-d)*a^2+d*(a^2+2*g^2))/4-mean^2) :
    var=d*g^2/2 := by rw [h₂,h₁]; ring

/-- A step of the free spatial transverse lattice Laplacian has an
explicit decaying heat mode. -/
theorem reciprocal_root {x : ℝ} (hx : 1 < x) :
    let r := x-Real.sqrt (x^2-1)
    0 < r ∧ r < 1 ∧ r^2-2*x*r+1=0 := by
  have nn : 0 ≤ x^2-1 := by nlinarith [sq_nonneg (x-1)]
  have s := Real.sq_sqrt nn
  have p := Real.sqrt_nonneg (x^2-1)
  dsimp
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg (x-Real.sqrt (x^2-1))]
  · by_contra! h
    have z := mul_nonneg (show 0 ≤ x-1-Real.sqrt (x^2-1) by linarith)
      (show 0 ≤ x-1+Real.sqrt (x^2-1) by linarith)
    nlinarith
  · nlinarith

theorem propagator_recurrence {a r : ℝ} (root : r^2-2*a*r+1=0) (n : ℕ) :
    r^(n+2)+r^n=2*a*r^(n+1) := by
  have h := congrArg (fun z : ℝ => r^n*z) root
  simp only [mul_zero] at h
  rw [pow_add,pow_add]
  nlinarith

/-- The first positive term of the bounded plaquette's Gaussian
covariance carries the bottom of the two-particle energy spectrum.
This algebraic version is for the three-color fundamental probe
after squaring the positive determinant formula. -/
theorem det_split {a b s g : ℝ} :
    (a+s*b)^2-(s*g)^2 = (a+s*(b+g))*(a+s*(b-g)) := by ring

/-- Iterating a common energy gap bound on heat moments. -/
theorem moment_gap {q : ℝ} (hq : 0 ≤ q) (v : ℕ → ℝ)
    (step : ∀ n, v (n+1) ≤ q*v n) (n : ℕ) : v n ≤ q^n*v 0 := by
  induction n with
  | zero => simp
  | succ n ih => exact (step n).trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by ring))

/-- A power-law tail in the fixed-mesh limiting moments rules out any
common strict one-step contraction for all cutoff measures. -/
theorem no_fixed_factor (v : ℕ → ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c)
    (tail : Tendsto (fun n : ℕ => (n:ℝ)^k*v n) atTop (𝓝 c))
    {q : ℝ} (hq : 0 ≤ q) (_h1 : q < 1)
    (expTail : Tendsto (fun n : ℕ => (n:ℝ)^k*q^n) atTop (𝓝 0)) :
    ¬ ∀ n, v (n+1) ≤ q*v n := by
  intro step
  have upper := expTail.mul_const (v 0)
  have le (n : ℕ) : (n:ℝ)^k*v n ≤ ((n:ℝ)^k*q^n)*v 0 := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (moment_gap hq v step n)
      (show 0 ≤ (n:ℝ)^k by positivity)
  have bound := le_of_tendsto_of_tendsto' tail upper le
  simp only [zero_mul,not_le.mpr hc] at bound

end
end YangMillsMaxwellWindow
