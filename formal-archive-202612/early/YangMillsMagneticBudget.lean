import YangMillsMatrixBalls
import Mathlib.Tactic

namespace YangMillsMagneticBudget
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMatrixBalls YangMillsWilsonLink YangMillsPlaquette
open scoped BigOperators Matrix.Norms.Frobenius
variable {g : GaugeGroup} {l : ℕ+}

/-- Cost of a genuine matrix-group plaquette after a finite-center shift.
Here s is measured in the unnormalized Frobenius chord. -/
theorem shift_penalty (z u : g.image) {s : ℝ} (hs : 0 ≤ s) (sep : s ≤ chord z 1)
    (near : chord u 1 ≤ s/4) :
    s^2/2 ≤ 2*((g.n+1:ℕ):ℝ)*(penalty (z*u)-penalty u) := by
  have triangle := chord_triangle z (z*u) 1
  rw [show chord z (z*u) = chord u 1 by
    simpa only [mul_one,chord,norm_sub_rev] using (chord_left z 1 u)] at triangle
  have far : 3*s/4 ≤ chord (z*u) 1 := by linarith
  have lo := mul_self_le_mul_self (by positivity : 0 ≤ 3*s/4) far
  have hi := mul_self_le_mul_self (norm_nonneg _ : 0 ≤ chord u 1) near
  nlinarith [chord_penalty (z*u),chord_penalty u]

/-- Fully spreading one spatial cost per disjoint cell leaves a nonnegative
Wilson action, and in particular leaves every temporal face available. -/
theorem remaining_cost (U : Configuration g l) (marked keep : Finset (Face l))
    (hd : Disjoint marked keep) :
    (∑ p ∈ keep, cost U p) ≤ wilsonEnergy U - ∑ p ∈ marked, cost U p := by
  apply le_sub_iff_add_le.mpr
  rw [← Finset.sum_union hd.symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
    (unitary_trace_cost_bounds _).1

/-- Log of the chessboard root. The unmatched temporal seams contribute
a surface term, proportional to log(beta) / L. -/
theorem cell_entropy {L k B C : ℝ} (hL : 0 < L) {num den : ℝ}
    (hn : num ≤ C*L^4-k*(3*L^4-3*L^3)*B/2)
    (hd : -C*L^4-k*(3*L^4+L^3)*B/2 ≤ den) :
    (num-den)/(L^4/16) ≤ 32*C+32*k*B/L := by
  apply (div_le_iff₀ (by positivity)).mpr
  have eqn : (32*C+32*k*B/L)*(L^4/16) = 2*C*L^4+2*k*L^3*B := by
    field_simp
    ring
  rw [eqn]
  linarith

/-- Chernoff bound when a specified set has unusually high average cost. -/
theorem animal_tail {p rate n threshold budget : ℝ}
    (h : p*Real.exp (rate*n*threshold) ≤ Real.exp (budget*n)) :
    p ≤ Real.exp ((budget-rate*threshold)*n) := by
  have := (le_div_iff₀ (Real.exp_pos _)).mpr h
  rwa [← Real.exp_sub,show budget*n-rate*n*threshold=(budget-rate*threshold)*n by ring] at this

end YangMillsMagneticBudget
