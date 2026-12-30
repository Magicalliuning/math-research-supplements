import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

namespace YangMillsResponseTurn
open Set

/-- For g(x)=beta/P log pi_(x/beta)(F), the normalized hard-sector
curvature must drop below half its limiting electric value somewhere
before z=32/beta, once g(0) >= -6.5. -/
theorem curvature_drop (g : ℝ → ℝ) (smooth : ContDiff ℝ 2 g)
    (rest : HasDerivAt g 0 0) (initial : -(13/2:ℝ) ≤ g 0) (cap : g 32 ≤ 0) :
    ∃ x ∈ Ioo (0:ℝ) 32, iteratedDeriv 2 g x < 11/840 := by
  have hne : (0:ℝ) ≠ 32 := by norm_num
  obtain ⟨x,hx,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne smooth.contDiffOn
  have hd : derivWithin g (Icc (0:ℝ) 32) 0 = 0 :=
    rest.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 32) 0 (by simp))
  have hp : taylorWithinEval g 1 (uIcc (0:ℝ) 32) 0 32 = g 0 := by
    rw [show 1=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    simp [hd]
  refine ⟨x,?_,?_⟩
  · simpa only [uIoo_of_le (by norm_num : (0:ℝ) ≤ 32)] using hx
  · rw [hp] at h
    norm_num [Nat.factorial] at h
    linarith
#print axioms curvature_drop
end YangMillsResponseTurn
