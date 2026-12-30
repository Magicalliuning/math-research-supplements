import Sum0
import Sum5
import Sum6

namespace V13
theorem noEight : ¬attainable 8 := Cases.reduce Cases.p0 Cases.p5 Cases.p6

theorem intervalNine : 9 ≤ minimum ∧ minimum ≤ 14 := by
  have prev := intervalEight.1
  have no : minimum ≠ 8 := fun h => noEight (h ▸ (show attainable minimum from least.1))
  exact ⟨by omega,interval.2⟩

theorem nineOfSolid {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin 3)} (h : Shape v)
    (m : ∃! x, unstable (hull v) (centroid (hull v)) x) : 9 ≤ n :=
  intervalNine.1.trans (least.2 (show attainable n from ⟨v,h,h.body.inside,m⟩))
end V13
