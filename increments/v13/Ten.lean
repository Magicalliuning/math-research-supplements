import SingleNine
import C112Result
import C113Result
import C209Result
import C210Result
import C253Result
import C254Result
import C272Result
import C273Result
import C279Result
import C280Result
import C281Result
import C282Result
import C283Result
import C284Result
import C285Result

namespace V13.Registry

theorem dualComplete : dualCases :=
  ⟨C112.doneCase,
    C113.doneCase,
    C209.doneCase,
    C210.doneCase,
    C253.doneCase,
    C254.doneCase,
    C272.doneCase,
    C273.doneCase,
    C279.doneCase,
    C280.doneCase,
    C281.doneCase,
    C282.doneCase,
    C283.doneCase,
    C284.doneCase,
    C285.doneCase⟩

end V13.Registry

namespace V13

theorem noNine : ¬attainable 9 := Registry.census (Registry.reduceDual Registry.dualComplete)

theorem intervalTen : 10 ≤ minimum ∧ minimum ≤ 14 :=
  ⟨Registry.dualTen Registry.dualComplete,interval.2⟩

theorem tenOfSolid {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin 3)} (h : Shape v)
    (m : ∃! x, unstable (hull v) (centroid (hull v)) x) : 10 ≤ n :=
  intervalTen.1.trans (least.2 (show attainable n from ⟨v,h,h.body.inside,m⟩))

end V13

#check V13.noNine
#check V13.intervalTen
#check V13.tenOfSolid
#print axioms V13.Registry.dualComplete
#print axioms V13.noNine
#print axioms V13.intervalTen
#print axioms V13.tenOfSolid
