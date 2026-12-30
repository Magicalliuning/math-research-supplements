import Census
import C47Result
import C84Result
import C102Result
import C109Result
import C141Result
import C142Result
import C215Result
import C262Result

namespace V13.Registry

def dualCases : Prop :=
  reject t9_112 ∧
  reject t9_113 ∧
  reject t9_209 ∧
  reject t9_210 ∧
  reject t9_253 ∧
  reject t9_254 ∧
  reject t9_272 ∧
  reject t9_273 ∧
  reject t9_279 ∧
  reject t9_280 ∧
  reject t9_281 ∧
  reject t9_282 ∧
  reject t9_283 ∧
  reject t9_284 ∧
  reject t9_285

theorem reduceDual (d : dualCases) : pending := by
  obtain ⟨h112,h113,h209,h210,h253,h254,h272,h273,h279,h280,h281,h282,h283,h284,h285⟩ := d
  exact ⟨C47.doneCase,
    C84.doneCase,
    C102.doneCase,
    C109.doneCase,
    h112,
    h113,
    C141.doneCase,
    C142.doneCase,
    h209,
    h210,
    C215.doneCase,
    h253,
    h254,
    C262.doneCase,
    h272,
    h273,
    h279,
    h280,
    h281,
    h282,
    h283,
    h284,
    h285⟩

theorem dualTen (h : dualCases) : 10 ≤ minimum := lowerTen (reduceDual h)

end V13.Registry

#print V13.Registry.dualCases
#print axioms V13.Registry.reduceDual
#print axioms V13.Registry.dualTen
