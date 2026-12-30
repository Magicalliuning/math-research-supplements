import FiveData

/-! The two pencils of the five-position obstruction.
This tests the information retained by a list projection. It does
not assert block-positive realizability of either rational list. -/
noncomputable section
open Set
namespace Qutrit.CommonList.Five

def x : Spec := fun i =>
  if i = 0 then 3001 else if i = 1 then 2960 else if i.val < 5 then 1600
  else if i = 5 then 1440 else if i = 6 then 1280 else 1081

theorem numer_at (t : Bool) (i : Fin 8) : numer t i =
    if i.val = 0 then 40800000 else if i.val = 1 then 69600000
    else if i.val = 2 then 89939950 else if i.val = 3 then 75503950
    else if i.val = 4 then 55164000 else if i.val = 5 then (if t then 28684001 else 28684000)
    else if i.val = 6 then -2636000 else -43436050 := by
  fin_cases i <;> rfl

theorem q56 (p : Triple) :
    halfForm 5 6 p x = 1280*(p 1-3/4*p 0)^2 + 1600*(p 2-19/40*p 0)^2 := by
  norm_num [x,halfForm,Fin.ext_iff]
  ring

theorem q65 (p : Triple) :
    halfForm 6 5 p x = 1440*(p 1-2/3*p 0)^2 + 1600*(p 2-21/40*p 0)^2 := by
  norm_num [x,halfForm,Fin.ext_iff]
  ring

theorem x_ok : Feasible x ∧ usesGaps (↑support) x := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · apply Fin.antitone_iff_succ_le.mpr
    intro i; fin_cases i <;> norm_num [x,Fin.ext_iff]
  · intro i; fin_cases i <;> norm_num [x,Fin.ext_iff]
  · apply (halfForm_psd ..).mpr
    intro p; rw [q56]; positivity
  · apply (halfForm_psd ..).mpr
    intro p; rw [q65]; positivity
  · intro i hi
    have h : i = 2 ∨ i = 3 ∨ i = 7 := by
      have hn : ∀ j : Fin 8, j ∉ support → j = 2 ∨ j = 3 ∨ j = 7 := by decide
      exact hn i hi
    rcases h with rfl | rfl | rfl <;> exact sub_self _

theorem price_x (b : Fees) :
    bill b x = 41 * b 0 + 1360 * b 1 + 160 * b 4 + 160 * b 5 + 199 * b 6 := by
  rw [bill_formula]
  norm_num [x,Fin.ext_iff]

#print axioms numer_at
#print axioms x_ok
#print axioms price_x
end Qutrit.CommonList.Five
