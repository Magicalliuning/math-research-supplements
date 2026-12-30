import FiveFail

/-! The two example price lists are both derived from strictly
increasing real vectors of sum one and squared norm below one.
These spectral side conditions do not supply a product-positive frame. -/
noncomputable section
namespace Qutrit.CommonList.Five

def diff (b : Fees) : Spec := fun i =>
  if i.val = 0 then -b 0 else if i.val = 1 then b 0-b 1 else if i.val = 2 then b 1-b 2
  else if i.val = 3 then b 2-b 3 else if i.val = 4 then b 3-b 4
  else if i.val = 5 then b 4-b 5 else if i.val = 6 then b 5-b 6
  else if i.val = 7 then b 6-b 7 else 1+b 7

theorem trace_diff (b : Fees) : (∑ i, diff b i) = 1 := by
  norm_num [diff,Fin.sum_univ_succ]
  <;> ring

set_option maxHeartbeats 600000 in
theorem recover (b : Fees) (j : Fin 8) :
    -∑ i, step j i * diff b i = b j := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,step,diff] <;> ring!

theorem increasing (t : Bool) : StrictMono (diff (fees t)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  cases t <;> fin_cases i <;> norm_num [diff,fees,numer_at]

theorem purity (t : Bool) : (∑ i, (diff (fees t) i)^2) < 1 := by
  cases t <;> norm_num [diff,fees,numer_at,Fin.sum_univ_succ]

theorem side_conditions :
    (∀ t : Bool, StrictMono (diff (fees t)) ∧ (∑ i, diff (fees t) i) = 1 ∧
      (∑ i, (diff (fees t) i)^2) < 1 ∧ ∀ i : Fin 8,
       -∑ j, step i j * diff (fees t) j = fees t i) ∧
    (∀ i : Fin 8, i ≠ 5 → fees true i = fees false i) ∧
    Valid (fees false) ∧ (∀ T : Finset (Fin 8), T.card ≤ 4 → ValidOn (↑T) (fees true)) ∧
    ¬ ValidOn (↑support) (fees true) :=
  ⟨fun t => ⟨increasing t,trace_diff _,purity t,recover _⟩,agreement,baseline,all_four,fails⟩

#print axioms recover
#print axioms increasing
#print axioms purity
#print axioms side_conditions
end Qutrit.CommonList.Five
