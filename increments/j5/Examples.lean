import Relaxed

/-! Two exact checks on the scope of the scalar relaxation. -/
noncomputable section
open Matrix
namespace Qutrit

def fourLevel : Spec := fun i => if i.val = 0 then 28 else if i.val = 1 then 13 else if i.val ≤ 3 then 11 else 10
def twoLevel : Spec := fun i => if i.val ≤ 1 then 7 else 3

theorem four_test : (H fourLevel 5 6).PosSemidef := by
  apply (psd_iff (H_symm ..)).mpr
  intro z
  have he : z ⬝ᵥ (H fourLevel 5 6 *ᵥ z) =
      (20*z 0 - 18*z 1 - 3*z 2)^2/20 + (76*z 1 - 74*z 2)^2/(20*76) +
        1364/76 * (z 2)^2 := by
    norm_num [H,fourLevel,mulVec,dotProduct,Fin.sum_univ_succ]
    ring!
  rw [he]
  positivity

theorem two_test : (H twoLevel 5 6).PosSemidef := by
  apply (psd_iff (H_symm ..)).mpr
  intro z
  have he : z ⬝ᵥ (H twoLevel 5 6 *ᵥ z) =
      (6*z 1 - 4*z 0)^2/6 + (6*z 2 - 4*z 0)^2/6 + 2/3*(z 0)^2 := by
    norm_num [H,twoLevel,mulVec,dotProduct,Fin.sum_univ_succ]
    ring!
  rw [he]
  positivity

theorem four_feasible : Feasible fourLevel := by
  refine ⟨?_,?_,four_test,?_⟩
  · apply sorted <;> norm_num [fourLevel]
  · intro i; fin_cases i <;> norm_num [fourLevel]
  · have he : H fourLevel 6 5 = H fourLevel 5 6 := by norm_num [H,fourLevel]
    rw [he]; exact four_test

theorem two_feasible : Feasible twoLevel := by
  refine ⟨?_,?_,two_test,?_⟩
  · apply sorted <;> norm_num [twoLevel]
  · intro i; fin_cases i <;> norm_num [twoLevel]
  · have he : H twoLevel 6 5 = H twoLevel 5 6 := by norm_num [H,twoLevel]
    rw [he]; exact two_test

theorem four_gain :
    Feasible fourLevel ∧ total fourLevel = 113 ∧ excess fourLevel = 791 ∧
    tilt fourLevel = 109 ∧ budget fourLevel < 0 ∧ ASep fourLevel := by
  refine ⟨four_feasible,?_,?_,?_,?_,clipped_sep four_feasible ?_ ?_ ?_⟩ <;>
    norm_num [budget,gap,fee,excess,tilt,squareSum,total,Fin.sum_univ_succ,fourLevel]

/-- A failure of WeakPass is not evidence that the orbit is entangled. -/
theorem two_limit :
    Feasible twoLevel ∧ total twoLevel = 35 ∧ excess twoLevel = 63 ∧
    tilt twoLevel = 7 ∧ ¬ WeakPass twoLevel := by
  refine ⟨two_feasible,?_,?_,?_,down_failure two_feasible.1 ?_⟩ <;>
    norm_num [excess,tilt,squareSum,total,Fin.sum_univ_succ,twoLevel]

#print axioms four_gain
#print axioms two_limit
end Qutrit
