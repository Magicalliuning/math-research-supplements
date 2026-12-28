import Overhang

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

/-- A positive-area base with NO area strictly behind the contact
chord. Its outline is a triangle and its apex projection is external. -/
def ex (i : ℕ) : P :=
  if i=1 then b else if i=2 then ⟨1/4,1/4⟩ else a

set_option maxHeartbeats 1000000 in
theorem exData : Data ex 1 2 := by
  refine ⟨rfl,rfl,rfl,by decide,by decide,?_,?_,?_,?_,?_⟩
  · intro i h;interval_cases i <;> norm_num [ex,a,b]
  · intro i h j g;interval_cases i <;> interval_cases j <;>
      norm_num [D,ex,a,b,Shadow.turn]
  · intro i h;interval_cases i <;> norm_num [ex,a,b,z]
  · intro i h l;interval_cases i <;> norm_num [ex,a,b,z]
  · intro i h l;interval_cases i <;> norm_num [D,ex,a,b,O,Shadow.turn]

theorem exValues : area ex 3 a=1/2 ∧ area ex 1 a=0 ∧
    area (hull ex 1) 3 a=1 ∧ mean ex 3 P.x=5/12 ∧ mean ex 3 P.y=5/12 ∧
    mean (hull ex 1) 3 P.x=1/3 ∧ mean (hull ex 1) 3 P.y=1/3 := by
  norm_num [mean,mass,area,D,Finset.sum_range_succ,hull,ex,Shadow.turn,a,b,O]

theorem noPositiveRear : ¬∃ n h M, Outline.Prefix n (area ex 1 a) h M := by
  rintro ⟨n,h,M,w⟩
  exact (Outline.fan_bound w).1.ne' exValues.2.1

theorem flatTransfer :
    let dx := mean ex 3 P.x-mean (hull ex 1) 3 P.x
    let dy := mean ex 3 P.y-mean (hull ex 1) 3 P.y
    0 ≤ dx ∧ 0 ≤ dy ∧ 3*(dx+dy) ≤ 1 :=
  exData.transfer (by rw [show 1+2=3 by rfl,exValues.1];norm_num)

end
end Chord
