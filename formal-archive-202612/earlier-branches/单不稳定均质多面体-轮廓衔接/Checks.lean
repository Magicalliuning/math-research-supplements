import Cover
import Mathlib.Tactic.FinCases

namespace Border
open Shadow Lens Mesh Real
noncomputable section

/-- Test data for the finite coordinate predicates. The apex projects
to a base vertex. The last two extra labels test the half-planes on
a side and in the interior. They need not be actual polytope vertices. -/
def probes (i : Fin 6) : V :=
  if i.val=0 then ⟨⟨0,0⟩,0⟩ else if i.val=1 then ⟨⟨3,0⟩,0⟩ else
    if i.val=2 then ⟨⟨0,3⟩,0⟩ else if i.val=3 then ⟨⟨0,0⟩,4⟩ else
      if i.val=4 then ⟨⟨1,0⟩,0⟩ else ⟨⟨1,1⟩,0⟩

def before (i : Fin 3) : Fin 3 := if i.val=0 then 2 else if i.val=1 then 0 else 1
def after (i : Fin 3) : Fin 3 := if i.val=0 then 1 else if i.val=1 then 2 else 0
def key (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩

set_option maxHeartbeats 2000000 in
def probeRim : Rim probes (Fin 3) where
  i := key
  prev := before
  next := after
  different := fun _ _ h => Fin.ext (congrArg (fun j : Fin 6 => j.val) h)
  ccw := by intro i;fin_cases i <;> norm_num [before,after,Shadow.turn,key,probes]
  left := by intro i j;fin_cases i <;> fin_cases j <;> norm_num [before,Shadow.turn,key,probes]
  right := by intro i j;fin_cases i <;> fin_cases j <;> norm_num [after,Shadow.turn,key,probes]

def probeFan : Fan where
  n := 1
  a := fun _ => ⟨0,0⟩
  b := fun _ => ⟨3,0⟩
  d := fun _ => ⟨0,3⟩
  tip := ⟨⟨0,0⟩,4⟩
  high := by norm_num
  oriented := by intro _;norm_num [Shadow.turn]
  nonempty := ⟨0⟩

theorem probeStar : Star probeRim probeFan 0 := by
  refine ⟨⟨3,rfl⟩,by simp [probeFan],fun _ => rfl,?_,?_⟩
  · intro i; have e : i.val=0 := by have g : i.val<1 := i.isLt;omega
    rw [e];rfl
  · intro i; have e : i.val=0 := by have g : i.val<1 := i.isLt;omega
    rw [e];rfl

theorem probesInject : Function.Injective (pt probeRim) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [pt,probeRim,key,probes] at e

theorem probeCover (i : Fin 6) :
    ∃ j, Triangle (probeFan.a j) (probeFan.b j) (probeFan.d j) (probes i).p := by
  apply (probeStar.cover probesInject _).mp
  intro a;rw [← rotate];exact probeRim.right a i

theorem probeMean : probeFan.base =
    (probeStar.labels.sides probesInject).outline.base :=
  probeStar.same _

def zeroStep (i : ℕ) : P := if i=0 then rootV else ⟨-1/2,1/2⟩

theorem weakTie : Shadow.slope O (zeroStep 1) (zeroStep 0)=0 ∧ Steps zeroStep 1 := by
  refine ⟨by norm_num [Shadow.slope,O,zeroStep,rootV],rfl,?_⟩
  intro i hi
  rw [show i=0 by omega]
  norm_num [Shadow.turn,Shadow.slope,O,zeroStep,rootV]

theorem emptyArm (z : ℤ) (X : ℝ) :
    ∃ a r, Polar (zeroStep 0) a r ∧
      Chain z X 0 a r false (A zeroStep 0) (B z zeroStep 0) :=
  Steps.traverse ⟨rfl,fun _ h => by omega⟩ (by simp [Mark])

theorem weakArm (z : ℤ) :
    ∃ a r, Polar (zeroStep 1) a r ∧
      Chain z (Lens.linear z (zeroStep 1)) 1 a r true (A zeroStep 1) (B z zeroStep 1) :=
  weakTie.2.traverse (fun _ => ⟨1,by decide,le_rfl,rfl⟩)

end
end Border
