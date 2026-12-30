import Branches
open Set V13.Gram V13.Orbit
noncomputable section
namespace V13.Tube

def mirror : Labels → Labels := ![0,12,11,10,9,8,7,6,5,4,3,2,1]
theorem inv : ∀ i, mirror (mirror i) = i := by decide +kernel

def reflect (X : Fin 3 → E) := ![X 0,-X 1,-X 2]

theorem unchanged (X : Fin 3 → E) : size (reflect X) = size X := by
  simp [size,reflect,Fin.sum_univ_succ]

theorem mirrorLin (X : Fin 3 → E) (i : Labels) :
    lin (reflect X) (sample i) = lin X (sample (mirror i)) := by
  have q : ∀ i, sample (mirror i) =
      ![sample i 0, -sample i 1, -sample i 2] := by
    intro i;funext j
    exact (show ∀ i j, sample (mirror i) j = ![sample i 0,-sample i 1,-sample i 2] j by
      decide +kernel) i j
  rw [q]
  simp [lin,Fin.sum_univ_succ,reflect]

theorem reflRoot {r : Labels} (h : rejectedRoot sample (mirror r)) :
    rejectedRoot sample r := by
  intro v X shape nz near m
  let w := v ∘ mirror
  have bij : Function.Bijective mirror := Function.Involutive.bijective inv
  have range : Set.range w = Set.range v := by
    rw [show Set.range w = _ from Set.range_comp v mirror,bij.2.range_eq,image_univ]
  have eq : hull w = hull v := congrArg (convexHull ℝ) range
  have body : Shape w := by
    refine ⟨shape.inj.comp bij.1,?_,?_⟩
    · rw [eq,range]; exact shape.exactVertices
    rw [eq]; exact shape.full
  have non : ∃ i, reflect X i ≠ 0 := by
    obtain ⟨i,e⟩ := nz
    exact ⟨i,by fin_cases i <;> simpa [reflect] using e⟩
  apply h w (reflect X) body non
  · intro i
    rw [spoke,eq,mirrorLin,unchanged]
    exact near _
  rw [eq,show w (mirror r) = v r from congrArg v (inv r)]
  exact m

end V13.Tube
