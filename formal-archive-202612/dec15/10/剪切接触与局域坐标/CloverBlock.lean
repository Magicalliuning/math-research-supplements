import Mathlib

namespace CloverBlock
noncomputable section

abbrev Row := Fin 4 → ℝ
abbrev Patch := Fin 3 → Fin 4 → Fin 4 → ℝ × ℝ
abbrev Table := Fin 3 → Fin 4 → Row

/-- Coefficients at offsets (-1,4,0,1) or (-1,4,2,3). -/
def line (low : Bool) (x : Row) : Row :=
  if low then ![-x 0, x 3, -x 1, x 0 - x 2]
  else ![-x 0, x 3, x 1 - x 3, x 2]

def undoLine (low : Bool) (y : Row) : Row :=
  if low then ![-y 0, -y 2, -y 0 - y 3, y 1]
  else ![-y 0, y 2 + y 1, y 3, y 1]

theorem line_left (l : Bool) (x : Row) : undoLine l (line l x) = x := by
  funext i
  cases l <;> fin_cases i <;> simp [undoLine, line]

theorem line_right (l : Bool) (x : Row) : line l (undoLine l x) = x := by
  funext i
  cases l <;> fin_cases i <;> simp [undoLine, line]

/-- For each colour the two readouts correspond to distinct first coordinates. -/
def mix (c : Fin 3) (x : ℝ × ℝ) : ℝ × ℝ :=
  ![(x.1,x.2), (x.1+x.2,x.1), (x.2,x.1+x.2)] c
def unmix (c : Fin 3) (z : ℝ × ℝ) : ℝ × ℝ :=
  ![(z.1,z.2), (z.2,z.1-z.2), (z.2-z.1,z.1)] c

theorem mix_left (c : Fin 3) (x : ℝ × ℝ) : unmix c (mix c x) = x := by
  fin_cases c <;> simp [unmix, mix]

theorem mix_right (c : Fin 3) (z : ℝ × ℝ) : mix c (unmix c z) = z := by
  fin_cases c <;> simp [unmix, mix]

def rows (u : Patch) : Table × Table :=
  (fun c j => line (decide (j.val < 2)) (fun i => (mix c (u c i j)).1),
   fun c i => line (decide (2 ≤ i.val)) (fun j => (mix c (u c i j)).2))

def solve (w : Table × Table) : Patch :=
  fun c i j => unmix c (undoLine (decide (j.val < 2)) (w.1 c j) i,
                        undoLine (decide (2 ≤ i.val)) (w.2 c i) j)

theorem recover_input : Function.LeftInverse solve rows := by
  intro u
  funext c i j
  simp [solve, rows, line_left, mix_left]

theorem recover_output : Function.RightInverse solve rows := by
  intro w
  apply Prod.ext
  · funext c j
    simp [rows, solve, mix_right, line_right]
  · funext c i
    simp [rows, solve, mix_right, line_right]

theorem patch_bijective : Function.Bijective rows :=
  ⟨recover_input.injective, recover_output.surjective⟩

end
end CloverBlock

#print axioms CloverBlock.line_left
#print axioms CloverBlock.line_right
#print axioms CloverBlock.mix_left
#print axioms CloverBlock.mix_right
#print axioms CloverBlock.recover_input
#print axioms CloverBlock.recover_output
#print axioms CloverBlock.patch_bijective
