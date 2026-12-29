import ThreeEdges
import BaseZ2

/-! Assemble the three edges into a two-qutrit separable operator using the
prior 2×3 PPT theorem. The two columns in this file are arbitrary and need
not be unit vectors or orthogonal. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.U117

abbrev Idx := Fin 3
abbrev Vector := Idx × Idx → ℂ
abbrev Small := Idx → ℂ

def rowPair (x y : Vector) (i : Idx) : Twin Idx :=
  Matrix.of fun k j => if j = 0 then x (i,k) else y (i,k)
def row (x : Vector) (i : Idx) := Zeta2.strand x i

theorem rowPair_prod (x y : Vector) (i j : Idx) :
    rowPair x y i * (rowPair x y j)ᴴ =
      dy (row x i) (row x j) + dy (row y i) (row y j) := by
  ext k l
  simp [Matrix.mul_apply,Fin.sum_univ_two,dy,vecMulVec_apply,rowPair,row,Zeta2.strand]

theorem col0 (x y : Vector) (i : Idx) : (rowPair x y i).col 0 = row x i := rfl
theorem col1 (x y : Vector) (i : Idx) : (rowPair x y i).col 1 = row y i := rfl

def state (x y : Vector) : SqM (Idx × Idx) := 1 + (mark x + mark y)

theorem edge_sep {A X B : SqM Idx} (h : LocalPPT A X B) (i j : Idx) :
    Zeta2.Sep (Zeta2.edge i j (Zeta2.pairBlocks A X Xᴴ B)) := by
  apply Zeta2.sep_edge
  apply Zeta2.ppt_of_two_three
  exact ⟨Zeta2.blocks_pos h.1, by rw [Zeta2.pt_blocks]; exact Zeta2.blocks_pos h.2⟩

theorem dy_right (y z : Small) (s : ℝ) : dy y (s • z) = s • dy y z := by
  simpa using dy_scale 1 s y z

theorem dy_left (y z : Small) (s : ℝ) : dy (s • y) z = s • dy y z := by
  simpa using dy_scale s 1 y z

theorem prepared_sep {x y : Vector} {r : ℝ} {z : Small} (hx : row x 2 = 0)
    (hy : row y 2 = √r • z) (hp : Prepared (rowPair x y 0) (rowPair x y 1) r z) :
    Zeta2.Sep (state x y) := by
  obtain ⟨A,B,C,D,hab,hc,hd,hs⟩ := edges hp
  have hh := Zeta2.Sep.add (Zeta2.Sep.add (edge_sep hab 0 1) (edge_sep hc 0 2))
    (edge_sep hd 1 2)
  convert hh using 1
  apply Zeta2.sect_ext
  intro i j
  have hm (v : Vector) (k l : Idx) : Zeta2.sect (mark v) k l = dy (row v k) (row v l) := rfl
  have hzero (v : Small) : dy v 0 = 0 := by simp [dy]
  have hzero' (v : Small) : dy 0 v = 0 := by simp [dy]
  have he (v : Small) : dy v v = mark v := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [state,Zeta2.sect_add,Zeta2.sect_one,hm,Zeta2.sect_edge,Zeta2.sect_pair,
      side,allocated,col0,col1,Matrix.conjTranspose_smul,star_trivial,rowPair_prod,
      conjTranspose_add,dy_adj] <;>
    norm_num [he]
  all_goals simp [hx,hy,hzero,hzero',hs,dy_left,dy_right,mark_scale,Real.sq_sqrt hp.1,
    show mark (0 : Small) = 0 by simp [mark]] <;> abel

#print axioms prepared_sep
end Qutrit.U117
