import SignedRows
import HollowTwo
/-! Assembly of the signed weak edges for the same choice of row weights. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real
namespace Qutrit.U171
open U117 U711
def signedMark (b : ℝ) (x y : PlaneVec) : Two := mark2 (1-b^2) (-(2*b)) x y
def signedMade (a b : ℝ) (x y : PlaneVec) (u v : LocalVec) : Op :=
  1 - mark2 (1-b^2) (-(2*b)) (actual a x u) (actual a y v)

def strong (a b k l : ℝ) (x y : PlaneVec) := 1-(1-a) • signedMark b x y - diagCost k l

def paidSigned (a b k d : ℝ) (x y : PlaneVec) (u v : LocalVec) (i : Fin 2) : Two :=
  let X := crossScaled (fiber x i) (fiber y i) u v a (1-b^2) (-(2*b))
  Zeta2.pairBlocks (k • 1) X Xᴴ (d • 1)

set_option maxHeartbeats 1200000 in
theorem assemble_signed {a b k l d e : ℝ} (ha : 0 ≤ a) (ht : a ≤ 1)
    (hs : d+e = weakRow a b) (x y : PlaneVec) (u v : LocalVec) :
    signedMade a b x y u v - includeTwo (1 - (1-a) • signedMark b x y - diagCost k l) =
      Zeta2.edge 0 2 (paidSigned a b k d x y u v 0) +
      Zeta2.edge 1 2 (paidSigned a b l e x y u v 1) +
      Zeta2.tailBlock (a • ((1-b^2) • (1 : RowOp) - mark2 (1-b^2) (-(2*b)) u v)) := by
  have he (M : Two) : includeTwo M = Zeta2.edge 0 1 M := rfl
  have hy (z : LocalVec) : dy z z = mark z := rfl
  have hv (r : ℝ) (z : PlaneVec) (i : Fin 2) :
      Zeta2.strand (r • z) i = r • fiber z i := rfl
  have hu (z : PlaneVec) (i : Fin 2) : Zeta2.strand z i = fiber z i := rfl
  have heq : e = 1-a*(1-b^2)-d := by unfold weakRow at hs; linarith
  apply Zeta2.sect_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [signedMade,he,section_sub,signedMark,mark2,Zeta2.sect_add,Zeta2.sect_one,
      Zeta2.sect_scale,section_mark,Zeta2.sect_edge,Zeta2.sect_tail,diagCost,paidSigned,
      Zeta2.sect_pair,crossScaled,U711.cross,conjTranspose_add,conjTranspose_smul,star_trivial,
      dy_adj,actual,Zeta2.join_strand,Fin.ext_iff] <;>
    norm_num [hv,hu,dy_scale,hy,mark_scale,Real.sq_sqrt ha,
      Real.sq_sqrt (sub_nonneg.mpr ht),heq] <;>
    (try simp only [Real.mul_self_sqrt (sub_nonneg.mpr ht)]) <;> module

theorem signed_cap {I : Type} [Fintype I] [DecidableEq I] {x y : I → ℂ}
    (hx : sqLen x = 1) {a b : ℝ} (h : Left a b) :
    ((1-b^2) • (1 : SqM I) - mark2 (1-b^2) (-(2*b)) x y).PosSemidef := by
  have hh := mark_cap x
  rw [hx,one_smul] at hh
  have ha : 0 ≤ 1-b^2 := by linarith [h.first_range.1]
  have hp := (hh.smul ha).add ((posSemidef_vecMulVec_self_star y).smul h.second_range.1)
  rw [mark2,neg_smul,← sub_eq_add_neg]
  rw [smul_sub] at hp
  convert hp using 1
  unfold mark; abel

theorem weak_paid {a b k l d e : ℝ} (h : Left a b) {x y : PlaneVec}
    {u v : LocalVec} (hx : U711.Pair x y) (hu : U711.Pair u v) (ho : OrthFibers x y)
    (hp : Plan a b (sqLen (fiber x 0)) (sqLen (fiber y 0)) k l d e) :
    Sep (signedMade a b x y u v - includeTwo (strong a b k l x y)) := by
  obtain ⟨hk,hl,_,_,hd,he,hs,hk0,hl0,_⟩ := hp
  have h1 : sqLen (fiber x 1) = 1 - sqLen (fiber x 0) := by linarith [split_mass x,hx.len.1]
  have h2 : sqLen (fiber y 1) = 1 - sqLen (fiber y 0) := by linarith [split_mass y,hx.len.2]
  rw [← h1,← h2] at hl0
  have ht := edge_ppt hu h.a0 h.a1 (signed_bound (ho 0) b) hk hd hk0
  have hw := edge_ppt hu h.a0 h.a1 (signed_bound (ho 1) b) hl he hl0
  rw [strong,assemble_signed h.a0 h.a1 hs]
  exact sep_of_old (Zeta2.Sep.add (Zeta2.Sep.add (edge_sep ht 0 2) (edge_sep hw 1 2))
    (Zeta2.sep_tail ((signed_cap (y:=v) hu.len.1 h).smul h.a0)))

#print axioms weak_paid
end Qutrit.U171
