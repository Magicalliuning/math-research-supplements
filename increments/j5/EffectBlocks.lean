import RowDirections
import Assemble
/-! The three directed row budgets on a two-qutrit state.
All Hermitian cross terms come from the same effect Q. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate Kronecker
namespace Qutrit.U126
open Qutrit.U117
abbrev Mat := SqM (Idx × Idx)
def injectRow (i : Idx) (u : Small) : Vector := fun p =>
  if p.1 = i then u p.2 else 0

theorem compress_evaluation (T : Mat) (i j : Idx) (x y : Small) :
    evalC (Zeta2.sect T i j) x y = evalC T (injectRow i x) (injectRow j y) := by
  simp [evalC, Zeta2.sect, injectRow, mulVec,dotProduct,Fintype.sum_prod_type,
    ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]

theorem sect_mark (v : Vector) (i j : Idx) :
    Zeta2.sect (mark v) i j = dy (row v i) (row v j) := rfl

theorem compress_complement (v : Vector) (i : Idx) (x : Small) :
    energy (complement v) (injectRow i x) = energy (complement (row v i)) x := by
  change (evalC _ _ _).re = _
  rw [← compress_evaluation]
  have he : Zeta2.sect (complement v) i i = complement (row v i) := by
    change Zeta2.sect (1 : Mat) i i - Zeta2.sect (mark v) i i = _
    rw [Zeta2.sect_one,if_pos rfl,sect_mark]; rfl
  rw [he]; rfl

def target (v : Vector) (Q : Mat) (b : ℝ) := 1 + alpha b • mark v + b • Q

structure Data (v : Vector) (Q : Mat) (b : ℝ) : Prop where
  beta : Range b
  unit : sqLen v = 1
  pos : Q.PosSemidef
  cap : (complement v - Q).PosSemidef
  ortho : ∀ i j, i ≠ j → star (row v i) ⬝ᵥ row v j = 0

def block (v : Vector) (Q : Mat) (b : ℝ) (i j : Idx) :=
  Zeta2.sect (target v Q b) i j

def allocation (v : Vector) (b : ℝ) (i j : Idx) : SqM Idx :=
  rowCost b (sqLen (row v i)) (sqLen (row v j))
    (direction (row v i)) (direction (row v j))

theorem block_cross {v : Vector} {Q : Mat} {b : ℝ} {i j : Idx} (hij : i ≠ j) :
    block v Q b i j = off b (row v i) (row v j) (Zeta2.sect (Q-(complement v-Q)) i j) := by
  have he : Zeta2.sect (Q-(complement v-Q)) i j =
      Zeta2.sect Q i j - ((Zeta2.sect (1 : Mat) i j - Zeta2.sect (mark v) i j) -
        Zeta2.sect Q i j) := rfl
  rw [block,target,Zeta2.sect_add,Zeta2.sect_add,Zeta2.sect_scale,Zeta2.sect_scale,
    he,Zeta2.sect_one,if_neg hij,sect_mark,off,c,t]
  module

theorem block_adj {v : Vector} {Q : Mat} {b : ℝ} (h : Data v Q b) (i j : Idx) :
    (block v Q b i j)ᴴ = block v Q b j i := by
  have ha : (mark v).IsHermitian := (posSemidef_vecMulVec_self_star _).1
  have ht : (target v Q b).IsHermitian :=
    (isHermitian_one.add (ha.smul (by rfl))).add (h.pos.1.smul (by rfl))
  ext k l
  exact ht.apply (j,k) (i,l)

theorem row_sum {v : Vector} {Q : Mat} {b : ℝ} (h : Data v Q b) :
    sqLen (row v 0) + sqLen (row v 1) + sqLen (row v 2) = 1 := by
  have hh := h.unit
  rw [sqLen_sum,Fintype.sum_prod_type,Fin.sum_univ_three] at hh
  simp only [sqLen_sum]
  exact hh

theorem edges_ppt {v : Vector} {Q : Mat} {b : ℝ} (h : Data v Q b)
    {i j : Idx} (hij : i ≠ j) (hs : sqLen (row v i) + sqLen (row v j) ≤ 1) :
    LocalPPT (allocation v b i j) (block v Q b i j) (allocation v b j i) := by
  rw [block_cross hij]
  apply effect_edge h.beta (sqLen_nn _) (sqLen_nn _) hs (direction_pos _) (direction_pos _)
    (direction_eq _) (direction_eq _) rfl rfl
  intro x y
  rw [compress_evaluation,← compress_complement, ← compress_complement]
  exact centered h.pos h.cap _ _

theorem diagonal_psd {v : Vector} {Q : Mat} {b : ℝ} (h : Data v Q b)
    (i j k : Idx) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : sqLen (row v i) + sqLen (row v j) + sqLen (row v k) = 1) :
    (block v Q b i i - (allocation v b i j+allocation v b i k)).PosSemidef := by
  have hq : (Zeta2.sect Q i i).PosSemidef := h.pos.submatrix fun t => (i,t)
  have he := unspent h.beta (sqLen_nn _) (sqLen_nn _) (sqLen_nn _) hs rfl
    (h.ortho i j hij) (h.ortho i k hik) (h.ortho j k hjk)
  have hblk : block v Q b i i = 1 + alpha b • mark (row v i) + b • Zeta2.sect Q i i := by
    rw [block,target,Zeta2.sect_add,Zeta2.sect_add,Zeta2.sect_scale,Zeta2.sect_scale,
      Zeta2.sect_one,if_pos rfl,sect_mark]
    rfl
  rw [hblk,add_sub_right_comm]
  exact he.add (hq.smul h.beta.pos.le)

#print axioms edges_ppt
#print axioms diagonal_psd
end Qutrit.U126

namespace Qutrit.U126
open Qutrit.U117
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Real Kronecker

def singleRow (i : Idx) (B : SqM Idx) : Mat :=
  mark (Pi.single i 1) ⊗ₖ B

theorem singleRow_sep (i : Idx) {B : SqM Idx} (hb : B.PosSemidef) :
    Zeta2.Sep (singleRow i B) :=
  Zeta2.Sep.product (posSemidef_vecMulVec_self_star _) hb

theorem sect_single (i j k : Idx) (B : SqM Idx) : Zeta2.sect (singleRow i B) j k =
    if j = i ∧ k = i then B else 0 := by
  by_cases h : j = i <;> by_cases h' : k = i <;>
    ext x y <;> simp [Zeta2.sect,singleRow,mark,vecMulVec_apply,h,h']

def rest (v : Vector) (Q : Mat) (b : ℝ) (i j k : Idx) :=
  block v Q b i i - (allocation v b i j + allocation v b i k)

theorem effect_sorted {v : Vector} {Q : Mat} {b : ℝ} (h : Data v Q b) :
    Zeta2.Sep (target v Q b) := by
  have hs := row_sum h
  have h0 := sqLen_nn (row v 0)
  have h1 := sqLen_nn (row v 1)
  have h2 := sqLen_nn (row v 2)
  have e01 := edge_sep (edges_ppt h (i:=0) (j:=1) (by decide) (by linarith)) 0 1
  have e02 := edge_sep (edges_ppt h (i:=0) (j:=2) (by decide) (by linarith)) 0 2
  have e12 := edge_sep (edges_ppt h (i:=1) (j:=2) (by decide) (by linarith)) 1 2
  have r0 := singleRow_sep 0 (diagonal_psd h 0 1 2 (by decide) (by decide) (by decide) hs)
  have r1 := singleRow_sep 1 (diagonal_psd h 1 0 2 (by decide) (by decide) (by decide) (by linarith))
  have r2 := singleRow_sep 2 (diagonal_psd h 2 0 1 (by decide) (by decide) (by decide) (by linarith))
  have hh := ((((e01.add e02).add e12).add r0).add r1).add r2
  convert hh using 1
  apply Zeta2.sect_ext
  intro i j
  have he (i j : Idx) : Zeta2.sect (target v Q b) i j = block v Q b i j := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [Zeta2.sect_add,Zeta2.sect_edge,Zeta2.sect_pair,sect_single,he,block_adj h] <;>
    norm_num <;> ext k l <;> simp

#print axioms effect_sorted
end Qutrit.U126
