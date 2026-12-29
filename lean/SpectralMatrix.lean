import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Scalar
open Matrix
open scoped ComplexOrder Real Kronecker
namespace Wave
noncomputable section
abbrev I3 := Fin 3
abbrev Idx := I3 × I3
abbrev Op := Matrix Idx Idx ℂ
abbrev Mat := Matrix I3 I3 ℂ
abbrev Vec := Idx → ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem project_pos {P : Matrix ι ι ℂ} (hh : P.IsHermitian) (hp : P * P = P) :
    P.PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose P
  rwa [hh.eq, hp] at h

theorem compl_idem {P : Matrix ι ι ℂ} (hp : P * P = P) :
    (1-P)*(1-P) = 1-P := by
  rw [mul_sub, mul_one, sub_mul, one_mul,hp,sub_self,sub_zero]

theorem trace_rank {P : Matrix ι ι ℂ} (hh : P.IsHermitian) (hp : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  classical
  let U : Matrix ι ι ℂ := hh.eigenvectorUnitary
  let c := fun i => (hh.eigenvalues i : ℂ)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have he : P = U * diagonal c * Uᴴ := hh.spectral_theorem
  have e : Uᴴ * P * U = diagonal c := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
  have hpu : P * U = U * diagonal c := by rw [he,Matrix.mul_assoc,hu,mul_one]
  have hid : diagonal c * diagonal c = diagonal c := by
    calc
      _ = Uᴴ * P * (U * diagonal c) := by rw [← Matrix.mul_assoc,e]
      _ = diagonal c := by rw [← hpu,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ P P,hp,e]
  rw [Matrix.diagonal_mul_diagonal] at hid
  rw [hh.trace_eq_sum_eigenvalues,hh.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change c i = _
  by_cases h : hh.eigenvalues i = 0
  · simp [c,h]
  · have hn : c i ≠ 0 := by simpa [c] using h
    have hi := congrFun (congrFun hid i) i
    simp only [diagonal_apply_eq] at hi
    rw [if_pos h,Nat.cast_one]
    exact mul_left_cancel₀ hn (hi.trans (mul_one _).symm)

theorem trace_complement {P : Op} (hh : P.IsHermitian) (hp : P * P = P) :
    (1-P).trace.re = 9-(P.rank : ℝ) := by
  rw [trace_sub,trace_one,trace_rank hh hp]
  norm_num [Idx,I3]

omit [DecidableEq ι] in
theorem cross_pos {B : Matrix ι ι ℂ} (hb : B.PosSemidef) (i j : ι) :
    (B i j).re + (B j i).re ≤ (B i i).re + (B j j).re := by
  classical
  have r := (Complex.nonneg_iff.mp
    (hb.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1))).1
  simp [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    single_dotProduct] at r
  linarith only [r]

theorem cross_le {B : Matrix ι ι ℂ} (hb : B.PosSemidef) (hc : (1-B).PosSemidef)
    {i j : ι} (hn : i ≠ j) :
    max 0 ((B i j).re + (B j i).re) ∈ Set.Icc (0:ℝ) 1 ∧
    max 0 ((B i j).re + (B j i).re) ≤ (B i i).re + (B j j).re := by
  have h0 := cross_pos hb i j
  have h1 : -((1-B) i j).re - ((1-B) j i).re ≤ ((1-B) i i).re + ((1-B) j j).re := by
    have h := (Complex.nonneg_iff.mp
      (hc.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1))).1
    simp [Matrix.mulVec_add,add_dotProduct,dotProduct_add,single_dotProduct, hn,hn.symm] at h
    simp [hn,hn.symm]
    linarith only [h]
  simp only [Matrix.sub_apply, Matrix.one_apply, if_neg hn, if_neg (Ne.symm hn), if_true,
    Complex.sub_re,Complex.one_re,Complex.zero_re] at h1
  have hi := (Complex.nonneg_iff.mp (hb.diag_nonneg (i:=i))).1
  have hj := (Complex.nonneg_iff.mp (hb.diag_nonneg (i:=j))).1
  exact ⟨⟨le_max_left _ _,max_le (by norm_num) (by linarith only [h0,h1])⟩,
    max_le (add_nonneg hi hj) h0⟩

omit [Fintype ι] in
theorem diag_bounds {B : Matrix ι ι ℂ} (hb : B.PosSemidef) (hc : (1-B).PosSemidef)
    (i : ι) : (B i i).re ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(Complex.nonneg_iff.mp hb.diag_nonneg).1, ?_⟩
  have h := (Complex.nonneg_iff.mp (hc.diag_nonneg (i:=i))).1
  simpa using h

def charge (B : Op) (i j : I3) : ℝ := (B (i,j) (j,i)).re + (B (j,i) (i,j)).re
def score (B : Op) (s : I3 → ℝ) : ℝ :=
  ∑ i, ∑ j, s i*s j*(B (j,i) (i,j)).re

theorem compression_bound {B : Op} (hb : B.PosSemidef) (hc : (1-B).PosSemidef)
    {m t : ℝ} (hm : B.trace.re ≤ m) (ht : 0 ≤ t) (hr : ScalarBound m t)
    (s : I3 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    t*score B s ≤ (1+t)*(∑ i, (s i)^2) := by
  have h01 := cross_le hb hc (i:=(0,1)) (j:=(1,0)) (by decide)
  have h02 := cross_le hb hc (i:=(0,2)) (j:=(2,0)) (by decide)
  have h12 := cross_le hb hc (i:=(1,2)) (j:=(2,1)) (by decide)
  have H : (B (0,0) (0,0)).re + (B (1,1) (1,1)).re + (B (2,2) (2,2)).re +
      max 0 (charge B 0 1) + max 0 (charge B 0 2) + max 0 (charge B 1 2) ≤ m := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_three,
      Complex.add_re] at hm
    unfold charge
    linarith only [h01.2,h02.2,h12.2,hm]
  let w : Weights m := ⟨_,_,_,_,_,_,diag_bounds hb hc (0,0),diag_bounds hb hc (1,1),
      diag_bounds hb hc (2,2), h01.1,h02.1,h12.1,H⟩
  have h (i j : I3) := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (charge B i j))
    (mul_nonneg (hs i) (hs j))
  rw [Fin.sum_univ_three]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht) (hr w (s 0) (s 1) (s 2) (hs _) (hs _) (hs _))
  simp only [score,Fin.sum_univ_three,Weights.value,w]
  have p := h 0 1
  have q := h 0 2
  have r := h 1 2
  unfold charge at p q r
  linarith only [p,q,r]

theorem compression_psd {P L : Op} (hh : P.IsHermitian) (hp : P * P = P)
    (hl : (Lᴴ*L)*(Lᴴ*L) = Lᴴ*L) (hll : L * (Lᴴ*L) = L) :
    (Lᴴ*P*L).PosSemidef ∧ (1-Lᴴ*P*L).PosSemidef ∧ (Lᴴ*P*L).trace.re ≤ P.trace.re := by
  have a := project_pos hh hp
  have b := project_pos (isHermitian_one.sub hh) (compl_idem hp)
  have c := project_pos (isHermitian_one.sub (posSemidef_conjTranspose_mul_self L).isHermitian)
    (compl_idem hl)
  have e : (L*Lᴴ)*(L*Lᴴ) = L*Lᴴ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc L Lᴴ L,hll]
  have d := project_pos (isHermitian_one.sub (posSemidef_self_mul_conjTranspose L).isHermitian)
    (compl_idem e)
  refine ⟨a.conjTranspose_mul_mul_same L,?_,?_⟩
  · have h := c.add (b.conjTranspose_mul_mul_same L)
    rw [mul_sub, mul_one, sub_mul] at h
    convert h using 1
    abel
  · have h := (Complex.nonneg_iff.mp (d.mul_mul_conjTranspose_same P).trace_nonneg).1
    rw [hh.eq,mul_sub,mul_one,sub_mul,hp,trace_sub,Complex.sub_re,sub_nonneg] at h
    rw [trace_mul_cycle,← Matrix.mul_assoc,trace_mul_cycle,hp] at h
    exact h

end
end Wave
#print axioms Wave.trace_rank
#print axioms Wave.compression_psd
#print axioms Wave.compression_bound

