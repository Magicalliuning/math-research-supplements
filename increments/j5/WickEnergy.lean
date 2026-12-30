import WickInequality
import Control
import Mathlib.Analysis.Convex.Combination

/-! Second-moment estimates for a row and a complementary plane. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate Real
namespace Qutrit.Wick

theorem diagonal_pair {W : Big} (h : BlockPositive W) (i : T) :
    (sub W i i).PosSemidef := by
  have he : sub W i i = slice (switch W) (Pi.single i 1) := by
    ext j k
    simp [sub, slice, switch,qform, mulVec,dotProduct, Pi.single_apply]
  rw [he]
  exact slice_pos (switch_block h) _

theorem sub_adj {W : Big} (h : W.IsHermitian) (i j : T) :
    (sub W i j)ᴴ = sub W j i := by
  ext a b
  exact h.apply (j,a) (i,b)

theorem marginalB_pos {W : Big} (h : BlockPositive W) :
    (marginalB W).PosSemidef := posSemidef_sum _ (fun i _ => diagonal_pair h i)

theorem marginalA_pos {W : Big} (h : BlockPositive W) :
    (marginalA W).PosSemidef := by
  rw [← switch_b]; exact marginalB_pos (switch_block h)

def hs (A : Small) := ‖A‖^2

theorem hs_tr {A : Small} (ha : A.IsHermitian) : (A*A).trace.re = hs A := by
  have hh := U117.gram_trace A
  rw [ha.eq] at hh
  rw [hh,Complex.ofReal_re,hs]

theorem tr_unit {A : Small} (ha : A.PosSemidef) : A.trace = (A.trace.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp ha.trace_nonneg).2.symm

theorem diag_frob {A : Small} (ha : A.PosSemidef) : hs A ≤ (A.trace.re)^2 := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  unfold hs
  rw [hb,star_eq_conjTranspose,trace_mul_comm,U117.gram_trace,Complex.ofReal_re]
  exact pow_le_pow_left₀ (norm_nonneg _) ((frobenius_norm_mul _ _).trans_eq
    (by rw [frobenius_norm_conjTranspose,sq])) 2

def plus (i j : T) (c : ℂ) : C := Pi.single i 1 + c • Pi.single j 1

theorem plane_form {W : Big} (hw : BlockPositive W) (i j : T) (c : ℂ)
    (hc : c * conj c = 1) :
    (sub W i i + sub W j j + (c • sub W i j + conj c • sub W j i)).PosSemidef := by
  have he : sub W i i + sub W j j + (c • sub W i j + conj c • sub W j i) =
      slice (switch W) (plus i j c) := by
    ext a b
    simp only [slice,qform,of_apply,plus,star_add,star_smul,mulVec_add,
      mulVec_smul,dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
      mulVec_single_one,smul_eq_mul,Complex.star_def]
    simp [sub,switch]
    linear_combination -W (j,a) (j,b) * hc
  rw [he]
  exact slice_pos (switch_block hw) _

def variation (X : Small) (c : ℂ) := c • X + conj c • Xᴴ

theorem cross_phase (X : Small) :
    hs (variation X 1) + hs (variation X Complex.I) = 4*hs X := by
  have point (z w : ℂ) : ‖z+w‖^2 + ‖Complex.I*z + (-Complex.I)*w‖^2 =
      2*‖z‖^2+2*‖w‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have he : hs (variation X 1) + hs (variation X Complex.I) = 2*hs X + 2*hs Xᴴ := by
    simp only [variation,hs,U117.fsum,← Finset.sum_add_distrib,Finset.mul_sum,Matrix.add_apply,
      Matrix.smul_apply,one_smul,map_one,Complex.conj_I,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => point _ _
  rw [he,hs,hs,frobenius_norm_conjTranspose]
  ring

theorem parallelogram (X Y : Small) : hs (X+Y) + hs (X-Y) = 2*hs X+2*hs Y := by
  simp only [hs,U117.fsum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem plane_trace {W : Big} (hw : BlockPositive W) (i j : T) :
    hs (sub W i i + sub W j j) + 2*hs (sub W i j) ≤
      ((sub W i i).trace.re + (sub W j j).trace.re)^2 + 2*‖(sub W i j).trace‖^2 := by
  let X := sub W i j
  let A := sub W i i + sub W j j
  have one (c : ℂ) (hc : c*conj c=1) :
      hs (A + variation X c) ≤ ((A+variation X c).trace.re)^2 :=
    diag_frob (by unfold A variation X; rw [sub_adj hw.1]; exact plane_form hw i j c hc)
  have step (c : ℂ) (hc : c*conj c=1) :
      hs A + hs (variation X c) ≤ A.trace.re^2 + (variation X c).trace.re^2 := by
    have h0 := one c hc
    have h1 := one (-c) (by simp [hc])
    have he : variation X (-c) = -variation X c := by
      simp only [variation,map_neg,neg_smul,neg_add]
    rw [he,← sub_eq_add_neg,trace_sub,Complex.sub_re] at h1
    rw [trace_add,Complex.add_re] at h0
    linarith [parallelogram A (variation X c)]
  have ht : (variation X 1).trace.re^2 + (variation X Complex.I).trace.re^2 =
      4*‖X.trace‖^2 := by
    simp [variation,trace_add,trace_smul,trace_conjTranspose,Complex.sq_norm,Complex.normSq_apply]
    ring
  have h1 := step 1 (by simp)
  have h2 := step Complex.I (by simp)
  have htr : A.trace.re = (sub W i i).trace.re + (sub W j j).trace.re := by
    rw [show A = sub W i i + sub W j j from rfl, trace_add, Complex.add_re]
  rw [← htr]
  change hs A + 2*hs X ≤ _ + 2*‖X.trace‖^2
  linarith only [ht,h1,h2,cross_phase X]

#print axioms plane_trace
end Qutrit.Wick
