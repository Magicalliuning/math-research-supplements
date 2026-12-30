import WickThree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Complex-linear and positivity interface to the finite third moment.
All sums in this module are finite. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit.Wick

theorem avg_add (k : T) (f g : C → ℂ) : avg k (f+g) = avg k f + avg k g := by
  funext x
  simp only [avg,Pi.add_apply]
  ring

theorem avg_scale (k : T) (r : ℂ) (f : C → ℂ) : avg k (r • f) = r • avg k f := by
  funext x
  simp only [avg,Pi.smul_apply,smul_eq_mul]
  ring

def moment : (C → ℂ) →ₗ[ℂ] ℂ where
  toFun := expect
  map_add' f g := by
    unfold expect allAvg
    rw [avg_add,avg_add,avg_add]
    simp only [radial,Pi.add_apply]
    ring
  map_smul' r f := by
    unfold expect allAvg
    rw [avg_scale,avg_scale,avg_scale]
    simp only [radial,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem moment_re_nonneg {f : C → ℂ} (h : ∀ x, 0 ≤ (f x).re) :
    0 ≤ (moment f).re := by
  have hstep (k : T) (g : C → ℂ) (hg : ∀ x, 0 ≤ (g x).re) (x : C) :
      0 ≤ (avg k g x).re := by
    simp only [avg,Complex.div_ofNat_re,Complex.add_re]
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hg _) (hg _)) (hg _)) (hg _)) (by norm_num)
  let g := allAvg f
  have hg : ∀ x, 0 ≤ (g x).re := hstep 0 _ (hstep 1 _ (hstep 2 _ h))
  change 0 ≤ (radial g).re
  norm_num [radial,Complex.add_re,Complex.mul_re]
  exact add_nonneg (add_nonneg (hg _) (add_nonneg (add_nonneg (hg _) (hg _)) (hg _)))
    (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg _) (hg _)) (hg _)))

def qform (A : Matrix T T ℂ) (x : C) := star x ⬝ᵥ (A *ᵥ x)

def terms (A B D : Matrix T T ℂ) (i j : Triple) :=
  A i.1 j.1 * B i.2.1 j.2.1 * D i.2.2 j.2.2

theorem qform_expansion (A B D : Matrix T T ℂ) :
    (fun x => qform A x * qform B x * qform D x) =
      ∑ i, ∑ j, terms A B D i j • pairMon i j := by
  funext x
  rw [show qform A x * qform B x * qform D x = qform D x * qform B x * qform A x by ring]
  simp only [qform,mulVec,dotProduct,Pi.star_apply,Complex.star_def,
    Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul,terms,pairMon,mon,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem wick_form (A B D : Matrix T T ℂ) :
    moment (fun x => qform A x * qform B x * qform D x) =
      ∑ i, ∑ j, terms A B D i j * (wickCount i j : ℂ) := by
  rw [qform_expansion]
  have hw (i j : Triple) : moment (pairMon i j) = (wickCount i j : ℂ) := wick_third _ _
  simp only [map_sum,map_smul,hw,smul_eq_mul]

#print axioms wick_form
end Qutrit.Wick

namespace Qutrit.Wick
open Matrix
open scoped ComplexConjugate

def countByTuple (i j : Triple) : ℕ :=
  let (a,b,c) := i
  (if j=(a,b,c) then 1 else 0) + (if j=(a,c,b) then 1 else 0) +
    (if j=(b,a,c) then 1 else 0) + (if j=(c,b,a) then 1 else 0) +
    (if j=(b,c,a) then 1 else 0) + (if j=(c,a,b) then 1 else 0)

set_option maxHeartbeats 2000000 in
theorem count_by_tuple : ∀ i j : Triple, wickCount i j = countByTuple i j := by
  decide +kernel

theorem collapse (A B D : Matrix T T ℂ) (i j k : T) :
    (∑ v, terms A B D (i,j,k) v * (wickCount (i,j,k) v : ℂ)) =
      A i i*B j j*D k k + A i i*B j k*D k j +
      A i j*B j i*D k k + A i k*B j j*D k i +
      A i j*B j k*D k i + A i k*B j i*D k j := by
  simp_rw [count_by_tuple]
  simp only [countByTuple,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  rfl

set_option maxHeartbeats 850000 in
theorem triple_eval (A B D : Matrix T T ℂ) :
    moment (fun x => qform A x * qform B x * qform D x) =
      A.trace*B.trace*D.trace + A.trace*(B*D).trace +
      (A*B).trace*D.trace + (A*D).trace*B.trace +
      (A*B*D).trace + (A*D*B).trace := by
  rw [wick_form]
  conv_lhs =>
    rw [Fintype.sum_prod_type]
    enter [2,i]
    rw [Fintype.sum_prod_type]
    enter [2,j,2,k]
    rw [collapse]
  simp only [Finset.sum_add_distrib]
  have h1 : A.trace*B.trace*D.trace = ∑ i, ∑ j, ∑ k, A i i*B j j*D k k := by
    rw [Matrix.trace,Matrix.trace,Matrix.trace, Finset.sum_mul,Finset.sum_mul]
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.diag_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 (X Y Z : Matrix T T ℂ) : (X*Y).trace*Z.trace =
      ∑ i, ∑ j, ∑ k, X i j*Y j i*Z k k := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have h3 (X Y Z : Matrix T T ℂ) : (X*Y*Z).trace =
      ∑ i, ∑ j, ∑ k, X i j*Y j k*Z k i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h4 : A.trace*(B*D).trace = ∑ i, ∑ j, ∑ k, A i i*B j k*D k j := by
    unfold Matrix.trace
    rw [Finset.sum_mul]
    simp only [Matrix.diag_apply,Matrix.mul_apply, Finset.mul_sum,mul_assoc]
  have h5 : (A*D).trace*B.trace = ∑ i, ∑ j, ∑ k, A i k*B j j*D k i := by
    rw [h2]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h6 : (A*D*B).trace = ∑ i, ∑ j, ∑ k, A i k*B j i*D k j := by
    rw [h3]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1,h4,h5,h6,h2,h3]

#print axioms triple_eval
end Qutrit.Wick
