import PartialRay
import CubicWitness

/-! An eigenvalue comparison for the actual partial transpose. The inputs
are kept in the same complex basis, including degenerate Schmidt triples. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit.Schmidt
open Qutrit.Wick

theorem pt_adjoint (X Y : Big) :
    pairing (revA X) Y = pairing X (revA Y) := by
  change ((revA X)*Y).trace.re = (X*revA Y).trace.re
  rw [trace_two,trace_two,Finset.sum_comm]
  simp only [sub_revA]

theorem orbit_negative (U : Frame) (s : Spec) :
    orbit U (-s) = -orbit U s := by
  have h := orbit_scale U (-1) s
  simpa using h

theorem pairing_switch (X Y : Op) : pairing X Y = pairing Y X := by
  change (X*Y).trace.re = (Y*X).trace.re
  rw [trace_mul_comm]

theorem upper_rearrange {V : Frame} {w : Spec} (hv : Unitary V) (hw : Monotone w)
    {U : Frame} (hu : Unitary U) (s : Spec) :
    pairing (orbit V w) (orbit U s) ≤ ∑ i, w i * (s ∘ Tuple.sort s) i := by
  have he : Antitone (-(s ∘ Tuple.sort s)) := (Tuple.monotone_sort s).neg
  have hs : orbit (U.submatrix id (Tuple.sort s)) (s ∘ Tuple.sort s) = orbit U s := by
    rw [expansion,expansion]
    exact Equiv.sum_comp (Tuple.sort s) fun i => s i • outer (U.col i)
  have h := spectral_lower hv (hu.reorder (Tuple.sort s)) he hw
  rw [orbit_negative,hs,map_neg] at h
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] at h
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem partial_top {V : Frame} {w : Spec} (hv : Unitary V) (hw : Monotone w)
    {U : Frame} {z : Spec} (hu : Unitary U) (hz : revA (orbit V w) = orbit U z)
    (k : Fin 9) :
    ∃ s : Tri → ℝ, Antitone s ∧ (∀ i, 0 ≤ s i) ∧ (∑ i, s i^2) = 1 ∧
      z k ≤ ∑ i, w i * (eigValues s ∘ Tuple.sort (eigValues s)) i := by
  have h1 : star (U.col k) ⬝ᵥ U.col k = 1 := by
    change overlap (U.col k) (U.col k) = _
    rw [overlap_matrix,hu.1,one_apply_eq]
  obtain ⟨a,b,s,ha,hb,hs,hn,ht,he⟩ := decomposition _ h1
  have hp : pairing (orbit U z) (outer (U.col k)) = z k :=
    congrFun (exact_prices hu z) k
  refine ⟨s,hs,hn,ht,?_⟩
  rw [← hp,← hz,pt_adjoint,pt_spectral he]
  exact upper_rearrange hv hw (eig_iso ha hb) _

def midSwap : Equiv.Perm (Fin 9) := Equiv.swap 5 6

theorem sorted_coeff {s : Tri → ℝ} (hs : Antitone s) (hn : ∀ i, 0 ≤ s i) :
    eigValues s ∘ Tuple.sort (eigValues s) = eigValues s ∨
    eigValues s ∘ Tuple.sort (eigValues s) = eigValues s ∘ midSwap := by
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h01 := hs (show (0 : Tri) ≤ 1 by decide)
  have h12 := hs (show (1 : Tri) ≤ 2 by decide)
  have hA := mul_le_mul_of_nonneg_left h12 h0
  have hB := mul_le_mul_of_nonneg_right h01 h2
  have hC := mul_le_mul_of_nonneg_left h12 h1
  have hD := mul_le_mul_of_nonneg_right h01 h1
  have hE := mul_le_mul_of_nonneg_right h12 h2
  have hF := mul_le_mul_of_nonneg_left h01 h0
  have hG := mul_nonneg h1 h2
  rcases le_total (s 0*s 2) (s 1^2) with h|h
  · left
    have ho : Monotone (eigValues s) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · change -(s 0)*s 1 ≤ -(s 0)*s 2; linarith [sq_nonneg (s 2)]
      · change -(s 0)*s 2 ≤ -(s 1)*s 2; linarith [sq_nonneg (s 2)]
      · change -(s 1)*s 2 ≤ s 2^2; linarith [sq_nonneg (s 2)]
      · change s 2^2 ≤ s 1*s 2; linarith [sq_nonneg (s 2)]
      · change s 1*s 2 ≤ s 0*s 2; linarith [sq_nonneg (s 2)]
      · change s 0*s 2 ≤ s 1^2; linarith [sq_nonneg (s 2)]
      · change s 1^2 ≤ s 0*s 1; linarith [sq_nonneg (s 2)]
      · change s 0*s 1 ≤ s 0^2; linarith [sq_nonneg (s 2)]
    rw [Tuple.sort_eq_refl_iff_monotone.mpr ho]; rfl
  · right
    symm
    apply Tuple.comp_sort_eq_comp_iff_monotone.mpr
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change -(s 0)*s 1 ≤ -(s 0)*s 2; linarith [sq_nonneg (s 2)]
    · change -(s 0)*s 2 ≤ -(s 1)*s 2; linarith [sq_nonneg (s 2)]
    · change -(s 1)*s 2 ≤ s 2^2; linarith [sq_nonneg (s 2)]
    · change s 2^2 ≤ s 1*s 2; linarith [sq_nonneg (s 2)]
    · change s 1*s 2 ≤ s 1^2; linarith [sq_nonneg (s 2)]
    · change s 1^2 ≤ s 0*s 2; linarith [sq_nonneg (s 2)]
    · change s 0*s 2 ≤ s 0*s 1; linarith [sq_nonneg (s 2)]
    · change s 0*s 1 ≤ s 0^2; linarith [sq_nonneg (s 2)]

#print axioms partial_top
#print axioms sorted_coeff
end Qutrit.Schmidt
