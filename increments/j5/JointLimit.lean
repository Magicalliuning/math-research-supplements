import SchmidtBound
import MomentLimit

/-! A numerical pair of ordered lists strictly passes all listed single-list
tests and the joint cubic inequality, but cannot be related by partial
transposition in ANY pair of unitary frames. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Qutrit.Cubic
open Qutrit.Wick Qutrit.Schmidt

theorem listed_pair (s : Tri → ℝ) (ht : ∑ i, s i^2 = 1) :
    (∑ i, first i * eigValues s i) ≤ 971/1000 ∧
      (∑ i, first i * (eigValues s ∘ midSwap) i) ≤ 971/1000 := by
  rw [Fin.sum_univ_three] at ht
  have he := product_bound (s 0) (s 1) (s 2) ht
  have honce : (∑ i, first i * eigValues s i) ≤ 971/1000 := by
    norm_num [Fin.sum_univ_succ,first,eigValues]
    linarith! only [he]
  have hid (i : Fin 9) : first (midSwap i) = first i := by
    by_cases hi : i = 5
    · subst i; rw [midSwap,Equiv.swap_apply_left]; rfl
    by_cases hj : i = 6
    · subst i; rw [midSwap,Equiv.swap_apply_right]; rfl
    rw [midSwap, Equiv.swap_apply_of_ne_of_ne hi hj]
  refine ⟨honce,?_⟩
  have hh := Equiv.sum_comp midSwap (fun i => first i * eigValues s i)
  simp only [hid] at hh
  exact hh.trans_le honce

theorem no_joint (U V : Frame) (hu : Unitary U) (hv : Unitary V) :
    revA (orbit V first) ≠ orbit U second := by
  intro he
  obtain ⟨s,hs,hn,ht,hp⟩ := partial_top hv first_laws.1 hu he 8
  have h : second 8 ≤ 971 / 1000 := by
    rcases sorted_coeff hs hn with h|h
    · rw [h] at hp; exact hp.trans (listed_pair s ht).1
    · rw [h] at hp; exact hp.trans (listed_pair s ht).2
  norm_num [second] at h

#print axioms no_joint
end Qutrit.Cubic
