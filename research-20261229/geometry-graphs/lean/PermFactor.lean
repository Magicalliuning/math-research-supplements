import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact determinant factorization for an arbitrary number of columns
and the full permutation alphabet. The tables may have negative weights. -/
namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore
open Finset Equiv Matrix

variable {α : Type} [Fintype α] [DecidableEq α] {h : ℕ}

def orientation (σ : Perm α) : ℤ := (Perm.sign σ : ℤ)

def signature (w : Fin h → Perm α) : ℤ := ∏ j, orientation (w j)

lemma two_values (w : Fin h → Perm α) : signature w = 1 ∨ signature w = -1 := by
  have hu := Int.units_eq_one_or (∏ j, Perm.sign (w j))
  have he : signature w = (↑(∏ j, Perm.sign (w j)) : ℤ) := by
    simp [signature,orientation]
  rcases hu with hl | hl <;> simp [he,hl]

def entry (M : Matrix α α ℤ) (σ : Perm α) : ℤ := ∏ i, M i (σ i)

lemma single (M : Matrix α α ℤ) :
    ∑ σ : Perm α, orientation σ * entry M σ = M.det := by
  rw [Matrix.det_apply']
  simp only [orientation,entry,Units.smul_def,zsmul_eq_mul]

lemma front {β : Type} [Fintype β] (j : ℕ)
    (f : (Fin (j+1) → β) → ℤ) :
    ∑ w, f w = ∑ b : β, ∑ u : Fin j → β, f (Fin.cons b u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) => β)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

theorem expand (M : Fin h → Matrix α α ℤ) :
    ∑ w : Fin h → Perm α, signature w * (∏ j, entry (M j) (w j)) =
      ∏ j, (M j).det := by
  induction h with
  | zero => simp [signature]
  | succ h ih =>
    rw [front,Fin.prod_univ_succ]
    have hn (b : Perm α) (w : Fin h → Perm α) :
        signature (Fin.cons b w) * (∏ i, entry (M i) (Fin.cons b w i)) =
        orientation b * entry (M 0) b *
          (signature w * ∏ i, entry (M i.succ) (w i)) := by
      simp only [signature,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      ring
    simp only [hn,← mul_sum,ih (fun i => M i.succ),←sum_mul,single]

lemma vanishes (M : Matrix α α ℤ) (i j : α) (hne : i ≠ j)
    (hs : ∀ k, M i k = M j k) : M.det = 0 :=
  Matrix.det_zero_of_row_eq hne (funext hs)

lemma zero_signature [Nontrivial α] (hh : 0 < h) :
    ∑ w : Fin h → Perm α, signature w = 0 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne α
  let M : Matrix α α ℤ := fun _ _ => 1
  have hm : M.det = 0 := vanishes M i j hij (fun _ => rfl)
  have he (σ : Perm α) : entry M σ = 1 := by simp [entry,M]
  have h0 := expand (h := h) (fun _ => M)
  simpa [he,hm,hh.ne'] using h0

/-- A and B include the integer clearing factor 2^(k*(h-1)) if each
matrix entry is doubled. No division is needed. -/
theorem difference [Nontrivial α] {ι : Type*} (s : Finset ι) (hh : 0 < h)
    (A B : ℤ) (weight : ι → ℤ) (M : ι → Fin h → Matrix α α ℤ)
    (hw : ∀ w : Fin h → Perm α,
      ∑ p ∈ s, weight p * ∏ j, entry (M p j) (w j) =
       if signature w = 1 then A else B) :
    (Fintype.card (Perm α) : ℤ)^h * (A-B) =
      2 * ∑ p ∈ s, weight p * ∏ j, (M p j).det := by
  let g := fun w : Fin h → Perm α => if signature w = 1 then A else B
  have ht (w : Fin h → Perm α) :
      2 * (signature w * g w) = (A+B) * signature w + (A-B) := by
    rcases two_values w with h | h <;> simp [g,h] <;> ring
  have hs : 2 * (∑ w, signature w * g w) = (Fintype.card (Perm α) : ℤ)^h * (A-B) := by
    rw [mul_sum]
    simp only [ht,sum_add_distrib,←mul_sum,zero_signature hh,mul_zero,zero_add,
      sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  rw [← hs]
  congr 1
  unfold g
  simp only [← hw,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← expand (M p),mul_sum]
  refine sum_congr rfl fun w _ => ?_
  ring

#print axioms expand
#print axioms difference
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
