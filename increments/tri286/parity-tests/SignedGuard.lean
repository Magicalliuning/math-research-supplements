import Signed
import Injection

namespace Tri286.ParityCounts
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R2_H1_R2
open scoped Classical

def crossing (r : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ t ∈ range n, (-1:ℤ)^t * (
    (if t < r t then (1:ℤ) else 0) -
    (if ∃ i < t, i < r i ∧ 2*r i=t+i then (1:ℤ) else 0))

def rows (r : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ t ∈ range n, (-1:ℤ)^t *
    (if ∃ i < t, i < r i ∧ r i=t then (1:ℤ) else 0)

lemma weighted (r : ℕ → ℕ) (w : ℤ) (n : ℕ) :
    crossing r n - w*rows r n =
      ∑ t ∈ range n, (-1:ℤ)^t * (
        (if t < r t then (1:ℤ) else 0) -
        (if ∃ i < t, i < r i ∧ 2*r i=t+i then (1:ℤ) else 0) -
        w*(if ∃ i < t, i < r i ∧ r i=t then (1:ℤ) else 0)) := by
  rw [crossing,rows,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- One finite prefix tests a whole interval of signed columns. The
certificate guarantees existence, without specifying a hit deadline. -/
theorem interval_certificate {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (n L R : ℕ)
    (h : 3*(v:ℤ) + max (9*(L:ℤ)) (15*(R:ℤ)) <
      |rows r n| - |crossing r n| + 2) (c : ℤ) (lo : -(L:ℤ) ≤ c) (hi : c ≤ R) :
    ∃ j : ℕ, |c| ≤ j ∧ V j c=v := by
  apply finite_certificate hr c n
  rw [← weighted]
  have e := abs_sub_abs_le_abs_sub ((-1:ℤ)^c.natAbs * rows r n) (crossing r n)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_sub_comm] at e
  have z : 9*(c.natAbs:ℤ)+6*c.toNat ≤ max (9*(L:ℤ)) (15*(R:ℤ)) := by omega
  linarith

def rowSurplus : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t=w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) →
  ∀ B : ℤ, ∃ n : ℕ, B < |rows r n| - |crossing r n|

theorem surplus_signs (h : rowSurplus) : H1 ∧ H2 := by
  constructor
  · intro v hv ih r hr B
    obtain ⟨n,hn⟩ := h v hv ih r hr B
    refine ⟨n,?_⟩
    have w := weighted r 1 n
    simp only [one_mul] at w
    rw [← w,abs_sub_comm]
    exact hn.trans_le (abs_sub_abs_le_abs_sub _ _)
  intro v hv ih r hr B
  obtain ⟨n,hn⟩ := h v hv ih r hr B
  refine ⟨n,?_⟩
  have w := weighted r (-1) n
  simp only [neg_one_mul,sub_neg_eq_add] at w
  rw [← w]
  have e := abs_sub_abs_le_abs_sub (rows r n) (-crossing r n)
  rw [abs_neg,sub_neg_eq_add,add_comm] at e
  exact hn.trans_le e

theorem permutation (h₁ : H1) (h₂ : H2) : type_of% @OMA.S_oeis_a286297.main :=
  OMA.R_oeis_a286297_R1.main OMA.solution (surjectivity h₁ h₂)

theorem permutation_from_surplus (h : rowSurplus) : type_of% @OMA.S_oeis_a286297.main :=
  permutation (surplus_signs h).1 (surplus_signs h).2

example : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R2.H1 := OMA.R_oeis_a286297_R1_H2_R2_H1_R2.main
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H1_R2.omission_bound
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H1_R2.prefix_identity
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H1_R2.finite_certificate
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H1_R2.both_signs
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H1_R2.surjectivity
#print axioms OMA.R_oeis_a286297_R1_H2_R2_H1_R2.main
#print axioms Tri286.ParityCounts.weighted
#print axioms Tri286.ParityCounts.interval_certificate
#print axioms Tri286.ParityCounts.surplus_signs
#print axioms Tri286.ParityCounts.permutation
#print axioms Tri286.ParityCounts.permutation_from_surplus
end Tri286.ParityCounts
