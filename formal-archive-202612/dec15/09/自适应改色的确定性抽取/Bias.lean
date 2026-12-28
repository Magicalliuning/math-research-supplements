import Mathlib.Tactic
namespace Erdos564Bias
open Finset

/-- One conditional comparison, both outcomes. The positive part of the
cost is only needed for the second outcome. -/
theorem one_step (p q : ℝ) (hp : p < 1) (hq : q ≤ 1) :
    q ≤ max q p ∧
    1-q ≤ (1-max q p) * max 1 ((1-q)/(1-p)) := by
  refine ⟨le_max_left _ _, ?_⟩
  rcases le_total q p with h|h
  · rw [max_eq_right h]
    have hm := mul_le_mul_of_nonneg_left
      (le_max_right (1 : ℝ) ((1-q)/(1-p))) (sub_nonneg.mpr hp.le)
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hp.ne')] at hm
    exact hm
  · rw [max_eq_left h]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (le_max_left (1 : ℝ) ((1-q)/(1-p))) (sub_nonneg.mpr hq)

theorem reweight {I : Type*} (S : Finset I) (P Q d : I → ℝ)
    (bound : ∀ i ∈ S, P i ≤ Q i * Real.exp (d i)) :
    ∑ i ∈ S, P i * Real.exp (-d i) ≤ ∑ i ∈ S, Q i := by
  apply sum_le_sum
  intro i hi
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (bound i hi)

/-- Every m-set has selected one witness. Choices that yield the same
witness may simply be listed multiple times. -/
theorem packing {I E : Type*} (S : Finset I) (usesFace : I → E → Prop)
    [∀ i e, Decidable (usesFace i e)]
    (D : ℕ) (hd : 0 < D)
    (load : ∀ e, (S.filter (fun i => usesFace i e)).card ≤ D) (e : E) :
    (∑ _i ∈ S.filter (fun i => usesFace i e), (1 : ℝ)/D) ≤ 1 := by
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  apply (div_le_one (by exact_mod_cast hd : (0 : ℝ) < D)).mpr
  exact_mod_cast load e

/-- An inclusion-maximal packing blocks all further candidates. -/
theorem maximal_hits {I E : Type*} [DecidableEq I] [DecidableEq E]
    (A S : Finset I) (edges : I → Finset E)
    (nonempty : ∀ i ∈ A, (edges i).Nonempty)
    (maximal : ∀ i ∈ A, i ∉ S → ∃ j ∈ S, ¬ Disjoint (edges i) (edges j))
    (i : I) (hi : i ∈ A) : ∃ e ∈ edges i, e ∈ S.biUnion edges := by
  by_cases h : i ∈ S
  · obtain ⟨e,he⟩ := nonempty i hi
    exact ⟨e,he,mem_biUnion.mpr ⟨i,h,he⟩⟩
  · obtain ⟨j,hj,nd⟩ := maximal i hi h
    obtain ⟨e,ei,ej⟩ := not_disjoint_iff.mp nd
    exact ⟨e,ei,mem_biUnion.mpr ⟨j,hj,ej⟩⟩

theorem subsample (n E t : ℝ) (ht : 0 ≤ t) (h : 3*E*t^2 ≤ n) :
    (2/3)*n*t ≤ n*t-E*t^3 := by
  nlinarith [mul_le_mul_of_nonneg_right h ht]

theorem cross_size (k rows : ℕ) (hk : 12 ≤ k) (hr : 2*rows < k) :
    rows + (k+2)/3 + 1 < k := by omega

/-- With three repeating rows, each would have the same comparison
against the other two. No three-vertex tournament does this. -/
theorem tournament (ab ac bc : Bool) :
    ¬ (ab = ac ∧ (!ab) = bc ∧ (!ac) = (!bc)) := by
  cases ab <;> cases ac <;> cases bc <;> decide
#print axioms one_step
#print axioms reweight
#print axioms packing
#print axioms maximal_hits
#print axioms subsample
#print axioms cross_size
#print axioms tournament
end Erdos564Bias
