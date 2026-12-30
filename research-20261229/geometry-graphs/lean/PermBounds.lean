import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic deficit for a column-separating partition, and the
finite geometric majorant needed after the leading block sum. -/
namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore
open Finset

/-- Head sizes lie between c and h. Tail sizes are between 0 and c.
The head is short of capacity by exactly the tail mass. -/
theorem deficit {ι : Type*} (head tail : Finset ι) (s : ι → ℤ) (h c : ℤ)
    (hh : ∀ i ∈ head, c ≤ s i ∧ s i ≤ h)
    (ht : ∀ i ∈ tail, 0 ≤ s i ∧ s i ≤ c)
    (hv : (∑ i ∈ head, (h-s i)) = ∑ j ∈ tail, s j) :
    h * (∑ j ∈ tail, s j) ≤ (head.card:ℤ) * h^2 -
        ((∑ i ∈ head, s i^2) + ∑ j ∈ tail, s j^2) := by
  have hx : c * (∑ i ∈ head, (h-s i)) ≤ ∑ i ∈ head, s i*(h-s i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hh i hi).1 (sub_nonneg.mpr (hh i hi).2)
  have hy : (h-c) * (∑ j ∈ tail, s j) ≤ ∑ j ∈ tail, s j*(h-s j) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (ht j hj).2 _) (ht j hj).1
  rw [hv] at hx
  simp only [mul_sub,sum_sub_distrib,sum_const,←sum_mul,←sq,nsmul_eq_mul] at hx hy hv
  have he := congrArg (fun t => h*t) hv
  linarith

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

lemma geometric (x : R) (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    ∑ i ∈ range n, x^(i+1) ≤ x/(1-x) := by
  have hh (j : ℕ) : (1-x)*(∑ i ∈ range j, x^(i+1)) = x-x^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ _ (j+1)]
      ring
  rw [le_div_iff₀ (sub_pos.mpr hx'),mul_comm,hh]
  exact sub_le_self _ (pow_nonneg hx _)

theorem sign_preserved (n : ℕ) (x a d : R) (terms : ℕ → R)
    (hx : 0 ≤ x) (hx' : x < 1) (ha : 0 ≤ a) (hd : 0 < d)
    (hw : ∀ i ∈ range n, |terms i| ≤ a*x^(i+1))
    (he : a*x < d*(1-x)) : 0 < d+∑ i ∈ range n, terms i := by
  have h0 : |∑ i ∈ range n, terms i| ≤ a * (x/(1-x)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hw).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric x hx hx' n) ha
  have h1 : a*(x/(1-x)) < d := by
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (sub_pos.mpr hx')).mpr he
  linarith [(abs_le.mp h0).1]

end
#print axioms deficit
#print axioms sign_preserved
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
