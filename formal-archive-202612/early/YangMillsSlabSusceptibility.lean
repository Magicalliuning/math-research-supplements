import Mathlib
namespace YangMillsSlabSusceptibility
open Finset
open scoped BigOperators
noncomputable section

/-- If a current pairs with S f at most by C times the squared
Dirichlet seminorm of f, testing with a finite resolvent sum yields a
uniform susceptibility. This is the spectral calculation for the
one-sided physical staple source. -/
def tail (N : ℕ) (s : ℝ) := ∑ j ∈ range N, s^(2*j+1)
def response (N : ℕ) (s : ℝ) := ∑ j ∈ range N, s^(2*j+2)

theorem shift (N : ℕ) (s : ℝ) : s*tail N s = response N s := by
  unfold tail response
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem telescope (N : ℕ) (s : ℝ) :
    (1-s^2)*tail N s = s*(1-s^(2*N)) := by
  induction N with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail,Finset.sum_range_succ, mul_add]
    change (1-s^2)*tail n s+(1-s^2)*s^(2*n+1)=_
    rw [ih,Nat.mul_succ,pow_add,pow_succ]
    ring

theorem energy_budget (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1-s^2)*(tail N s)^2 ≤ response N s := by
  have pos : 0 ≤ tail N s := Finset.sum_nonneg fun _ _ => pow_nonneg hs _
  rw [pow_two (tail N s), ←mul_assoc,telescope,←shift]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs (by linarith [pow_nonneg hs (2*N)])) pos

theorem response_cap {x C v : ℝ} (hn : 0 ≤ x) (hc : 0 ≤ C)
    (test : x^2 ≤ C*v) (budget : v ≤ x) : x ≤ C := by
  rcases hn.eq_or_lt with h|h
  · linarith
  · have bound := test.trans (mul_le_mul_of_nonneg_left budget hc)
    by_contra! gt
    nlinarith [mul_pos h (sub_pos.mpr gt)]

end
end YangMillsSlabSusceptibility
