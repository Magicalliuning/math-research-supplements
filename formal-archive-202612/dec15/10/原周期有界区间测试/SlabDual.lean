import Mathlib

/- Bounded central slabs. Local arithmetic only. -/
namespace SlabDual
open Finset

theorem integer_padding (H t j : ℕ) (hj : 0 < j) (h : j*t ≤ H) :
    let p := (H-j*t)/(2*j)
    j*(t+2*p) ≤ H ∧ H-j*(t+2*p) < 2*j := by
  let p := (H-j*t)/(2*j)
  have h1 : 2*j*p ≤ H-j*t := Nat.mul_div_le _ _
  have h2 : H-j*t < 2*j*p + 2*j := by
    have h3 := Nat.mod_add_div (H-j*t) (2*j)
    have h4 := Nat.mod_lt (H-j*t) (show 0 < 2*j by omega)
    unfold p
    omega
  have h5 : j*(t+2*p) = j*t+2*j*p := by ring
  change j*(t+2*p) ≤ H ∧ H-j*(t+2*p) < 2*j
  omega

theorem terminal_lengths (H q j R b w : ℤ) (h : j*q + R = H) :
    2*(j*q + R) = 2*H ∧
    2*H-j*q-2*b-2*w = H-2*w-(2*b-R) ∧
    2*(2*b-R) + 2*(H-2*w-(2*b-R)) + 4*w = 2*H := by
  constructor
  · linarith
  constructor <;> linarith

theorem split_power (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) (n : ℕ) :
    v^n*u ≤ v^n*v + u^(n+1) := by
  rcases le_total u v with h|h
  · exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ v^n)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le h n) hu).trans
      (le_add_of_nonneg_left (by positivity))

theorem moment_tail {ι : Type*} (s : Finset ι) (r m : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (v : ℝ) (hv : 0 < v) (n : ℕ) :
    v^n * (∑ i ∈ s, m i * r i) ≤
      v^n * v * (∑ i ∈ s, m i) + ∑ i ∈ s, m i * (r i)^(n+1) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith only [mul_le_mul_of_nonneg_left (split_power (r i) v (hr i hi) hv n) (hm i hi)]

theorem dense_lower (l x y c : ℝ) (hx : 0 ≤ c*x) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (h : c*x ≤ l+y) :
    c^2*x^2/2-y^2 ≤ l^2 := by
  nlinarith [sq_le_sq' (by linarith : -(l+y) ≤ c*x) h, sq_nonneg (l-y)]

end SlabDual
#print axioms SlabDual.integer_padding
#print axioms SlabDual.terminal_lengths
#print axioms SlabDual.split_power
#print axioms SlabDual.moment_tail
#print axioms SlabDual.dense_lower
