import Mathlib

/-!
Finite algebra for a one-site Gaussian probe. No assumption about a mass
gap in a quantum field theory is used. The measure and its limits are
treated in the accompanying written note.
-/
namespace LocalProbe

open Finset

/-- The cutoff product rule on a directed edge with two scalar variables. -/
theorem edge (a b u v : ℝ) :
    (a*u - b*v)^2 ≤ 2*a^2*(u-v)^2 + 2*(a-b)^2*v^2 := by
  nlinarith only [sq_nonneg (a*(u-v)-(a-b)*v)]

variable {I : Type*} [Fintype I]

/-- A stable splitting gives the lower frame bound. The variables p and q
are the respective norms of each projection and its supported test vector. -/
theorem frame (p q : I → ℝ) (e K C : ℝ) (he : 0 ≤ e) (hK : 0 < K) (hC : 0 ≤ C)
    (hpair : K * e ≤ ∑ i, p i * q i)
    (hcost : (∑ i, (q i)^2) ≤ C * K * e) :
    K * e ≤ C * ∑ i, (p i)^2 := by
  have he' := mul_nonneg hK.le he
  rcases eq_or_lt_of_le he' with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  calc
    _ = (K * e)^2 := (sq _).symm
    _ ≤ (∑ i, p i * q i)^2 := pow_le_pow_left₀ he' hpair 2
    _ ≤ (∑ i, (p i)^2) * ∑ i, (q i)^2 := sum_mul_sq_le_sq_mul_sq univ p q
    _ ≤ (∑ i, (p i)^2) * (C*K*e) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by ring

/-- Exact signal propagation down an arbitrary finite line. The two inputs
have identical innovations at every level. -/
theorem delay {X : Type*} (S : X → X) (r : ℝ)
    (u v : ℕ → X → ℝ)
    (h : ∀ n x, u (n+1) x - r * u n (S x) = v (n+1) x - r * v n (S x))
    (n : ℕ) (x : X) :
    u n x - v n x = r^n * (u 0 (S^[n] x) - v 0 (S^[n] x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have t := congrArg (fun z : ℝ => r*z) (ih (S x))
    nlinarith only [h n x, t]

/-- Stability from the geometric attenuation, with no dependence on length. -/
theorem chain (D : ℝ) (hD : 0 < D) (u v a : ℝ)
    (h : u ≤ a + D / (D+1) * v) (hv : v ≤ u) :
    u ≤ (D+1) * a := by
  have ht := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ D / (D+1))
  have hu : u - a ≤ D * u / (D+1) := by
    rw [← div_mul_eq_mul_div]
    linarith
  have h1 := (le_div_iff₀ (by positivity : 0 < D+1)).1 hu
  nlinarith

/-- Exact preservation of any cyclic bilinear correlation, with the same
filter on both inputs. -/
theorem gram {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (a f : G → ℝ)
    (ha : ∀ k, (∑ i, a i * a (k+i)) = if k = 0 then 1 else 0) :
    (∑ i, ∑ j, a i * a j * f (j-i)) = f 0 := by
  calc
    _ = ∑ i, ∑ k, a i * a (k+i) * f k := by
      apply sum_congr rfl
      intro i _
      have e := Equiv.sum_comp (Equiv.addRight i) (fun j => a i * a j * f (j-i))
      simpa using e.symm
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, ha]
      simp

#print axioms edge
#print axioms frame
#print axioms delay
#print axioms chain
#print axioms gram

end LocalProbe
