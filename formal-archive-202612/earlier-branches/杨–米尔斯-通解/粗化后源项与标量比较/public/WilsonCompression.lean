import Mathlib

/-!
Finite parts of the compression estimates. The harmonic analysis on Lie
groups and the limits of the Wilson integrals are separate written arguments.
-/
namespace WilsonCompression

open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Absorption of the centered score inequality for a Casimir eigenvalue. -/
theorem scorePrice (lam B x : ℝ) (hl : 0 < lam) (hb : 0 ≤ B)
    (h : (lam*x)^2 ≤ B * (lam*(1-x^2))) :
    x^2 ≤ B / (B+lam) := by
  apply (le_div_iff₀ (by positivity : 0 < B+lam)).2
  apply le_of_mul_le_mul_left _ hl
  nlinarith

/-- The block of s factors needed for summability can be split off
without a dimension-dependent prefactor in the tail. -/
theorem splitPrice (a b : ℝ) (ha : 0 < a) (hb : b ≤ a)
    (hn : 1 ≤ b) (k m : ℕ) :
    1 / a^(k+m) ≤ (1 / a^k) * (1 / b^m) := by
  rw [pow_add, div_mul_div_comm, one_mul]
  have hp : 0 < b := by linarith
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb m) (by positivity))

/-- Exact four-corner factorization for a real separated test. -/
theorem corner (X K : I → J → ℝ) (A B : I → ℝ) :
    (∑ c, ∑ d, ∑ a, ∑ b, (X a c * (A a * K a d)) * (K b c * (B b * K b d))) =
    ∑ c, ∑ d, (∑ a, X a c * (A a * K a d)) * ∑ b, K b c * (B b * K b d) := by
  simp only [Finset.sum_mul_sum]

variable {R : Type*} [Fintype R]

/-- No factor depending on the number of terms in a finite Schmidt expansion.
The separate hypotheses are an operator bound on the first side and a
Hilbert-Schmidt bound on the second. -/
theorem rankFree (P Q : R → I → ℝ) (s : R → ℝ) (A B : ℝ)
    (hp : ∀ r, ∑ i, (P r i)^2 ≤ A) (hq : (∑ r, ∑ i, (Q r i)^2) ≤ B)
    (ha : 0 ≤ A) :
    (∑ r, ∑ i, (s r * P r i) * Q r i)^2 ≤
    ((∑ r, (s r)^2)*A) * B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (R × I))
    (fun x => s x.1 * P x.1 x.2) (fun x => Q x.1 x.2)
  simp only [Fintype.sum_prod_type] at h
  apply h.trans
  have h1 : (∑ r, ∑ i, (s r * P r i)^2) ≤ (∑ r, (s r)^2)*A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r _
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hp r) (sq_nonneg _)
  exact mul_le_mul h1 hq (by positivity) (by positivity)

/-- Finite orthonormal estimate for the centered density on one wing. -/
theorem densityBudget [DecidableEq R] (b : R → I → ℝ) (e : I → ℝ)
    (orth : ∀ r s, (∑ i, b r i * b s i) = if r = s then (1 : ℝ) else 0) :
    (∑ r, (∑ i, b r i * e i)^2) ≤ ∑ i, (e i)^2 := by
  let p : R → ℝ := fun r => ∑ i, b r i * e i
  let v : I → ℝ := fun i => ∑ r, p r * b r i
  have h1 : ∑ i, v i * e i = ∑ r, (p r)^2 := by
    simp only [v, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum]
    exact (sq (p r)).symm
  have hh (s : R) : (∑ i, b s i * v i) = p s := by
    simp only [v, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, p r * ∑ i, b s i * b r i := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = p s := by simp [orth]
  have h2 : ∑ i, v i * v i = ∑ r, (p r)^2 := by
    calc
      _ = ∑ i, ∑ r, p r * (b r i * v i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [v, Finset.sum_mul, mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hh, sq]
  have h3 : (∑ i, (v i * v i - 2*(v i*e i) + (e i)^2)) ≥ 0 := by
    apply Finset.sum_nonneg
    intro i _
    nlinarith [sq_nonneg (v i - e i)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2] at h3
  change (∑ r, (p r)^2) ≤ _
  linarith

/-- If Y is retained, the lost variance of a filtered amplitude is the
expected conditional variance. This is the finite orthogonal splitting. -/
theorem residual (f g : I → ℝ) (orth : ∑ i, (f i-g i)*g i = 0) :
    (∑ i, (f i)^2) = (∑ i, (f i-g i)^2) + ∑ i, (g i)^2 := by
  calc
    _ = ∑ i, ((f i-g i)^2 + (g i)^2 + 2*((f i-g i)*g i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, orth, mul_zero, add_zero]

/-- The row law for a quadratic test can depend on the insertion. -/
theorem rowBudget (P : I → I → ℝ) (A : I → ℝ)
    (symm : ∀ i j, P i j = P j i) :
    (∑ i, ∑ j, A i * A j * (P i j)^2) ≤
      ∑ i, (A i)^2 * ∑ j, (P i j)^2 := by
  have h (i j : I) : A i * A j * (P i j)^2 ≤
      (A i)^2 * (P i j)^2 / 2 + (A j)^2 * (P j i)^2 / 2 := by
    rw [symm j i]
    nlinarith [sq_nonneg ((A i - A j) * P i j)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f := fun i j => (A j)^2 * (P j i)^2 / 2)] at hh
  simp only [← Finset.sum_div, ← Finset.mul_sum] at hh
  linarith

end WilsonCompression

#print axioms WilsonCompression.scorePrice
#print axioms WilsonCompression.splitPrice
#print axioms WilsonCompression.corner
#print axioms WilsonCompression.rankFree
#print axioms WilsonCompression.densityBudget
#print axioms WilsonCompression.residual
#print axioms WilsonCompression.rowBudget
