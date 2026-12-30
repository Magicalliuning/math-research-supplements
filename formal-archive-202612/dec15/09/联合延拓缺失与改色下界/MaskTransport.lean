import Mathlib.Tactic

namespace Erdos564MaskTransport
open Finset

/-- Backwards loss at one square transition, expressed in units of the
    output vertex exponent. -/
theorem deficit (a : ℕ → ℝ) (δ : ℝ)
    (h₀ : a 0 = δ/2) (step : ∀ i, a (i+1) = 2*a i - δ/10) (n : ℕ) :
    a n = δ/10 + 2^n*(2*δ/5) := by
  induction n with
  | zero => rw [h₀]; ring
  | succ n ih => rw [step, ih]; ring

theorem empty_start (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hg : 5 ≤ (2:ℝ)^n*δ) :
    2 < δ/10 + (2:ℝ)^n*(2*δ/5) := by
  linarith

/-- A maximal disjoint family intersects every test. -/
theorem packing {X I : Type*} [DecidableEq X] (A : Finset I)
    (test : I → Finset X) (k M : ℕ)
    (small : ∀ i ∈ A, (test i).card ≤ k)
    (miss : ∀ D : Finset X, D.card ≤ M → ∃ i, Disjoint D (test i))
    (maximal : ∀ i, ∃ j ∈ A, ¬ Disjoint (test j) (test i)) :
    M < A.card*k := by
  by_contra! he
  have h : (A.biUnion test).card ≤ M := calc
    _ ≤ ∑ i ∈ A, (test i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A, k := sum_le_sum small
    _ = A.card*k := by simp
    _ ≤ M := he
  obtain ⟨i,hi⟩ := miss _ h
  obtain ⟨j,hj,hji⟩ := maximal i
  exact hji (hi.mono_left (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩))

/-- A bound for simultaneous collisions of each subfamily controls the
    full second moment without independence among the assigned slots.
    Use indicators f and u = inverse success probability minus one. -/
theorem collision_bound {I X : Type*} (s : Finset I) (Ω : Finset X)
    (p : X → ℝ) (f : X → I → ℝ) (d u : ℝ) (hu : 0 ≤ u)
    (joint : ∀ A ∈ s.powerset,
      (∑ x ∈ Ω, p x * ∏ i ∈ A, f x i) ≤ d^A.card) :
    (∑ x ∈ Ω, p x * ∏ i ∈ s, (1 + u * f x i)) ≤ (1 + u*d)^s.card := by
  simp only [prod_one_add, mul_sum]
  rw [sum_comm, ← prod_const (s := s) (1 + u*d), prod_one_add]
  apply sum_le_sum
  intro A hA
  calc
    _ = u^A.card * (∑ x ∈ Ω, p x * ∏ i ∈ A, f x i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [prod_mul_distrib, prod_const]
      ring
    _ ≤ u^A.card * d^A.card := mul_le_mul_of_nonneg_left (joint A hA) (pow_nonneg hu _)
    _ = ∏ _i ∈ A, u*d := by rw [prod_const, mul_pow]

#print axioms deficit
#print axioms empty_start
#print axioms packing
#print axioms collision_bound
end Erdos564MaskTransport
