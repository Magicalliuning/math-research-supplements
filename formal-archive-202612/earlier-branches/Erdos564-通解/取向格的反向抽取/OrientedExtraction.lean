import Mathlib.Tactic

namespace OrientedExtraction
open Finset

/-- A maximum and a runner-up in an arbitrary tournament.
a is the largest indegree, b the second, and the hypothesis bounds
the sum of indegrees by a+(q-1)*b. -/
theorem runnerUp (q a b : ℕ) (hq : 2 ≤ q) (ha : a ≤ q-1)
    (hs : q*(q-1) ≤ 2*(a+(q-1)*b)) : (q-1)/2 ≤ b := by
  by_contra hn
  have h : 2*(b+1) ≤ q-1 := by omega
  have p : (q-1)* (2*(b+1)) ≤ (q-1)*(q-1) := Nat.mul_le_mul_left _ h
  have lt : (q-1)*(q-1) < q*(q-1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  nlinarith

/-- Cells sharing a specified binary signature can be kept whole. -/
theorem fibre {ι β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (s : Finset ι) (f : ι → β) :
    ∃ b : β, s.card ≤ Fintype.card β * (s.filter (fun x => f x = b)).card := by
  by_contra! h
  have ht := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset β))
    univ_nonempty (fun b _ => h b)
  rw [← Finset.mul_sum, sum_const, smul_eq_mul, card_univ] at ht
  have he : (∑ b : β, (s.filter fun x => f x = b).card) = s.card := by
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    simp
  rw [he] at ht
  exact lt_irrefl _ ht

abbrev Bit := ZMod 2

/-- For an in-neighbour sending a zero bit the repeated pair is accepted. -/
theorem incoming : ∀ x y : Bit, x = y → (0 : Bit) = x + y := by decide

/-- For a → b, both cross orientations are rejected when the first
cell has constant outgoing bit one and the second a constant input. -/
theorem cross : ∀ a a' b b' : Bit, a = 1 → a' = 1 → b = b' →
    ¬ (a ≠ a') ∧ ¬ (a = b + b') := by decide

/-- From the three ways to make a clique at the parent, some child
has small total density, without specifying which one. -/
theorem extract (ra ba rb bb z : ℝ)
    (ha : ra ≤ z) (hb : rb ≤ z) (hp : ba * bb ≤ z)
    (hba : 0 ≤ ba) (hbb : 0 ≤ bb) :
    ∃ t : ℝ, 0 ≤ t ∧ t^2 ≤ z ∧ (ra + ba ≤ z+t ∨ rb + bb ≤ z+t) := by
  rcases le_total ba bb with le | le
  · exact ⟨ba, hba, by nlinarith, Or.inl (by linarith)⟩
  · exact ⟨bb, hbb, by nlinarith, Or.inr (by linarith)⟩

/-- Lower bound route for the same three inequalities.
h is a common lower bound for the two child densities. -/
theorem transfer (ra ba rb bb z h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (ha : ra ≤ z) (hb : rb ≤ z) (hp : ba * bb ≤ z)
    (da : h ≤ ra + ba) (db : h ≤ rb + bb) : h^2 ≤ 4*z := by
  by_cases hr : h ≤ 2*z
  · nlinarith
  · have hba : h ≤ 2*ba := by linarith
    have hbb : h ≤ 2*bb := by linarith
    nlinarith [mul_le_mul hba hbb hh (by linarith : 0 ≤ 2*ba)]

/-- Index shift makes the repeated dimension at most half. -/
theorem indices (k : ℕ) (hk : 5 ≤ k) :
    k - ((k-1)-1)/2 = (k+1)/2 + 1 ∧
    2*(((k+1)/2 + 1)-3) ≤ k-3 ∧ (k+1)/2 + 1 < k := by omega

/-- The recurrence for either quadratic or cubic logarithmic costs. -/
theorem absorb (x y D A : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : 2*y ≤ x)
    (hD : 0 ≤ D) (hA : 2*D ≤ A) :
    D*x^2+2*A*y^2 ≤ A*x^2 ∧ D*x^3+2*A*y^3 ≤ A*x^3 := by
  have ha : 0 ≤ A := by linarith
  have h2 : 4*y^2 ≤ x^2 := by nlinarith
  have h3 : 4*y^3 ≤ x^3 := by
    nlinarith [mul_le_mul h2 (show y ≤ x by linarith) hy (sq_nonneg x)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha,
      mul_le_mul_of_nonneg_right hA (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha,
      mul_le_mul_of_nonneg_right hA (pow_nonneg hx 3)]

#print axioms runnerUp
#print axioms fibre
#print axioms incoming
#print axioms cross
#print axioms extract
#print axioms transfer
#print axioms indices
#print axioms absorb
end OrientedExtraction
