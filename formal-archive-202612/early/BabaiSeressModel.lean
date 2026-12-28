import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card

/-!
# A small-support word for perturbations of reciprocal conjugators

This is a conditional result about one family of generating pairs. The two
Lean theorems below verify the finite group order argument and its error bound.
The field calculations and the application to permutations in this comment
are a mathematical proof, outside those two declarations.

Let p ≥ 7 be prime. Work on F_p, adjoining infinity as a fixed point of the
actual permutations. Write a(x) = x+1, and let j(0)=0, j(x)=1/x for x ≠ 0.
Suppose g differs from j on at most k points and that a and b=g a g⁻¹ generate
A_p. Some nonidentity word in a,b and their inverses then has length at most
4p−3 and moves at most 10k+15 points. In particular it moves at most p/3 when
30k+45 ≤ p. Word length counts each use of an original generator or its inverse.

For the proof, compare the actual action with K=PSL₂(F_p) on the projective
line. The model generators are upper and lower unipotents U(1), L(1). The
translation a agrees exactly with U(1). If J is projective inversion and
τ=(0 ∞), then j=τJ and JU(t)J⁻¹=L(t). Thus j aᵗ j⁻¹=τ L(t) τ differs from
L(t) at most on {0,∞,−1/t} for t≠0. The case t=0 gives equality. Replacing j
by g changes every conjugated power on at most 2k points, by bi-invariance of
Hamming distance. Every lower power therefore has error at most e=2k+3.

A determinant-one matrix M with rows (A,B), (C,D), with C≠0, factors as
U((A−1)/C) L(C) U((D−1)/C). When C=0, the lower-left entry of M L(1) is
D≠0, so apply this factorization and append L(−1). Choose one representative
word per model element, using the empty word at the identity. Each has at most
four powers, at most two of them lower. Replacing the powers by actual powers
gives a lift of error at most 2e, by the triangle inequality and bi-invariance.
Balanced exponents have absolute value at most (p−1)/2.

For an edge from h to ht, form lift(h) s lift(ht)⁻¹ using the corresponding
actual generator s. Its model value is the identity, so its support is at most
2e+e+2e and its written length is at most 8(p−1)/2+1. If every such word
were trivial, every positive word in a,b would equal the lift at its model
endpoint. Positive words generate the actual finite group. This would give a
surjection K → A_p, impossible since p(p²−1)/2 < p!/2 for p ≥ 7.

This construction requires the indicated pair and conjugator. Their existence
at polynomial word cost for arbitrary generators and degrees remains open.
-/

namespace BabaiSeressModel

/-- If a finite model is too small, any choice of lifts of its vertices must fail
    at some labelled Cayley edge.  The hypotheses bound the original word length
    and support of exactly these edge discrepancies. -/
theorem smallSupportOfModel {ι K G : Type*} [Fintype K] [Fintype G] [Group K] [Group G]
    (s : ι → G) (t : ι → K) (lift : K → G)
    (cost support : G → ℕ) (L E : ℕ)
    (large : Fintype.card K < Fintype.card G) (atOne : lift 1 = 1)
    (generates : ∀ g : G, ∃ w : List ι, (w.map s).prod = g)
    (costBound : ∀ k i, cost (lift k * s i * (lift (k * t i))⁻¹) ≤ L)
    (supportBound : ∀ k i, support (lift k * s i * (lift (k * t i))⁻¹) ≤ E) :
    ∃ k i, let g := lift k * s i * (lift (k * t i))⁻¹
           g ≠ 1 ∧ cost g ≤ L ∧ support g ≤ E := by
  classical
  by_contra none
  have edge (k : K) (i : ι) : lift k * s i = lift (k * t i) := by
    apply mul_inv_eq_one.mp
    by_contra h
    exact none ⟨k, i, h, costBound k i, supportBound k i⟩
  have path (w : List ι) (k : K) : lift (k * (w.map t).prod) = lift k * (w.map s).prod := by
    induction w generalizing k with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, ih, ← edge k i, mul_assoc]
  have onto : Function.Surjective lift := by
    intro g
    obtain ⟨w, rfl⟩ := generates g
    exact ⟨(w.map t).prod, by simpa [atOne] using path w 1⟩
  exact (Nat.not_le_of_lt large) (Fintype.card_le_of_surjective lift onto)

/-- A bi-invariant distance compares the actual action at both ends of
    a model edge, with one further error for the generator itself. -/
theorem edgeError {K P : Type*} [Group K] [Group P]
    (δ : P → P → ℕ)
    (triangle : ∀ u v z, δ u z ≤ δ u v + δ v z)
    (leftInv : ∀ a u v, δ (a * u) (a * v) = δ u v)
    (rightInv : ∀ a u v, δ (u * a) (v * a) = δ u v)
    (model : K →* P) (lift : K → P) (k t : K) (s : P) (B e : ℕ)
    (nearLift : ∀ j, δ (lift j) (model j) ≤ B)
    (symm : ∀ u v, δ u v = δ v u)
    (nearGen : δ s (model t) ≤ e) :
    δ (lift k * s * (lift (k * t))⁻¹) 1 ≤ B + e + B := by
  have h₁ : δ (lift k * s) (model k * s) ≤ B := by
    rw [rightInv]
    exact nearLift k
  have h₂ : δ (model k * s) (model k * model t) ≤ e := by
    rw [leftInv]
    exact nearGen
  have h₃ : δ (model k * model t) (lift (k * t)) ≤ B := by
    rw [← map_mul, symm]
    exact nearLift (k * t)
  calc
    δ (lift k * s * (lift (k * t))⁻¹) 1 = δ (lift k * s) (lift (k * t)) := by
      simpa using rightInv (lift (k * t))⁻¹ (lift k * s) (lift (k * t))
    _ ≤ δ (lift k * s) (model k * model t) + δ (model k * model t) (lift (k * t)) :=
      triangle _ _ _
    _ ≤ B + e + B := Nat.add_le_add ((triangle _ (model k * s) _).trans
      (Nat.add_le_add h₁ h₂)) h₃

end BabaiSeressModel

#print axioms BabaiSeressModel.smallSupportOfModel
#print axioms BabaiSeressModel.edgeError
