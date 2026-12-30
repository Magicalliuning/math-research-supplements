import Mathlib.Data.Nat.GCD.Basic

/-!
# Using the quartic results in Beal's equation

The two inputs are the positive-natural-number consequences of Theorem 1.4
and Corollary 2.3 in K. Santicola, *Reverse engineered Diophantine equations
over ℚ*, JTNB 35 (2023), 897–904, DOI 10.5802/jtnb.1268.
They are explicit hypotheses. This file checks how to apply them to arbitrary
exponents and does not formalize their published proofs.

The remaining cubic right-hand side uses Proposition 21 of Bennett, Chen,
Dahmen and Yazdani, *Generalized Fermat equations: a miscellany* (2015).
-/

namespace BealQuarticReduction

def SquareFourth : Prop := ∀ a b c n : ℕ,
  0 < a → 0 < b → a.Coprime b → 4 ≤ n → a ^ 2 + b ^ 4 ≠ c ^ n

def TwoFourths : Prop := ∀ a b c n : ℕ,
  0 < a → 0 < b → a.Coprime b → 2 ≤ n → a ^ 4 + b ^ 4 ≠ c ^ n

/-- A primitive solution cannot have two summand exponents divisible by four. -/
theorem not_both_fourfold (input : TwoFourths) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hz : 2 ≤ z)
    (hx : 4 ∣ x) (hy : 4 ∣ y) : a ^ x + b ^ y ≠ c ^ z := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  simpa only [← pow_mul, Nat.mul_comm i 4, Nat.mul_comm j 4] using
    input (a ^ i) (b ^ j) c z (Nat.pow_pos_iff.mpr (Or.inl ha)) (Nat.pow_pos_iff.mpr (Or.inl hb))
      ((hab.pow_left i).pow_right j) hz

private theorem not_even_fourfold (input : SquareFourth) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hz : 4 ≤ z)
    (hx : 2 ∣ x) (hy : 4 ∣ y) : a ^ x + b ^ y ≠ c ^ z := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  simpa only [← pow_mul, Nat.mul_comm i 2, Nat.mul_comm j 4] using
    input (a ^ i) (b ^ j) c z (Nat.pow_pos_iff.mpr (Or.inl ha)) (Nat.pow_pos_iff.mpr (Or.inl hb))
      ((hab.pow_left i).pow_right j) hz

/-- If both summand exponents are even and either is divisible by four,
the right-hand exponent of a primitive Beal counterexample would have to be three. -/
theorem exponent_three_of_even_fourfold (input : SquareFourth) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hz : 2 < z)
    (hxy : (2 ∣ x ∧ 4 ∣ y) ∨ (4 ∣ x ∧ 2 ∣ y))
    (heq : a ^ x + b ^ y = c ^ z) : z = 3 := by
  by_contra h
  have hz' : 4 ≤ z := by omega
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact not_even_fourfold input ha hb hab hz' hx hy heq
  · exact not_even_fourfold input hb ha hab.symm hz' hy hx (Nat.add_comm _ _ ▸ heq)

/-- The positive-integer specialization of Proposition 21. -/
def EvenFourthCube : Prop := ∀ a b c n : ℕ,
  0 < a → 0 < b → 0 < c → a.Coprime b → 2 ≤ n → a ^ (2 * n) + b ^ 4 ≠ c ^ 3

private theorem no_even_fourth_cube (input : EvenFourthCube) {a b c x y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b)
    (hx : 2 < x) (he : 2 ∣ x) (hf : 4 ∣ y) : a ^ x + b ^ y ≠ c ^ 3 := by
  obtain ⟨n, rfl⟩ := he
  obtain ⟨j, rfl⟩ := hf
  simpa only [← pow_mul, Nat.mul_comm j 4] using
    input a (b ^ j) c n ha (Nat.pow_pos_iff.mpr (Or.inl hb)) hc (hab.pow_right j) (by omega)

/-- These two literature results together exclude the whole even/fourfold family. -/
theorem impossible_even_fourfold (squareFourth : SquareFourth) (cube : EvenFourthCube)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (hxy : (2 ∣ x ∧ 4 ∣ y) ∨ (4 ∣ x ∧ 2 ∣ y)) : a ^ x + b ^ y ≠ c ^ z := by
  intro eqn
  obtain rfl := exponent_three_of_even_fourfold squareFourth ha hb hab hz hxy eqn
  rcases hxy with ⟨he, hf⟩ | ⟨hf, he⟩
  · exact no_even_fourth_cube cube ha hb hc hab hx he hf eqn
  · exact no_even_fourth_cube cube hb ha hc hab.symm hy he hf (Nat.add_comm _ _ ▸ eqn)

end BealQuarticReduction
