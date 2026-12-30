import Mathlib.Data.Nat.ModEq

/-!
# The fixed bases 2, 7, and 135 in Beal's equation

Modulo `13725 = 9 * 25 * 61`, both left-hand powers have period 60.
Starting at exponent two, the right-hand power cycles through three residues.
-/

namespace BealTwoSeven135

private abbrev modulus := 13725

private theorem periodic (a n : ℕ) (h : a ^ 60 ≡ 1 [MOD modulus]) :
    a ^ n ≡ a ^ (n % 60) [MOD modulus] := by
  have h' := (h.pow (n / 60)).mul_left (a ^ (n % 60))
  simpa only [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] using h'

private theorem rhs_cycle (n : ℕ) :
    135 ^ (n + 2) ≡ 4500 [MOD modulus] ∨ 135 ^ (n + 2) ≡ 3600 [MOD modulus] ∨
      135 ^ (n + 2) ≡ 5625 [MOD modulus] := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
    rcases ih with h | h | h
    · exact Or.inr (Or.inl ((h.mul_right 135).trans (by decide)))
    · exact Or.inr (Or.inr ((h.mul_right 135).trans (by decide)))
    · exact Or.inl ((h.mul_right 135).trans (by decide))

private def powers (a : ℕ) : List ℕ := (List.range 60).map (fun n => a ^ n % modulus)

private theorem mem_powers (a n : ℕ) (h : a ^ 60 ≡ 1 [MOD modulus]) :
    a ^ n % modulus ∈ powers a :=
  List.mem_map.mpr ⟨n % 60, List.mem_range.mpr (Nat.mod_lt _ (by decide)),
    Eq.symm (periodic a n h)⟩

private def allowed (u v : ℕ) : Bool :=
  let t := (u + v) % modulus
  t != 4500 && t != 3600 && t != 5625

private theorem incompatible : (powers 2).all (fun u => (powers 7).all (allowed u)) = true := by
  decide

/-- The exponents `x` and `y` are arbitrary natural numbers. -/
theorem no_solution (x y z : ℕ) (hz : 2 ≤ z) : 2 ^ x + 7 ^ y ≠ 135 ^ z := by
  intro eqn
  have row := List.all_eq_true.mp incompatible _ (mem_powers 2 x (by decide))
  have h := List.all_eq_true.mp row _ (mem_powers 7 y (by decide))
  unfold allowed at h
  rw [← Nat.add_mod, eqn] at h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hz
  rw [Nat.add_comm 2 n] at h
  rcases rhs_cycle n with h₁ | h₂ | h₃
  · change 135 ^ (n + 2) % modulus = 4500 at h₁
    rw [h₁] at h; contradiction
  · change 135 ^ (n + 2) % modulus = 3600 at h₂
    rw [h₂] at h; contradiction
  · change 135 ^ (n + 2) % modulus = 5625 at h₃
    rw [h₃] at h; contradiction

end BealTwoSeven135
