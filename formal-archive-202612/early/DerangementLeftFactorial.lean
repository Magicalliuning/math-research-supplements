import Mathlib

/-! The signed number of derangements at n−1 and the left factorial at n
have the same remainder, also for composite moduli. -/
namespace DerangementLeftFactorial

private def signed (n : ℕ) : ℤ := (-1)^n * numDerangements n

private theorem signed_succ (n : ℕ) :
    signed (n+1) = 1 - (n+1 : ℤ) * signed n := by
  unfold signed
  rw [numDerangements_succ,pow_succ]
  have unit : (-1 : ℤ)^n * (-1 : ℤ)^n = 1 := by rw [←mul_pow]; simp
  linear_combination unit

def factorialSum (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, j.factorial

private theorem peel (N k : ℕ) (hk : k ≤ N) :
    (signed N : ZMod (N+1)) =
      (factorialSum k : ZMod (N+1)) +
        (k.factorial : ZMod (N+1)) * (signed (N-k) : ZMod (N+1)) := by
  induction k with
  | zero => simp [factorialSum]
  | succ k ih =>
    have le : k ≤ N := by omega
    let j := N - (k+1)
    have hj : N-k = j+1 := by dsimp [j]; omega
    have split : j+1+(k+1) = N+1 := by dsimp [j]; omega
    have opposite : (j : ZMod (N+1))+1+((k : ZMod (N+1))+1) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self'] using
        congrArg (fun t : ℕ => (t : ZMod (N+1))) split
    have op : -((j : ZMod (N+1))+1) = (k : ZMod (N+1))+1 := by
      linear_combination -opposite
    rw [ih le,hj,signed_succ]
    change _ = (factorialSum (k+1) : ZMod (N+1)) +
      ((k+1).factorial : ZMod (N+1)) * (signed j : ZMod (N+1))
    simp only [factorialSum, Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, Int.cast_sub, Int.cast_mul, Int.cast_add,
      Int.cast_one, Int.cast_natCast]
    linear_combination (k.factorial : ZMod (N+1)) * (signed j : ZMod (N+1)) * op

theorem residue (N : ℕ) :
    (-1 : ℤ)^N * (numDerangements N : ℤ) ≡ (factorialSum (N+1) : ℤ) [ZMOD ((N+1 : ℕ) : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  have h := peel N N le_rfl
  simpa [signed, factorialSum, Finset.sum_range_succ] using h

theorem prime_condition_iff_left_factorial :
    (∀ p : ℕ, p.Prime →
      (-1 : ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡ 1 [ZMOD (p : ℤ)] → p=3 ∨ p=11) ↔
    (∀ p : ℕ, p.Prime → (factorialSum p : ℤ) ≡ 1 [ZMOD (p : ℤ)] → p=3 ∨ p=11) := by
  have link (p : ℕ) (hp : p.Prime) :
      (-1 : ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡ (factorialSum p : ℤ) [ZMOD (p : ℤ)] := by
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simpa using residue N
  constructor
  · intro h p hp hc
    exact h p hp ((link p hp).trans hc)
  · intro h p hp hc
    exact h p hp ((link p hp).symm.trans hc)

#print axioms residue
#print axioms prime_condition_iff_left_factorial
end DerangementLeftFactorial
