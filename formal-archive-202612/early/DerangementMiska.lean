import DerangementLeftFactorial

/-! Conjecture 3 in P. Miska, arXiv:1508.01987, concerns the sum from 1!
through (p−1)!. These lemmas account for 0! and for every prime at most 11. -/
namespace DerangementLeftFactorial

def positiveSum (p : ℕ) : ℕ := ∑ j ∈ Finset.range (p-1), (j+1).factorial

theorem split_zero {p : ℕ} (hp : 0 < p) : factorialSum p = positiveSum p + 1 := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp [factorialSum,positiveSum,Finset.sum_range_succ']

theorem residue_one_iff_divides {p : ℕ} (hp : 0 < p) :
    (factorialSum p : ℤ) ≡ 1 [ZMOD (p : ℤ)] ↔ p ∣ positiveSum p := by
  rw [Int.modEq_comm,Int.modEq_iff_dvd,split_zero hp]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact_mod_cast (Iff.rfl : p ∣ positiveSum p ↔ p ∣ positiveSum p)

private theorem small {p : ℕ} (hp : p.Prime) (bound : p ≤ 11)
    (h : p ∣ positiveSum p) : p=3 ∨ p=11 := by
  have table : ∀ q : Fin 12, q.val.Prime → q.val ∣ positiveSum q.val →
      q.val = 3 ∨ q.val = 11 := by decide +kernel
  exact table ⟨p,by omega⟩ hp h

theorem exceptional_values : 3 ∣ positiveSum 3 ∧ 11 ∣ positiveSum 11 := by decide

theorem condition_iff_miska :
    (∀ p : ℕ, p.Prime →
      (-1 : ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡ 1 [ZMOD (p : ℤ)] → p=3 ∨ p=11) ↔
    ∀ p : ℕ, p.Prime → 11 < p → ¬ p ∣ positiveSum p := by
  rw [prime_condition_iff_left_factorial]
  constructor
  · intro h p hp large hd
    rcases h p hp ((residue_one_iff_divides hp.pos).mpr hd) with h3|h11 <;> omega
  · intro h p hp hr
    have hd := (residue_one_iff_divides hp.pos).mp hr
    by_cases hsmall : p ≤ 11
    · exact small hp hsmall hd
    · exact False.elim (h p hp (by omega) hd)

#print axioms residue_one_iff_divides
#print axioms exceptional_values
#print axioms condition_iff_miska
end DerangementLeftFactorial
