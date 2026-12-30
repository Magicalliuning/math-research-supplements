import DerangementMiska
import FormalConjectures.Paper.Kurepa
import OMAReductions.R_oeis_a000166_R1_H3_R1

/-! The actual Left To Solve H1 is equivalent to Conjecture 3 of
Piotr Miska, arXiv:1508.01987, p. 53. The published reduction by
@perturbedmuffin identified the relation in its documentation. -/
namespace DerangementLeftFactorial

theorem kurepa_residue {p : ℕ} (hp : 0 < p) :
    (-1 : ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡
      (Kurepa.left_factorial p : ℤ) [ZMOD (p : ℤ)] := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simpa [Kurepa.left_factorial,factorialSum] using residue N

theorem upstream_iff_miska :
    OMA.R_oeis_a000166_R1_H3_R1.H1 ↔
      ∀ p : ℕ, p.Prime → 11 < p → ¬ p ∣ ∑ j ∈ Finset.range (p-1), (j+1).factorial :=
  condition_iff_miska

#print axioms kurepa_residue
#print axioms upstream_iff_miska
end DerangementLeftFactorial
