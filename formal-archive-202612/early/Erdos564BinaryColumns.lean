import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Erdos564BinaryColumns

/-- Any nonempty list of at most 2s distinct nonzero field elements has
nonzero odd moment among the first s odd moments. This is the binary BCH
column independence used when restricting the independent Ramsey problem. -/
theorem exists_odd_moment {K : Type*} [Field K] [CharP K 2] {a s : Nat}
    (ha : 0 < a) (hs : a ≤ 2*s) (x : Fin a → K)
    (inj : Function.Injective x) (nz : ∀ i, x i ≠ 0) :
    ∃ k : Nat, k < s ∧ (∑ i, x i ^ (2*k+1)) ≠ 0 := by
  classical
  by_contra! none
  have zero_moment (p : Nat) (hp : 0 < p) (hps : p ≤ 2*s) : (∑ i, x i ^ p) = 0 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases parity : p % 2 = 0
      · have z := ih (p/2) (by omega) (by omega) (by omega)
        have power := congrArg (frobenius K 2) z
        rw [map_sum, map_zero] at power
        simpa only [frobenius_def, ← pow_mul, show p/2*2 = p by omega] using power
      · have z := none (p/2) (by omega)
        rw [show 2*(p/2)+1 = p by omega] at z
        exact z
  have all_zero : x = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj (by
    intro j
    simpa only [pow_succ, mul_comm] using zero_moment (j.val+1) (by omega) (by omega))
  exact nz ⟨0,ha⟩ (congrFun all_zero ⟨0,ha⟩)

#print axioms exists_odd_moment
end Erdos564BinaryColumns
