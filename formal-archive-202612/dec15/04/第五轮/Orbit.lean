import Mathlib
namespace Split04
open Matrix
set_option maxHeartbeats 400000

/-- The three conjugate Fourier rows have a nonzero minor on a
    four-cycle with two adjacent entries. -/
theorem orbit_minor {K : Type*} [Field K] (a b c d e : K)
    (ha : a ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    Matrix.det !![a,b,0; 0,c,d; 0,0,e] ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [ha,hc,he]

/-- Vanishing trace makes a common entry and two exceptions span at
    most two dimensions over the prime field. -/
theorem two_exceptions {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (A B C : V) (j : k) (h : j • A + B + C = 0) :
    C ∈ Submodule.span k ({A,B} : Set V) := by
  have hA : A ∈ Submodule.span k ({A,B} : Set V) :=
    Submodule.subset_span (by simp)
  have hB : B ∈ Submodule.span k ({A,B} : Set V) :=
    Submodule.subset_span (by simp)
  rw [eq_neg_of_add_eq_zero_left (show C + (j • A+B) = 0 by rw [add_comm]; exact h)]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ j hA) hB)

#print axioms orbit_minor
#print axioms two_exceptions
end Split04
