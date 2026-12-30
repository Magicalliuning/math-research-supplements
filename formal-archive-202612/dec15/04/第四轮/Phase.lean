import Mathlib
namespace Lift04
open Finset
set_option maxHeartbeats 600000

section
variable {K : Type*} [Field K] [CharP K 2] [StarRing K]
/-- In characteristic two an even correlation is supported, after
    summation, only on the unpaired central entry. -/
theorem even_sum {I : Type*} [Fintype I] (u v : I → K) (a b : K) :
    star a * b + ∑ i, (star (u i)*v i + star (u i)*v i) = star a*b := by
  simp [CharTwo.add_self_eq_zero]

/-- The root forced by a nonzero trace is unitary and not the identity. -/
theorem root (u v : K) (hv : star v = v) (hn : star u*u = star v*v)
    (ht : star u + u ≠ 0) :
    u ≠ 0 ∧ star (v/u) * (v/u) = 1 ∧ v/u ≠ 1 := by
  have hu : u ≠ 0 := by
    intro h
    simp [h] at ht
  refine ⟨hu,?_,?_⟩
  · rw [star_div₀,div_mul_div_comm,← hn,div_self]
    exact mul_ne_zero (by simpa using hu : star u ≠ 0) hu
  · intro h
    have h' := (div_eq_one_iff_eq hu).mp h
    subst u
    exact ht (by rw [hv,CharTwo.add_self_eq_zero])

omit [CharP K 2] in
/-- Polarization determines the same ratio for the entire even preimage. -/
theorem common_ratio (u v r s : K) (hu : u ≠ 0)
    (hn : star u*u = star v*v) (h : star u*r = star v*s) :
    s = (v/u)*r := by
  have hv : v ≠ 0 := by
    intro he
    rw [he, mul_zero] at hn
    exact (mul_ne_zero (by simpa using hu : star u ≠ 0) hu) hn
  apply mul_left_cancel₀ (by simpa using hv : star v ≠ 0)
  rw [← h, ← mul_assoc, ← mul_div_assoc, ← hn, mul_div_cancel_right₀ _ hu]

omit [CharP K 2] in
/-- With v fixed by conjugation, every admissible u is on one real line. -/
theorem one_line (u v r s : K) (hu : u ≠ 0) (hv : star v = v) (hs : star s = s)
    (h : star u*r = star v*s) :
    star (r/u) = r/u := by
  rw [star_div₀, div_eq_div_iff (by simpa using hu : star u ≠ 0) hu]
  have ht := congrArg star h
  simp only [star_mul, star_star, hv, hs] at ht
  rw [hv] at h
  rw [ht, mul_comm s, ← h, mul_comm]

end
#print axioms even_sum
#print axioms root
#print axioms common_ratio
#print axioms one_line
end Lift04
