import Mathlib

namespace YangMillsPeriodicSlab
open Filter Set
open scoped Topology
noncomputable section

/-- Each summand of a reflected slab trace is an exponential of an affine
gap. The slab operator itself need not be self-adjoint. -/
theorem exponential_chord (a b c t : ℝ) (ht : 0≤t) (hu : t≤1) :
    Real.exp (a*((1-t)*b+t*c)) ≤
    (1-t)*Real.exp (a*b)+t*Real.exp (a*c) := by
  have h := convexOn_exp.2 (Set.mem_univ (a*b)) (Set.mem_univ (a*c))
    (sub_nonneg.mpr hu) ht (show 1-t+t=1 by ring)
  simpa only [smul_eq_mul,show a*((1-t)*b+t*c)=(1-t)*(a*b)+t*(a*c) by ring] using h

/-- A positive spectral sum lies below the larger of the *summed*
endpoint readings. Bounding each summand by its own larger endpoint
instead would lose the shared interpolation weights. -/
theorem trace_chord {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (b c t : ℝ) (ht : 0≤t) (hu : t≤1) (hw : ∀ i ∈ s, 0≤w i) :
    ∑ i ∈ s, w i*Real.exp (a i*((1-t)*b+t*c)) ≤
      max (∑ i ∈ s, w i*Real.exp (a i*b)) (∑ i ∈ s, w i*Real.exp (a i*c)) := by
  let U := ∑ i ∈ s, w i*Real.exp (a i*b)
  let V := ∑ i ∈ s, w i*Real.exp (a i*c)
  have first : (∑ i ∈ s, w i*Real.exp (a i*((1-t)*b+t*c))) ≤ (1-t)*U+t*V := by
    unfold U V
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (exponential_chord (a i) b c t ht hu) (hw i hi)
    linarith only [h]
  exact first.trans (by
    change (1-t)*U+t*V ≤ max U V
    have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left U V) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (le_max_right U V) ht)
    linarith only [h])

end
end YangMillsPeriodicSlab
