import Mathlib

/-! Finite-sum algebra after the two contracted components have been identified.
The rank argument supplying these hypotheses is in the accompanying note. -/
namespace Separated

variable {ι κ : Type*}

theorem fiber_algebra (x a b c d a' b' c' d' : ℝ) :
    x * ((a'-b)*(c'-d) + (a-b')*(c-d')) - (a-b)*(c-d) =
    x^2 * (a'-b')*(c'-d') + (x-1)*((a-b)*(c-d) - x*(a'-b')*(c'-d'))
      + x*((a'-a)*(d'-d) + (b'-b)*(c'-c)) := by
  ring

lemma weighted_odd (s : Finset ι) (t : ι → ι) (w F : ι → ℝ)
    (ht : ∀ i ∈ s, t i ∈ s) (hi : ∀ i ∈ s, t (t i) = i)
    (hw : ∀ i ∈ s, w (t i) = w i) :
    ∑ i ∈ s, w i * (F i - F (t i)) = 0 := by
  have e : (∑ i ∈ s, w i * F i) = ∑ i ∈ s, w i * F (t i) := by
    refine Finset.sum_bij' (fun i _ => t i) (fun i _ => t i) ht ht hi hi ?_
    intro i h
    rw [hw i h, hi i h]
  simp only [mul_sub, Finset.sum_sub_distrib, ← e, sub_self]

lemma cancel (s : Finset ι) (r : Finset κ) (t : ι → ι) (v : κ → κ)
    (w F : ι → ℝ) (u G : κ → ℝ)
    (ht : ∀ i ∈ s, t i ∈ s) (hi : ∀ i ∈ s, t (t i) = i)
    (hw : ∀ i ∈ s, w (t i) = w i) :
    ∑ i ∈ s, ∑ j ∈ r, w i * u j * ((F i - F (t i)) * (G j - G (v j))) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = ∑ i ∈ s, (w i * (F i - F (t i))) * (u j * (G j - G (v j))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [← Finset.sum_mul, weighted_odd s t w F ht hi hw, zero_mul]

/-- Remainder on the neither-spanning sector of the deletion difference. -/
theorem remainder (s : Finset ι) (r : Finset κ) (t : ι → ι) (v : κ → κ)
    (w F B : ι → ℝ) (u G C : κ → ℝ)
    (ht : ∀ i ∈ s, t i ∈ s) (hi : ∀ i ∈ s, t (t i) = i)
    (hw : ∀ i ∈ s, w (t i) = w i)
    (hv : ∀ j ∈ r, v j ∈ r) (hj : ∀ j ∈ r, v (v j) = j)
    (hu : ∀ j ∈ r, u (v j) = u j) (x : ℝ) :
    (∑ i ∈ s, ∑ j ∈ r, w i * u j *
      ((x-1)*((F i - F (t i))*(G j - G (v j)) - x*(B i - B (t i))*(C j - C (v j))) +
       x*((B i - F i)*(C (v j) - G (v j)) + (B (t i) - F (t i))*(C j - G j)))) =
    2*x * (∑ i ∈ s, w i * (B i - F i)) * (∑ j ∈ r, u j * (C j - G j)) := by
  have h1 : (∑ i ∈ s, w i * (B (t i) - F (t i))) = ∑ i ∈ s, w i * (B i - F i) := by
    refine Finset.sum_bij' (fun i _ => t i) (fun i _ => t i) ht ht hi hi ?_
    intro i h
    rw [hw i h]
  have h2 : (∑ j ∈ r, u j * (C (v j) - G (v j))) = ∑ j ∈ r, u j * (C j - G j) := by
    refine Finset.sum_bij' (fun j _ => v j) (fun j _ => v j) hv hv hj hj ?_
    intro j h
    rw [hu j h]
  calc
    _ = (x-1)*((∑ i ∈ s, ∑ j ∈ r, w i * u j * ((F i-F (t i))*(G j-G (v j))))
        - x*(∑ i ∈ s, ∑ j ∈ r, w i * u j * ((B i-B (t i))*(C j-C (v j))))) +
        x*((∑ i ∈ s, w i*(B i-F i))*(∑ j ∈ r, u j*(C (v j)-G (v j))) +
        (∑ i ∈ s, w i*(B (t i)-F (t i)))*(∑ j ∈ r, u j*(C j-G j))) := by
      simp only [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [cancel s r t v w F u G ht hi hw, cancel s r t v w B u C ht hi hw, h1, h2]
      ring

/-- Stability from signed multiplicities. L,U are the smallest and largest powers
in the chosen band. The proof only needs the indicated bounds on the two sums. -/
theorem band (pos neg budget L U P N : ℝ)
    (hgap : 2 ≤ pos - neg) (hcap : pos + neg ≤ budget)
    (hL : 0 ≤ L) (hU : L ≤ U) (hP : L*pos ≤ P) (hN : N ≤ U*neg)
    (hband : (budget - 2)*U ≤ (budget + 2)*L) :
    0 ≤ P - N := by
  have h1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ U+L by linarith)
  have h2 := mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hU)
  linarith only [h1,h2,hP,hN,hband]

#print axioms fiber_algebra
#print axioms remainder
#print axioms band
end Separated
