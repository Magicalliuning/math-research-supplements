import Mathlib

/- Finite complex identity behind the commuting-pair frame, with the
   two Fourier row rules and the Weyl Parseval normalization as inputs.
   The index type is the nonzero labels. -/
open Finset Complex
open scoped ComplexConjugate
namespace Ququint
noncomputable section
variable {ι : Type*} [Fintype ι]
variable (a x : ι → ℂ) (w : ι → ι → ℝ)

def energy : ℝ := ∑ i, ∑ j, w i j * normSq (a j*x i-a i*x j)
def YR (i : ι) : ℝ := (conj (a i)*x i).re
def YI (i : ι) : ℝ := (conj (a i)*x i).im
def halfEdge (i j : ι) : ℝ := normSq (a j)*normSq (x i)
   - YR a x i * YR a x j - YI a x i * YI a x j

omit [Fintype ι] in
theorem polarize (i j : ι) :
    normSq (a j*x i-a i*x j) = halfEdge a x i j + halfEdge a x j i := by
  simp only [halfEdge, YR, YI, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im]
  ring

theorem energy_expand (hs : ∀ i j, w i j = w j i) :
    energy a x w = 2 * ∑ i, ∑ j, w i j * halfEdge a x i j := by
  have hh : ∑ i, ∑ j, w i j * halfEdge a x j i =
      ∑ i, ∑ j, w i j * halfEdge a x i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
  simp only [energy, polarize, mul_add, sum_add_distrib]
  rw [hh, two_mul]

def row (v : ι → ℝ) (i : ι) := ∑ j, w i j * v j

theorem row_expand (i : ι) :
    ∑ j, w i j * halfEdge a x i j = normSq (x i) * row w (fun j => normSq (a j)) i
      - YR a x i * row w (YR a x) i - YI a x i * row w (YI a x) i := by
  simp only [row, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold halfEdge
  ring

theorem edge_frame (l : ι → ι → ℝ) (k q r : ℝ)
    (hw : ∀ i j, w i j = w j i) (hl : ∀ i j, l i j = l j i)
    (hA : ∀ i, row w (fun j => normSq (a j)) i =
      k * (1 + row l (fun j => normSq (a j)) i))
    (hR : ∀ i, row w (YR a x) i = k * row l (YR a x) i)
    (hI : ∀ i, row w (YI a x) i = k * row l (YI a x) i)
    (hx : ∑ i, normSq (x i) = q*r) :
    energy a x w = k * (2*q*r + energy a x l) := by
  have e (i : ι) : ∑ j, w i j * halfEdge a x i j =
       k * (normSq (x i) + ∑ j, l i j * halfEdge a x i j) := by
    rw [row_expand, row_expand, hA, hR, hI]
    ring
  rw [energy_expand a x w hw, energy_expand a x l hl]
  simp only [e, ← mul_sum, sum_add_distrib, hx]
  ring

theorem edge_lower (l : ι → ι → ℝ) (k q r : ℝ) (hk : 0 ≤ k)
    (hl : ∀ i j, 0 ≤ l i j)
    (hf : energy a x w = k * (2*q*r + energy a x l)) :
    2*q*k*r ≤ energy a x w := by
  have hp : 0 ≤ energy a x l :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
       mul_nonneg (hl i j) (Complex.normSq_nonneg _)
  rw [hf]
  linarith [mul_nonneg hk hp]

#print axioms polarize
#print axioms energy_expand
#print axioms row_expand
#print axioms edge_frame
#print axioms edge_lower
end
end Ququint
