import Mathlib

/-! Local checks for the shear Gram calculation. The angular moment hypotheses
are inputs here. The limiting arguments and the measure are in the note. -/
namespace ShearGram
open Finset
open scoped RealInnerProductSpace

theorem angular_entry {I : Type*} (S : Finset I) (w a b c d : I → ℝ)
    (hab : ∑ i ∈ S, w i * a i * b i = 1/24)
    (hac : ∑ i ∈ S, w i * a i * c i = 1/24)
    (hbc : ∑ i ∈ S, w i * b i * c i = 1/24)
    (hcd : ∑ i ∈ S, w i * c i * d i = 1/24)
    (hcc : ∑ i ∈ S, w i * c i * c i = 3/24) :
    ∑ i ∈ S, w i * ((a i+c i)*(b i+c i)+a i*b i+c i*d i) = 1/3 := by
  calc
    _ = ∑ i ∈ S, (w i * a i * b i + w i * a i * c i +
          w i * b i * c i + w i * c i * c i + w i * a i * b i +
          w i * c i * d i) := by
      refine sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by
      simp only [sum_add_distrib]
      linarith

theorem cross_sign (x : ℝ) (hx : 0 ≤ x) :
    (0 < (1/3:ℝ)*((1+x)^3)⁻¹ - 1/9 ↔ (1+x)^3 < 3) := by
  have hp : 0 < (1+x)^3 := by positivity
  rw [sub_pos, ← div_eq_mul_inv]
  rw [lt_div_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem gram_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s l : E) :
    ‖s+l‖^2 = ‖s‖^2 + 2*⟪s,l⟫ + ‖l‖^2 := by
  rw [norm_add_sq_real]

theorem signed_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V) (u a b c : V) :
    c + R (b-c) - (c-R c) + R (R (a-b) - (b-R b)) +
      R (R (R (u-a) - (a-R a))) = R (R (R u)) := by
  simp only [map_sub]
  abel

theorem cross_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s l : E) (a b : ℝ) (hs : ‖s‖ ≤ a) (hl : ‖l‖ ≤ b) :
    |⟪s,l⟫| ≤ a*b := by
  exact (abs_real_inner_le_norm s l).trans
    (mul_le_mul hs hl (norm_nonneg _) ((norm_nonneg _).trans hs))

end ShearGram
#print axioms ShearGram.angular_entry
#print axioms ShearGram.cross_sign
#print axioms ShearGram.gram_split
#print axioms ShearGram.signed_sum
#print axioms ShearGram.cross_bound
