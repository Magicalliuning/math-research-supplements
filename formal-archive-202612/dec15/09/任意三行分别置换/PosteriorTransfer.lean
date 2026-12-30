import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos564PosteriorTransfer
open Finset

/-- Variance term in the two conditional Pinsker bounds for a flipped bit. -/
theorem bit_variance (w : ℝ) :
    (1-w) * (1/4 - (1/4+w/2))^2 + w * (3/4 - (1/4+w/2))^2 =
      w*(1-w)/4 := by ring

/-- Each step of duplicating one part of a relation by sampling iid copies. -/
theorem replicate {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hx : ∀ i ∈ S, 0 ≤ x i) (f : ℕ) (hf : 1 ≤ f) :
    (∑ i ∈ S, w i * x i)^f ≤ ∑ i ∈ S, w i * (x i)^f := by
  have hp : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have h := (convexOn_rpow hp).map_sum_le (p := x) hw hs
    (fun i hi => Set.mem_Ici.mpr (hx i hi))
  simpa only [smul_eq_mul, Real.rpow_natCast] using h

/-- Posterior collision mass increases on average, one coordinate at a time. -/
theorem collision {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, w i * x i)^2 ≤ ∑ i ∈ S, w i * (x i)^2 :=
  replicate S w x hw hs hx 2 (by decide)

/-- Lower mass under the predictive law from a truncated likelihood ratio. -/
theorem predictive {B : Type*} (S : Finset B) (ρ L : B → ℝ) (d : ℝ)
    (hr : ∀ b ∈ S, 0 ≤ ρ b) (hl : ∀ b ∈ S, L b ≤ d)
    (ht : (1:ℝ)/2 ≤ ∑ b ∈ S, ρ b * L b) :
    (1:ℝ)/2 ≤ (∑ b ∈ S, ρ b) * d := by
  rw [sum_mul]
  exact ht.trans (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hl b hb) (hr b hb))

/-- Change of measure for any set of tuples passing the common observation cut.
    The new atom at x is μ x * L x. Applies to any subevent including a hit. -/
theorem transfer {X I : Type*} (S : Finset (I → X)) (T : Finset I)
    (μ L : X → ℝ) (d : ℝ)
    (hμ : ∀ x, 0 ≤ μ x)
    (hL : ∀ a ∈ S, ∀ i ∈ T, 1 ≤ d * L (a i)) :
    (∑ a ∈ S, ∏ i ∈ T, μ (a i)) ≤
      d^T.card * (∑ a ∈ S, ∏ i ∈ T, (μ (a i) * L (a i))) := by
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  calc
    _ ≤ ∏ i ∈ T, d * (μ (a i) * L (a i)) := by
      apply prod_le_prod (fun i _ => hμ (a i))
      intro i hi
      have h := mul_le_mul_of_nonneg_left (hL a ha i hi) (hμ (a i))
      linarith only [h]
    _ = _ := by rw [prod_mul_distrib, prod_const]

#print axioms bit_variance
#print axioms replicate
#print axioms collision
#print axioms predictive
#print axioms transfer
end Erdos564PosteriorTransfer
