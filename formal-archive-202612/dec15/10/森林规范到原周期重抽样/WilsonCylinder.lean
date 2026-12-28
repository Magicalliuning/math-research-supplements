import Mathlib
namespace WilsonCylinder
open Finset
open scoped Classical

/-- For any product Hoeffding decomposition it suffices to charge each
    nonempty subset to one of its coordinates. -/
theorem subset_charge {α ι : Type*} [Fintype ι]
    (modes : Finset (Finset α)) (touched : ι → Finset α)
    (cost : ι → ℝ) (energy : Finset α → ℝ) (weight : Finset α → ℝ) (K : ℝ)
    (hp : ∀ s ∈ modes, s.Nonempty)
    (he : ∀ s ∈ modes, 0 ≤ energy s) (hc : ∀ i, 0 ≤ cost i)
    (hw : ∀ s ∈ modes, 0 ≤ weight s)
    (hs : ∀ s ∈ modes, ∀ a ∈ s, (∑ i, if a ∈ touched i then cost i else 0) * weight s ≤ K) :
    (∑ i, cost i * ∑ s ∈ modes, if s ⊆ touched i then weight s * energy s else 0)
    ≤ K * ∑ s ∈ modes, energy s := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro s h
  obtain ⟨a, ha⟩ := hp s h
  apply le_trans _ (mul_le_mul_of_nonneg_right (hs s h a ha) (he s h))
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h' : s ⊆ touched i
  · simp only [if_pos h', if_pos (h' ha), mul_assoc, le_refl]
  · simp only [if_neg h', mul_zero]
    exact mul_nonneg (mul_nonneg (by split <;> first | exact hc i | exact le_rfl) (hw s h)) (he s h)

/-- Variance comparison at a spectral parameter of the two projections.
    The eigenspace at one must be removed separately. -/
theorem angle {γ ε t : ℝ} (lt : t < 1)
    (gap : γ * (t - t^2) ≤ ε * (1-t)) : γ * t ≤ ε := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
  linarith only [gap]

/-- Combine a conditional variance lower bound with product refresh. -/
theorem block_gap {v a b γ ρ D : ℝ}
    (hγ : 0 ≤ γ) (sum : a+b ≤ (1+ρ)*v)
    (active : γ*(v-a) ≤ D) (line : v-b ≤ D) :
    γ*(1-ρ)*v ≤ (1+γ)*D := by
  linarith only [active, mul_le_mul_of_nonneg_left line hγ,
    mul_le_mul_of_nonneg_left sum hγ]
end WilsonCylinder
#print axioms WilsonCylinder.subset_charge
#print axioms WilsonCylinder.angle
#print axioms WilsonCylinder.block_gap
