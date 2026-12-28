import Mathlib.Tactic

namespace Erdos564ParityTransition
open Finset

/-- Normalized likelihood bound when the remaining coordinates have
    an almost uniform sum. -/
theorem likelihood (e u v a : ℝ) (he : 0 ≤ e) (he' : e < 1) (ha : 0 < a)
    (hu : u ≤ (1+e)*a) (hv : (1-e)*a ≤ v) :
    u/v ≤ (1+e)/(1-e) := by
  have hd : 0 < 1-e := by linarith
  have hv' : 0 < v := lt_of_lt_of_le (mul_pos hd ha) hv
  rw [div_le_div_iff₀ hv' hd]
  have h₁ := mul_le_mul_of_nonneg_right hu hd.le
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+e by linarith)
  nlinarith only [h₁,h₂]

/-- One step of domination for a subprobability law killed at bad prefixes. -/
theorem prefix_bound {X Y : Type*} (S : Finset X) (T : Finset Y)
    (p q : X → ℝ) (k l : X → Y → ℝ) (R : ℝ) (j : ℕ)
    (hR : 0 ≤ R) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hp : ∀ x ∈ S, p x ≤ R^j * q x)
    (hk : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ k x y)
    (hl : ∀ x ∈ S, ∀ y ∈ T, k x y ≤ R*l x y) :
    ∑ x ∈ S, ∑ y ∈ T, p x * k x y ≤
      R^(j+1) * (∑ x ∈ S, ∑ y ∈ T, q x * l x y) := by
  simp only [mul_sum]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro y hy
  calc
    _ ≤ (R^j * q x) * (R * l x y) :=
      mul_le_mul (hp x hx) (hl x hx y hy) (hk x hx y hy)
        (mul_nonneg (pow_nonneg hR _) (hq x hx))
    _ = _ := by ring

/-- Conditional second moment identity for one random observation. -/
theorem second_moment {X : Type*} (S : Finset X) (g : X → ℝ) :
    (∑ x ∈ S, g x)^2 = ∑ x ∈ S, ∑ y ∈ S, g x * g y := by
  rw [sq, sum_mul]
  simp only [mul_sum]

/-- The first-two-indices representation commutes with summing layers. -/
theorem first_two {I X : Type*} (S : Finset I) (v : I → ℕ → X)
    (F : I → X → X → X → ZMod 2) (G : I → ℕ → ℕ → ZMod 2)
    (T : ℕ → ℕ → ZMod 2)
    (stable : ∀ i ∈ S, ∀ a b c : ℕ, a < b → b < c →
      F i (v i a) (v i b) (v i c) = G i a b)
    (target : ∀ a b : ℕ, a < b → ∑ i ∈ S, G i a b = T a b)
    (a b c : ℕ) (hab : a < b) (hbc : b < c) :
    ∑ i ∈ S, F i (v i a) (v i b) (v i c) = T a b := by
  rw [← target a b hab]
  exact sum_congr rfl (fun i hi => stable i hi a b c hab hbc)

#print axioms likelihood
#print axioms prefix_bound
#print axioms second_moment
#print axioms first_two
end Erdos564ParityTransition
