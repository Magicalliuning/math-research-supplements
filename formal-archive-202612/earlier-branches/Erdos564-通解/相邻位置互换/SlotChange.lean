import Mathlib.Tactic

namespace SlotChange
open Finset

/-- Diagonal collisions are the only exclusions for a pair of free slots. -/
theorem pairs {α : Type*} [DecidableEq α] (X Y : Finset α) :
    ((X ×ˢ Y).filter (fun p => p.1 ≠ p.2)).card + (X ∩ Y).card =
    X.card * Y.card := by
  have e : (X ×ˢ Y).filter (fun p => ¬ p.1 ≠ p.2) =
      (X ∩ Y).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_product, not_not, mem_image, mem_inter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb⟩,rfl⟩
      exact ⟨a, ⟨ha,hb⟩, rfl,rfl⟩
    · rintro ⟨c,⟨hc,hd⟩,rfl,rfl⟩
      exact ⟨⟨hc,hd⟩, rfl⟩
  have eq := card_filter_add_card_filter_not (s := X ×ˢ Y) (fun p => p.1 ≠ p.2)
  rw [e, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_product] at eq
  exact eq

/-- The good part z of x is either x or zero in the application. -/
theorem square (t x y z a : ℝ) (hz : 0 ≤ z) (hx : z ≤ x)
    (hg : z ≤ a * y) :
    2 * t * z ≤ t ^ 2 + a * (x*y) := by
  have h := mul_le_mul hx hg hz (le_trans hz hx)
  nlinarith only [h, sq_nonneg (t-z)]

/-- Count the good extensions without requiring any bound on bad histories. -/
theorem mass {α : Type*} (S : Finset α) (x y z : α → ℝ)
    (r b δ a : ℝ) (hr : 0 < r) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hn : 0 < (S.card : ℝ))
    (pt : ∀ j ∈ S, 0 ≤ z j ∧ z j ≤ x j ∧ z j ≤ a * y j)
    (good : δ * r * S.card ≤ ∑ j ∈ S, z j)
    (count : ∑ j ∈ S, x j * y j ≤ (b+1) * r * S.card) :
    δ ^ 2 * r ≤ a * (1+b) := by
  have h : ∑ j ∈ S, 2 * (δ*r) * z j ≤
      ∑ j ∈ S, ((δ*r)^2 + a * (x j * y j)) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨p,q,s⟩ := pt j hj
    exact square _ _ _ _ _ p q s
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  have h₁ := mul_le_mul_of_nonneg_left good (show 0 ≤ 2 * (δ*r) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left count ha
  apply le_of_mul_le_mul_right _ (mul_pos hr hn)
  nlinarith only [h, h₁, h₂]

theorem cost (r b δ a : ℝ) (hδ : 0 < δ) (hm : δ^2*r ≤ a*(1+b)) :
    r ≤ a/δ^2 * (1+b) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rwa [mul_comm]

/-- An alternative additive estimate used in the random example. -/
theorem next (d m b : ℝ) (hd : 0 ≤ d) (hm : 1/2 ≤ m)
    (h : m*d ≤ 1+b) : d/2-1 ≤ b := by
  nlinarith

/-- A large drop in the mean implies a large change for typical roots. -/
theorem change (r b Q x y : ℝ) (hq : 1 ≤ Q) (hb : 0 ≤ b)
    (drop : Q^3*(1+b) ≤ r) (h₁ : r ≤ Q*x) (h₂ : y ≤ Q*(1+b)) :
    Q^2 ≤ x ∧ Q*y ≤ x := by
  have hp : 0 < Q := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [drop, h₁, mul_nonneg (pow_nonneg hp.le 3) hb]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [drop, h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg Q)]

#print axioms pairs
#print axioms square
#print axioms mass
#print axioms cost
#print axioms next
#print axioms change
end SlotChange
