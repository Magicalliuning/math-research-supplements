import Mathlib

namespace ShearNoise
open Finset

/-- Comparison of a correlated bad-set law with the product of its moment bounds.
    The finite sample space may be the set of all bad masks. -/
theorem bad_product {ι Ω : Type*} [DecidableEq ι]
    (s : Finset ι) (o : Finset Ω) (B : ι → Ω → ℝ) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (e : ℝ) (w : Ω → ℝ) (m : ℝ)
    (h : ∀ t ⊆ s, ∑ x ∈ o, w x * ∏ i ∈ t, B i x ≤ m * e ^ t.card) :
    ∑ x ∈ o, w x * ∏ i ∈ s, (a i + b i * B i x) ≤
      m * ∏ i ∈ s, (a i + b i * e) := by
  induction s using Finset.induction_on generalizing w m with
  | empty => simpa using h ∅ (by simp)
  | @insert i s hi ih =>
    have h₀ := ih w m (fun t ht => h t (ht.trans (subset_insert i s)))
    have h₁ : ∀ t ⊆ s, ∑ x ∈ o, (w x * B i x) * ∏ j ∈ t, B j x ≤ m * e * e ^ t.card := by
      intro t ht
      have hti : i ∉ t := fun p => hi (ht p)
      have hx := h (insert i t) (Finset.insert_subset_insert i ht)
      simp only [prod_insert hti, card_insert_of_notMem hti, pow_succ', mul_assoc] at hx ⊢
      exact hx
    have h₂ := ih (fun x => w x * B i x) (m * e) h₁
    simp only [prod_insert hi]
    calc
      _ = a i * (∑ x ∈ o, w x * ∏ j ∈ s, (a j + b j * B j x)) +
          b i * (∑ x ∈ o, w x * B i x * ∏ j ∈ s, (a j + b j * B j x)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₀ (ha i))
        (mul_le_mul_of_nonneg_left h₂ (hb i))
      _ = _ := by ring

theorem mask_decay {ι : Type*} [DecidableEq ι] (s : Finset ι) (q e : ℝ)
    (b : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ 1-q*b i+q*b i*e) :
    (∏ i ∈ s, (1-q*b i+q*b i*e)) ≤ Real.exp (-q*(1-e) * ∑ i ∈ s, b i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod h
  intro i _
  exact (show 1-q*b i+q*b i*e = -q*(1-e)*b i+1 by ring).le.trans
    (Real.add_one_le_exp _)

theorem averaged_overlap (v f g p : ℝ) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hp : 0 ≤ p)
    (h : v^2 ≤ g^2 * (f^2*p)) : v ≤ g*f*Real.sqrt p := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hp, mul_assoc]
  exact h

end ShearNoise
#print axioms ShearNoise.bad_product
#print axioms ShearNoise.mask_decay
#print axioms ShearNoise.averaged_overlap
