import Mathlib

namespace WilsonHolonomy
open Finset
open scoped Classical

/-- Each orbit of commuting spatial triples contributes exactly one group
    order of temporal holonomies if preserved, and zero otherwise.
    No commutativity of the acting finite group is needed. -/
theorem twisted_count {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    (S : Finset X) (r : X) (hS : ∀ x, x ∈ S ↔ ∃ a : G, a • r = x)
    (φ : X → X) (hφ : ∀ a : G, ∀ x, φ (a • x) = a • φ x) :
    (∑ x ∈ S, ∑ g : G, if g • x = φ x then (1:ℕ) else 0)
       = if φ r ∈ S then Fintype.card G else 0 := by
  by_cases hr : φ r ∈ S
  · rw [if_pos hr]
    obtain ⟨h, hh⟩ := (hS _).mp hr
    have row : ∀ x ∈ S, (∑ g : G, if g • x = φ x then (1:ℕ) else 0)
        = ∑ g : G, if g • r = x then (1:ℕ) else 0 := by
      intro x hx
      obtain ⟨a, ha⟩ := (hS _).mp hx
      let e : G ≃ G := {
        toFun := fun g => g⁻¹ * (a*h)
        invFun := fun k => (a*h) * k⁻¹
        left_inv := by intro g; group
        right_inv := by intro g; group }
      apply Fintype.sum_equiv e
      intro g
      have h1 : (a*h) • r = φ x := by rw [mul_smul, hh, ← hφ, ha]
      have h2 : e g • r = x ↔ g • x = φ x := by
        change (g⁻¹ * (a*h)) • r = x ↔ _
        rw [mul_smul, h1]
        constructor
        · intro k
          exact (congrArg (fun z : X => g • z) k).symm.trans (smul_inv_smul g (φ x))
        · intro k
          rw [← k, inv_smul_smul]
      simp only [h2]
    rw [Finset.sum_congr rfl row, Finset.sum_comm]
    have hc (g : G) : (∑ x ∈ S, if g • r = x then (1:ℕ) else 0) = 1 := by
      have hm : g • r ∈ S := (hS _).mpr ⟨g,rfl⟩
      simp [hm]
    simp [hc]
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨a, ha⟩ := (hS _).mp hx
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    intro hg
    apply hr
    apply (hS _).mpr
    refine ⟨a⁻¹ * (g*a), ?_⟩
    rw [mul_smul, mul_smul, ha, hg, ← ha, hφ, inv_smul_smul]

/-- A tail estimate at one short auxiliary power controls all later
    normalized powers. The bound concerns ratios to the Perron root. -/
theorem late_tail {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ b i) {q C : ℝ} (hq : 0 ≤ q)
    (hb : ∀ i ∈ s, b i ≤ q) (m k : ℕ)
    (hs : ∑ i ∈ s, (b i)^m ≤ C) :
    ∑ i ∈ s, (b i)^(m+k) ≤ C * q^k := by
  calc
    _ ≤ ∑ i ∈ s, (b i)^m * q^k := by
      apply sum_le_sum
      intro i hi
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hn i hi) (hb i hi) k) (pow_nonneg (hn i hi) m)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (pow_nonneg hq _)

end WilsonHolonomy
#print axioms WilsonHolonomy.twisted_count
#print axioms WilsonHolonomy.late_tail
