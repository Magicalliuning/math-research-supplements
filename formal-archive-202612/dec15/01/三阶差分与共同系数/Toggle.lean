import Mathlib

namespace E86Toggle
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem whole_action (W : Submodule F (Module.Dual F V)) (b : Module.Dual F V)
    (hb : b ∉ W) (row : ι → Module.Dual F V) (coeff : ι → F)
    (h : ∀ i, row i - coeff i • b ∈ W) :
    ∃ v : V, (∀ u ∈ W, u v = 0) ∧ b v = 1 ∧
      ∀ (x : V) (i : ι), row i (x + v) = row i x + coeff i := by
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hb
  obtain ⟨v, hv⟩ := (Module.evalEquiv F V).surjective ((f b)⁻¹ • f)
  have hφ (u : Module.Dual F V) : u v = (f b)⁻¹ * f u := by
    change (Module.evalEquiv F V v) u = _
    rw [hv]
    rfl
  have hz (u : Module.Dual F V) (hu : u ∈ W) : u v = 0 := by
    have : f u = 0 := hk hu
    rw [hφ, this, mul_zero]
  have ho : b v = 1 := by rw [hφ, inv_mul_cancel₀ hf]
  refine ⟨v, hz, ho, ?_⟩
  intro x i
  have h' := hz _ (h i)
  change row i v - coeff i * b v = 0 at h'
  rw [ho, mul_one, sub_eq_zero] at h'
  rw [map_add, h']

theorem two_graphs (a b c d : Bool) :
    ((a && b && c && d) = false ∧ (a && b && (!c) && (!d)) = false) ↔
    (a = true → b = true → c ≠ d) := by
  revert a b c d
  decide

theorem no_triangle (a b c : Bool) (h₁ : a ≠ b) (h₂ : b ≠ c) (h₃ : c ≠ a) :
    False := by
  revert a b c
  decide

theorem density_lift (a k ε : ℝ) (h : (1/2+2*ε) ≤ a) :
    (1/2+ε ≤ (a+k)/2) ∨ (1/2+ε ≤ (a+(1-k))/2) := by
  by_cases hk : (1:ℝ)/2 ≤ k
  · left; linarith
  · right; linarith

theorem freeze_fee (ε b t s : ℝ) (h : ε-b ≤ t/2 + s/2) :
    2*ε - 2*b - t ≤ s := by linarith

end E86Toggle
#print axioms E86Toggle.whole_action
#print axioms E86Toggle.two_graphs
#print axioms E86Toggle.no_triangle
#print axioms E86Toggle.density_lift
#print axioms E86Toggle.freeze_fee
