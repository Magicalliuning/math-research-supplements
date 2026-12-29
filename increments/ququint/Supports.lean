import MaskTest

/-!
# Full support and a local obstruction on sparse supports
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace PhaseBudget
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G]

/-- A free binary mask must be constant on the middle edge of
each four-term progression contained in the support. -/
theorem four (U M : Finset G) {m : G → ℝ} (h : MaskTest U M m)
    {f : G → Bool} (hf : Allowed M m f) (x u : G) (hu : u ∈ U)
    (a : m (x-u) ≠ 0) (b : m x ≠ 0) (c : m (x+u) ≠ 0)
    (d : m (x+u+u) ≠ 0) : f x = f (x+u) := by
  have e := h f hf u hu u hu x (x-u)
    (by simp only [mass,mul_ne_zero_iff]; exact ⟨⟨d,c⟩,c,b⟩)
    (by simp only [mass,sub_add_cancel,mul_ne_zero_iff]; exact ⟨⟨c,b⟩,b,a⟩)
  cases h0 : f x <;> cases h1 : f (x+u) <;> try rfl
  all_goals
    cases h2 : f (x+u+u) <;> cases h3 : f (x-u) <;>
      simp [word,sub_add_cancel,h0,h1,h2,h3] at e

variable [Fintype G] [DecidableEq G]

theorem full_iff (M : Finset G) {m : G → ℝ} (hm : ∀ x, 0 < m x) :
    Determines (univ.erase 0) M m ↔
      ∀ f : G → Bool, Allowed M m f → ∀ x, f x = f 0 := by
  rw [finite_iff _ _ (fun x => (hm x).le)]
  constructor
  · intro h f hf x
    by_cases hx : x=0
    · rw [hx]
    have e := four _ _ h hf 0 x (mem_erase.mpr ⟨hx,mem_univ _⟩)
      (hm _).ne' (hm _).ne' (hm _).ne' (hm _).ne'
    simpa using e.symm
  · intro h f hf u _ w _ x y _ _
    have eq : f = fun _ => f 0 := funext (h f hf)
    rw [eq]
    rfl
end
end PhaseBudget
