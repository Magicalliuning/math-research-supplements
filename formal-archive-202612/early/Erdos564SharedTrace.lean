import Mathlib.Tactic

namespace Erdos564SharedTrace

/-- Restricting a shattered set to the left block leaves distinct witnesses
for every extension on the right block. -/
theorem common_pattern_witnesses {R A D : Type*}
    (read : R → A ⊕ D → Bool) (h : Function.Surjective read) (s : A → Bool) :
    ∃ witness : (D → Bool) ↪ R, ∀ t, (∀ a, read (witness t) (.inl a) = s a) ∧
      (∀ d, read (witness t) (.inr d) = t d) := by
  classical
  let w (t : D → Bool) := Classical.choose (h (Sum.elim s t))
  have hw (t : D → Bool) : read (w t) = Sum.elim s t := Classical.choose_spec (h _)
  have inj : Function.Injective w := by
    intro t u eq
    funext d
    have e : Sum.elim s t = Sum.elim s u := (hw t).symm.trans ((congrArg read eq).trans (hw u))
    exact congrFun e (.inr d)
  refine ⟨⟨w, inj⟩, ?_⟩
  intro t
  exact ⟨fun a => congrFun (hw t) (.inl a), fun d => congrFun (hw t) (.inr d)⟩

/-- The fibres sharing an address pattern contain at least two to the number
of unused coordinates witnesses when the coordinates and row set are finite. -/
theorem common_pattern_count {R A D : Type*} [Fintype R] [Fintype D]
    (read : R → A ⊕ D → Bool) (h : Function.Surjective read) (s : A → Bool)
    [Fintype {r : R // ∀ a, read r (.inl a) = s a}] :
    2 ^ Fintype.card D ≤ Fintype.card {r : R // ∀ a, read r (.inl a) = s a} := by
  classical
  obtain ⟨w, hw⟩ := common_pattern_witnesses read h s
  let f (t : D → Bool) : {r : R // ∀ a, read r (.inl a) = s a} := ⟨w t, (hw t).1⟩
  have hi : Function.Injective f := fun _ _ e => w.injective (congrArg Subtype.val e)
  simpa using Fintype.card_le_of_injective f hi

#print axioms common_pattern_witnesses
#print axioms common_pattern_count
end Erdos564SharedTrace
