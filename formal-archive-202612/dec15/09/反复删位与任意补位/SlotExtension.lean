import Mathlib.Tactic

namespace Erdos564SlotExtension
open Finset

/-- Each rejected object has just one failed request. Its exception list
    consists of responses still present at that deletion. Any subfamily
    able to answer those requests off the lists survives in full. -/
theorem prune {X A : Type*} [DecidableEq X] [Nonempty A]
    (ask : X → A → Prop) (respond : X → A → X → Prop)
    [dec : ∀ x a, DecidablePred (respond x a)]
    (quota : X → A → ℕ) (S : Finset X) :
    ∃ G ⊆ S, ∃ action : X → A, ∃ lists : X → Finset X,
      (∀ x ∈ G, ∀ a, ask x a → quota x a ≤ (G.filter (respond x a)).card) ∧
      (∀ x ∈ S, x ∉ G → ask x (action x) ∧
        (lists x).card < quota x (action x) ∧
        ∀ y ∈ lists x, respond x (action x) y) ∧
      (∀ P ⊆ S,
        (∀ x ∈ P, x ∉ G → ∃ y ∈ P, respond x (action x) y ∧ y ∉ lists x) →
        P ⊆ G) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases fail : ∃ x ∈ S, ∃ a, ask x a ∧ (S.filter (respond x a)).card < quota x a
    · obtain ⟨x,hx,a,legal,few⟩ := fail
      obtain ⟨G,hG,act,L,ok,prior,keep⟩ := ih (S.erase x) (erase_ssubset hx)
      refine ⟨G,fun _ h => (mem_erase.mp (hG h)).2, Function.update act x a,
        Function.update L x (S.filter (respond x a)),ok,?_,?_⟩
      · intro v hv ng
        by_cases h : v = x
        · subst v
          rw [Function.update_self, Function.update_self]
          exact ⟨legal,few,fun _ hy => (mem_filter.mp hy).2⟩
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          exact prior v (mem_erase.mpr ⟨h,hv⟩) ng
      · intro P sub ans
        have skip : x ∉ P := by
          intro xp
          have ng : x ∉ G := fun xg => (mem_erase.mp (hG xg)).1 rfl
          obtain ⟨y,hp,edge,away⟩ := ans x xp ng
          rw [Function.update_self] at edge away
          exact away (mem_filter.mpr ⟨sub hp,edge⟩)
        have ne : ∀ v ∈ P, v ≠ x := fun v hv h => skip (h ▸ hv)
        apply keep P (fun v hv => mem_erase.mpr ⟨ne v hv,sub hv⟩)
        intro v hv ng
        have h := ans v hv ng
        rw [Function.update_of_ne (ne v hv), Function.update_of_ne (ne v hv)] at h
        exact h
    · push Not at fail
      obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨S,Subset.rfl,fun _ => a,fun _ => ∅,fail,
        fun _ hv ng => False.elim (ng hv),fun _ sub _ => sub⟩

/-- A condition on every subset of the currently occupied slots is
    hereditary. For a new slot it suffices to check the new tests. -/
theorem update_tests {I : Type*} [DecidableEq I] (D : Finset I) (u : I)
    (test : Finset I → Prop)
    (old : ∀ T ⊆ D, test T)
    (fresh : ∀ T ⊆ D, test (insert u T)) :
    ∀ T ⊆ insert u D, test T := by
  intro T h
  by_cases hit : u ∈ T
  · rw [← insert_erase hit]
    apply fresh
    intro v hv
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    exact (mem_insert.mp (h mem)).resolve_left ne
  · apply old
    intro v hv
    exact (mem_insert.mp (h hv)).resolve_left (fun e => hit (e ▸ hv))

#print axioms prune
#print axioms update_tests
end Erdos564SlotExtension
