import Mathlib.Tactic

namespace Erdos564SignedRows
open Finset

/-- If a clash exists when both possible signs come from inner and
mixed triples, the two signs are opposite. -/
theorem clash (b d : Bool)
    (w : ∃ x y : Bool, (x = b ∨ x = d) ∧ (y = b ∨ y = d) ∧ x ≠ y) :
    d = !b := by
  obtain ⟨x,y,hx,hy,h⟩ := w
  cases b <;> cases d <;> simp_all

/-- After the two-point selection the sign of a mixed triple is
controlled by its repeated row. -/
theorem double_row {I : Type*} (b : I → Bool) (d : I → I → Bool)
    (h : ∀ i j, i ≠ j → d i j = !(b i))
    (i j u v : I) (hij : i ≠ j) (huv : u ≠ v) (hb : b i = b u) :
    d i j = d u v := by rw [h i j hij, h u v huv, hb]

/-- A common answer assignment on the old faces exists exactly
when no same-query pair has different signs. -/
theorem assign {E F : Type*} (S : Set E) (f : E → F) (b : E → Bool) :
    (∃ h : F → Bool, ∀ e ∈ S, h (f e) = b e) ↔
    ∀ e ∈ S, ∀ e' ∈ S, f e = f e' → b e = b e' := by
  classical
  constructor
  · rintro ⟨h,hc⟩ e he e' he' hh
    rw [← hc e he, ← hc e' he', hh]
  · intro hc
    refine ⟨fun z => decide (∃ e ∈ S, f e = z ∧ b e = true), ?_⟩
    intro e he
    change decide (∃ y ∈ S, f y = f e ∧ b y = true) = b e
    cases h : b e with
    | true =>
      exact decide_eq_true ⟨e,he,rfl,h⟩
    | false =>
      apply decide_eq_false
      rintro ⟨y,hy,heq,hb⟩
      rw [hc y hy e he heq, h] at hb
      contradiction

theorem consistent {E F I : Type*} (S : Set E) (f : E → F) (b : E → Bool)
    (tr : E → Prop) (row : E → I)
    (transversal : ∀ e ∈ S, ∀ d ∈ S, tr e → tr d →
      f e = f d → row e = row d)
    (aligned : ∀ e ∈ S, ∀ d ∈ S, tr e → tr d →
      row e = row d → b e = b d)
    (separate : ∀ e ∈ S, ∀ d ∈ S, tr e → ¬tr d → f e ≠ f d)
    (common : ∀ e ∈ S, ∀ d ∈ S, ¬tr e → ¬tr d → b e = b d) :
    ∃ h : F → Bool, ∀ e ∈ S, h (f e) = b e := by
  rw [assign]
  intro e he d hd hh
  by_cases a : tr e <;> by_cases c : tr d
  · exact aligned e he d hd a c (transversal e he d hd a c hh)
  · exact False.elim (separate e he d hd a c hh)
  · exact False.elim (separate d hd e he c a hh.symm)
  · exact common e he d hd a c

theorem selected_counts (B k t l s : ℕ) (hs : s = B+5)
    (hl : l+1 = s) (ht : t = k+B) (hk : 2*l ≤ t) :
    t - s + 1 = t-l ∧ t-2*l+l = t-l ∧ t-l = k-4 := by omega

#print axioms clash
#print axioms double_row
#print axioms assign
#print axioms consistent
#print axioms selected_counts
end Erdos564SignedRows
