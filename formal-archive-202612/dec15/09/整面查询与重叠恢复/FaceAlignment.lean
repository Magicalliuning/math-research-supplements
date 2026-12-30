import Mathlib.Tactic

namespace Erdos564FaceAlignment
open Finset

/-- If two matching faces share a source label and disjoint reference faces
    have disjoint inverse lists, the two reference edges intersect. -/
theorem overlap {E X : Type*} (I : E → Set X) (disj : E → E → Prop)
    (h : ∀ e f, disj e f → Disjoint (I e) (I f))
    {e f : E} {x : X} (he : x ∈ I e) (hf : x ∈ I f) : ¬disj e f :=
  fun h0 => Set.disjoint_left.mp (h e f h0) he hf

/-- Coarse intersecting-family estimate. The local cap C can be taken to be
    r-2 on a ground set of r vertices. -/
theorem common_vertex {X : Type*} [DecidableEq X] (F : Finset (Finset X))
    (C : ℕ) (hu : ∀ e ∈ F, e.card = 3)
    (hc : ∀ x y : X, x ≠ y → (F.filter (fun e => x ∈ e ∧ y ∈ e)).card ≤ C)
    (hi : ∀ e ∈ F, ∀ f ∈ F, ∃ x, x ∈ e ∧ x ∈ f)
    (hl : 9*C < F.card) : ∃ x, ∀ e ∈ F, x ∈ e := by
  by_contra! hn
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
  choose g hg hnmem using hn
  let A : X → X → Finset (Finset X) := fun x y =>
    F.filter (fun f => x ∈ f ∧ y ∈ f)
  have hsub : F ⊆ e.biUnion (fun x => (g x).biUnion (A x)) := by
    intro f hf
    obtain ⟨x,hx,hxf⟩ := hi e he f hf
    obtain ⟨y,hy,hyf⟩ := hi (g x) (hg x) f hf
    exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
      ⟨y,hy,mem_filter.mpr ⟨hf,hxf,hyf⟩⟩⟩
  have hb (x : X) : ((g x).biUnion (A x)).card ≤ 3*C := by
    calc
      _ ≤ ∑ y ∈ g x, (A x y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ g x, C := by
        apply sum_le_sum
        intro y hy
        exact hc x y (fun h => hnmem x (h.symm ▸ hy))
      _ = 3*C := by rw [sum_const, smul_eq_mul, hu _ (hg x)]
  have ht : F.card ≤ 9*C := by
    calc
      _ ≤ (e.biUnion (fun x => (g x).biUnion (A x))).card := card_le_card hsub
      _ ≤ ∑ x ∈ e, ((g x).biUnion (A x)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ e, 3*C := sum_le_sum fun x _ => hb x
      _ = 9*C := by rw [sum_const, smul_eq_mul, hu e he]; ring
  omega

/-- Two large stars with small overlap cannot have a common center. -/
theorem centers_distinct {I X : Type*} [DecidableEq I]
    (S T : Finset I) (star : X → Finset I) (x y : X) (s : ℕ)
    (hc : ∀ z, (star z).card ≤ s)
    (hs : S ⊆ star x) (ht : T ⊆ star y)
    (h₁ : 3*s < 4*S.card) (h₂ : 3*s < 4*T.card)
    (h₃ : 2*(S ∩ T).card ≤ s) : x ≠ y := by
  intro he
  subst y
  have h := (card_le_card (union_subset hs ht)).trans (hc x)
  have hi := card_union_add_card_inter S T
  omega

/-- Counting the low-degree positions by the total number of missing incidences. -/
theorem low_positions {I : Type*} (T : Finset I) (deficit : I → ℕ)
    (s m : ℕ) (hd : ∀ i ∈ T, s ≤ 4 * deficit i)
    (hm : ∑ i ∈ T, deficit i ≤ 3*m) :
    T.card * s ≤ 12*m := by
  calc
    _ = ∑ _i ∈ T, s := by simp
    _ ≤ ∑ i ∈ T, 4 * deficit i := sum_le_sum hd
    _ ≤ 12*m := by rw [← mul_sum]; omega

#print axioms overlap
#print axioms common_vertex
#print axioms centers_distinct
#print axioms low_positions
end Erdos564FaceAlignment
