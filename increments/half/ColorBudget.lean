import ColorResidue

/-! Integral lower bounds on the number of monochrome edges in a partition.
A new label per internal edge suffices to obtain a proper coloring. -/
namespace OMA.S_half_connected_spanning_subgraphs.Colors
open SimpleGraph Finset
open scoped Classical
variable {n a : ℕ} {G : SimpleGraph (Fin n)}

/-- Any proper coloring by a finite type needs at least a colors. -/
def AtLeast (G : SimpleGraph (Fin n)) (a : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (c : Fin n → V), (∀ i j, G.Adj i j → c i ≠ c j) → a ≤ Fintype.card V

theorem clique_atLeast (f : Fin a → Fin n) (h : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    AtLeast G a := by
  intro V hV c hc
  have hi : Function.Injective (c ∘ f) := fun i j e => by
    by_contra hn;exact hc _ _ (h i j hn) e
  simpa using Fintype.card_le_of_injective _ hi

def bad (G : SimpleGraph (Fin n)) (p : Partition n) (i : Fin n) :=
  ∃ j, j < i ∧ (samePart G p).Adj i j

noncomputable def refineColor (G : SimpleGraph (Fin n)) (p : Partition n) (i : Fin n) :
    Quotient p ⊕ (samePart G p).edgeSet :=
  if h : bad G p i then
    .inr ⟨s(i,h.choose), (mem_edgeSet _).mpr h.choose_spec.2⟩
  else .inl (Quotient.mk p i)

theorem refine_proper (G : SimpleGraph (Fin n)) (p : Partition n)
    (i j : Fin n) (he : G.Adj i j) :
    refineColor G p i ≠ refineColor G p j := by
  intro h
  unfold refineColor at h
  split_ifs at h with hi hj hj
  · have hh := congrArg Subtype.val (Sum.inr.inj h)
    change s(i,hi.choose) = s(j,hj.choose) at hh
    rcases Sym2.eq_iff.mp hh with h|h
    · exact he.ne h.1
    have h1 := hi.choose_spec.1
    have h2 := hj.choose_spec.1
    exact (not_lt_of_ge (le_of_lt h1)) (lt_of_eq_of_lt h.1 (lt_of_lt_of_eq h2 h.2.symm))
  · have hs : (samePart G p).Adj i j := ⟨he,Quotient.exact (Sum.inl.inj h)⟩
    rcases lt_or_gt_of_ne he.ne with e|e
    · exact hj ⟨i,e,hs.symm⟩
    · exact hi ⟨j,e,hs⟩

theorem budget (h : AtLeast G a) (p : Partition n) :
    a ≤ blocks p + internal G p := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  have he := h _ (refineColor G p) (refine_proper G p)
  rw [Fintype.card_sum] at he
  unfold blocks internal
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact he

#print axioms budget
end OMA.S_half_connected_spanning_subgraphs.Colors
