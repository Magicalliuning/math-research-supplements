import TetrahedronSixClasses

namespace Erdos712Six

private def hasFork (arc : Label → Label → Bool) (i j k : Label) : Bool :=
  (arc i j && arc i k) || (arc j i && arc j k) || (arc k i && arc k j)

private def stepArc (i j : Label) : Bool :=
  match i.val with
  | 0 => j == 1 || j == 2
  | 1 => j == 4 || j == 5
  | 2 => j == 3 || j == 4
  | 3 => j == 0 || j == 1
  | 4 => j == 0 || j == 5
  | _ => j == 2 || j == 3

/-- A six-class construction with distinct outgoing neighbourhoods. Its transversal triples are exactly the triples with no fork. -/
def distinctRows : Template where
  arc := stepArc
  rainbow i j k := !(hasFork stepArc i j k)
  noFour := by decide
  noOpposite := by decide
  noFan := by decide

theorem distinctRows_counts :
    edges distinctRows = 14 ∧ arcs distinctRows = 12 ∧ sinks distinctRows = 0 := by decide

theorem distinctRows_attains_bound (x y z : Nat) :
    edges distinctRows * x + arcs distinctRows * y + sinks distinctRows * z = 14 * x + 12 * y := by
  obtain ⟨he, ha, hs⟩ := distinctRows_counts
  simp [he, ha, hs]

/-- A relabelling of templates must in particular give an isomorphism of the arc relations. -/
structure ArcIso (source target : Template) where
  map : Label → Label
  injective : ∀ ⦃i j⦄, map i = map j → i = j
  surjective : ∀ j, ∃ i, map i = j
  preserves : ∀ i j, source.arc i j = target.arc (map i) (map j)

/-- Vertices 0 and 1 of the split cyclic construction have the same outgoing neighbours. -/
theorem cyclic_twins : ∀ k : Label, cyclic.arc 0 k = cyclic.arc 1 k := by decide

/-- Each vertex of the second template has its own set of outgoing neighbours. -/
theorem distinctRows_distinct_rows :
    ∀ i j : Label, i ≠ j → ∃ k : Label, distinctRows.arc i k ≠ distinctRows.arc j k := by decide

theorem optimal_templates_not_isomorphic : ¬ Nonempty (ArcIso cyclic distinctRows) := by
  rintro ⟨e⟩
  have different : e.map 0 ≠ e.map 1 := fun eq => (by decide : (0 : Label) ≠ 1) (e.injective eq)
  obtain ⟨k, hk⟩ := distinctRows_distinct_rows _ _ different
  obtain ⟨v, rfl⟩ := e.surjective k
  apply hk
  rw [← e.preserves 0 v, ← e.preserves 1 v]
  exact cyclic_twins v

private def labels : List Label := [0, 1, 2, 3, 4, 5]

private def evenLabel (i : Label) : Bool := i.val % 2 == 0

private def triplesWithEvenCount (T : Template) (count : Nat) : Nat :=
  (labels.flatMap fun i => labels.flatMap fun j => labels.filter fun k =>
    i < j && j < k && T.rainbow i j k &&
    (evenLabel i).toNat + (evenLabel j).toNat + (evenLabel k).toNat == count).length

private def arcsWithParities (T : Template) (sourceEven targetEven : Bool) : Nat :=
  (labels.flatMap fun i => labels.filter fun j =>
    i != j && T.arc i j && evenLabel i == sourceEven && evenLabel j == targetEven).length

/-- The mass of ordered edge triples for alternating class masses u,v,u,v,u,v.
The formula includes triples on two or three classes. In the two templates
below all classes have outgoing arcs, excluding internal edges. -/
def alternatingEdgeMass (T : Template) (u v : Nat) : Nat :=
  6 * (triplesWithEvenCount T 0 * v^3 + triplesWithEvenCount T 1 * u*v^2 +
       triplesWithEvenCount T 2 * u^2*v + triplesWithEvenCount T 3 * u^3) +
  3 * (arcsWithParities T true true * u^3 + arcsWithParities T true false * u^2*v +
       arcsWithParities T false true * v^2*u + arcsWithParities T false false * v^3)

/-- The three even labels and the three odd labels can have different masses.
Both non-isomorphic constructions still have normalized edge mass 5/9. -/
theorem alternating_density (T : Template) (h : T = cyclic ∨ T = distinctRows)
    (u v : Nat) : 9 * alternatingEdgeMass T u v = 5 * (3 * u + 3 * v)^3 := by
  have triples : ∀ k : Fin 4, triplesWithEvenCount T k = if k = 0 ∨ k = 3 then 1 else 6 := by
    rcases h with rfl | rfl <;> decide
  have arcs : ∀ a b : Bool, arcsWithParities T a b = 3 := by
    rcases h with rfl | rfl <;> decide
  have h₀ : triplesWithEvenCount T 0 = 1 := triples 0
  have h₁ : triplesWithEvenCount T 1 = 6 := triples 1
  have h₂ : triplesWithEvenCount T 2 = 6 := triples 2
  have h₃ : triplesWithEvenCount T 3 = 1 := triples 3
  simp only [alternatingEdgeMass, h₀, h₁, h₂, h₃, arcs]
  grind

end Erdos712Six
