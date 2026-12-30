import Mathlib.Tactic

namespace Erdos564MiddleRectangle

/-- A linearly ordered score at the anchor forbids the checkerboard on two incoming
and two outgoing vertices, even when the four scores have ties. -/
theorem forbidden {α : Type*} [LinearOrder α] (a b c d : α) :
    ¬ (a < c ∧ ¬ a < d ∧ ¬ b < c ∧ b < d) := by
  rintro ⟨hac, had, hbc, hbd⟩
  exact had (hac.trans ((le_of_not_gt hbc).trans_lt hbd))

/-- Comparing degrees suffices to nest the private neighbours of two vertices. -/
theorem exclusive_subset {V : Type*} [DecidableEq V] (a b : Finset V)
    (comp : a ⊆ b ∨ b ⊆ a) (size : a.card ≤ b.card) : a ⊆ b := by
  rcases comp with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h size).symm.subset

/-- Under neighbourhood nesting by degree all non-neighbours of a highest-degree
vertex are isolated. The relation only concerns distinct vertices. -/
theorem isolated_outside_max {V : Type*} (G : V → V → Prop)
    (symm : ∀ {x y}, G x y → G y x) (loopless : ∀ x, ¬ G x x)
    (v : V) (maxNeighbour : ∀ {y x}, y ≠ v → x ≠ v → x ≠ y → G y x → G v x)
    {x : V} (hx : x ≠ v) (h : ¬ G v x) : ∀ y, ¬ G x y := by
  intro y hxy
  by_cases hy : y = v
  · subst y; exact h (symm hxy)
  · have hne : x ≠ y := fun hEq => (loopless y) (hEq ▸ hxy)
    exact h (maxNeighbour hy hx hne (symm hxy))

/-- One edit can contribute no more than its total weight of incident obstructions. -/
theorem edit_charge {T W : Type*} [DecidableEq T] [DecidableEq W]
    (marks : Finset T) (active : Finset W) (w : W → ℝ) (hw : ∀ x, 0 ≤ w x)
    (uses : W → T → Bool) (hit : ∀ x ∈ active, ∃ t ∈ marks, uses x t = true)
    (B : ℝ) (bound : ∀ t ∈ marks, ∑ x ∈ active.filter (fun x => uses x t), w x ≤ B) :
    ∑ x ∈ active, w x ≤ marks.card * B := by
  classical
  calc
    ∑ x ∈ active, w x ≤ ∑ x ∈ active, ∑ t ∈ marks, (if uses x t then w x else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨t, ht, hu⟩ := hit x hx
      have z := Finset.single_le_sum (f := fun t => if uses x t then w x else 0)
        (s := marks) (fun i _ => by split <;> simp [hw]) ht
      simpa [hu] using z
    _ = ∑ t ∈ marks, ∑ x ∈ active.filter (fun x => uses x t), w x := by
      rw [Finset.sum_comm]
      simp [Finset.sum_filter]
    _ ≤ ∑ _t ∈ marks, B := Finset.sum_le_sum bound
    _ = _ := by simp

#print axioms forbidden
#print axioms exclusive_subset
#print axioms isolated_outside_max
#print axioms edit_charge
/-- With a split link, incompatible orientations at v force all its out-neighbours
into each other's zero part. -/
theorem forced_out_pair {V : Type*} (side : V → V → Bool)
    (h : V → V → V → Bool) (swap : ∀ x y z, h x y z = h y x z)
    (splitRule : ∀ v x z, v ≠ x → v ≠ z → x ≠ z → side v x = side v z →
      h v x z = side v x)
    {v x z : V} (hvx : v ≠ x) (hvz : v ≠ z) (hxz : x ≠ z)
    (h1 : side v x = false) (h2 : side v z = false) (h3 : side x v = true) :
    side x z = false := by
  cases hx : side x z with
  | false => rfl
  | true =>
    have a := splitRule v x z hvx hvz hxz (h1.trans h2.symm)
    have b := splitRule x v z hvx.symm hxz hvz (h3.trans hx.symm)
    rw [h1, swap] at a
    rw [h3, a] at b
    contradiction

/-- For majority triples with a mixed pair at the anchor, the opposite edge
alone determines the triple. -/
theorem majority_mixed (x y z : Bool) (h : x ≠ y) :
    ((x && y) || (x && z) || (y && z)) = z := by
  cases x <;> cases y <;> cases z <;> simp_all

#print axioms forced_out_pair
#print axioms majority_mixed

private def cycleEdge (n i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = n-1) ∨ (j = 0 ∧ i = n-1)

/-- In a chordless cycle, any two vertices have incomparable neighbourhoods
away from those two. Relabel the first vertex as 0 and the second as d. -/
theorem cycle_first_two (n d : ℕ) (hn : 5 ≤ n) (hd : 0 < d) (hdn : d < n) :
    ∃ p q : ℕ, p < n ∧ q < n ∧ p ≠ 0 ∧ q ≠ 0 ∧ p ≠ d ∧ q ≠ d ∧ p ≠ q ∧
      cycleEdge n 0 p ∧ ¬ cycleEdge n d p ∧ ¬ cycleEdge n 0 q ∧ cycleEdge n d q := by
  by_cases small : d ≤ 2
  · refine ⟨n-1, d+1, ?_⟩
    unfold cycleEdge
    omega
  · refine ⟨1, d-1, ?_⟩
    unfold cycleEdge
    omega

#print axioms cycle_first_two
end Erdos564MiddleRectangle
