import Mathlib.Tactic

namespace Erdos564Neighbour
variable {V : Type*}

/-- At most B vertices may be vetoed. After x has been accepted, any
cover of its outgoing neighbours by I-indexed sets must leave a move. -/
def Play (I : Type) (B : ℕ) (R : V → V → Prop) : ℕ → Set V → Prop
  | 0, _ => True
  | n + 1, S =>
      ∀ D : Finset V, D.card ≤ B →
      ∃ x ∈ S, x ∉ D ∧
      ∀ A : I → Set V, (∀ y ∈ S, R x y → ∃ i, y ∈ A i) →
      ∃ i, Play I B R n (S ∩ A i)

theorem enlarge {I : Type} {B : ℕ} {R : V → V → Prop}
    {n : ℕ} {S T : Set V} (h : Play I B R n S) (st : S ⊆ T) :
    Play I B R n T := by
  induction n generalizing S T with
  | zero => trivial
  | succ n ih =>
    intro D hd
    obtain ⟨x, xs, good, step⟩ := h D hd
    refine ⟨x, st xs, good, fun A ha => ?_⟩
    obtain ⟨i, hi⟩ := step A (fun y hy r => ha y (st hy) r)
    exact ⟨i, ih hi (fun _ hz => ⟨st hz.1, hz.2⟩)⟩

theorem obstruction {I : Type} {B n : ℕ} {R : V → V → Prop} {S : Set V}
    (h : ¬ Play I B R (n+1) S) :
    ∃ D : Finset V, D.card ≤ B ∧ ∀ x ∈ S, x ∉ D →
      ∃ A : I → Set V, (∀ y ∈ S, R x y → ∃ i, y ∈ A i) ∧
        ∀ i, ¬ Play I B R n (S ∩ A i) := by
  rw [Play] at h
  push Not at h
  exact h

/-- Splitting edges adds the two move budgets. Both covers and vetoes
may depend on the history. The two relations may overlap. -/
theorem split {I J : Type} {B C : ℕ} {R T : V → V → Prop}
    (p q : ℕ) {S : Set V}
    (h : Play (I ⊕ J) (B+C) (fun x y => R x y ∨ T x y) (p+q+1) S) :
    Play I B R (p+1) S ∨ Play J C T (q+1) S := by
  classical
  by_contra! bad
  obtain ⟨D, hd, left⟩ := obstruction bad.1
  obtain ⟨E, he, right⟩ := obstruction bad.2
  obtain ⟨x, xs, clean, nextStep⟩ := h (D ∪ E)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hd he))
  obtain ⟨A, ha, failA⟩ := left x xs (fun xD => clean (Finset.mem_union_left _ xD))
  obtain ⟨Z, hz, failZ⟩ := right x xs (fun xE => clean (Finset.mem_union_right _ xE))
  have cov : ∀ y ∈ S, R x y ∨ T x y → ∃ i, y ∈ Sum.elim A Z i := by
    intro y ys hy
    rcases hy with r | t
    · obtain ⟨i, hi⟩ := ha y ys r
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := hz y ys t
      exact ⟨Sum.inr j, hj⟩
  obtain ⟨i, hi⟩ := nextStep (Sum.elim A Z) cov
  cases i with
  | inl i =>
    cases p with
    | zero => exact failA i (by trivial)
    | succ p =>
      rw [Nat.succ_add] at hi
      rcases split (I := I) (J := J) (R := R) (T := T) (B := B) (C := C) p q hi with h1|h2
      · exact failA i h1
      · exact bad.2 (enlarge h2 Set.inter_subset_left)
  | inr j =>
    cases q with
    | zero => exact failZ j (by trivial)
    | succ q =>
      rcases split (I := I) (J := J) (R := R) (T := T) (B := B) (C := C) p q hi with h1|h2
      · exact bad.1 (enlarge h1 Set.inter_subset_left)
      · exact failZ j h2
termination_by p + q

/-- A center that sees every edge of the later clique in its
own color appends to that clique. -/
theorem append_center [LinearOrder V] (F : V → V → V → Bool)
    (x : V) (Y : Set V) (c : Bool)
    (early : ∀ y ∈ Y, x < y)
    (bridge : ∀ y ∈ Y, ∀ z ∈ Y, y < z → F x y z = c)
    (inner : ∀ a ∈ Y, ∀ b ∈ Y, ∀ d ∈ Y, a < b → b < d → F a b d = c) :
    ∀ a ∈ insert x Y, ∀ b ∈ insert x Y, ∀ d ∈ insert x Y,
      a < b → b < d → F a b d = c := by
  intro a ha b hb d hd ab bd
  have xa : x ≤ a := by
    rcases ha with rfl | h
    · exact le_rfl
    · exact (early a h).le
  have by' : b ∈ Y := hb.resolve_left (ne_of_gt (xa.trans_lt ab))
  have dy : d ∈ Y := hd.resolve_left (ne_of_gt ((early b by').trans bd))
  rcases ha with rfl | h
  · exact bridge b by' d dy bd
  · exact inner a h b by' d dy ab bd

#print axioms enlarge
#print axioms obstruction
#print axioms split
#print axioms append_center
end Erdos564Neighbour
