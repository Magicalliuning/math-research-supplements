import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! The input predicates in this file are mapped to triangles, slots and
grouping steps in the paper. No order bound on a graph or cycle is used. -/
namespace TuzaExchange

/-- A tetrahedron contains at most one vertex of an ordinary source.
Its slot opposite the one through a shared point misses the entire source. -/
theorem opposite_free {V : Type*} {a b z : V}
    (T away : V → Prop) {p : V} (inside : T p)
    (touch : p = a ∨ p = z)
    (one : ∀ v, T v → (v = a ∨ v = b ∨ v = z) → v = p)
    (opp : ∀ v, away v → T v ∧ v ≠ p) :
    ¬away a ∧ ¬away b ∧ ¬away z := by
  have hp : T p ∧ (p = a ∨ p = b ∨ p = z) :=
    ⟨inside, touch.imp_right Or.inr⟩
  have avoid : ∀ v, (v = a ∨ v = b ∨ v = z) → ¬away v := by
    intro v hv h
    exact (opp v h).2 ((one v (opp v h).1 hv).trans (one p hp.1 hp.2).symm)
  exact ⟨avoid a (.inl rfl), avoid b (.inr (.inl rfl)), avoid z (.inr (.inr rfl))⟩

/-- Arbitrarily many independent choices are allowed. 'atRoot' is the
orientation occupying the root slot. Maximality entails that in every
compatible choice, the root is still hit by the page or a transfer. -/
theorem force_apex {V I : Type*} (v : V) (page : V → Prop)
    (atRoot : I → Bool) (clear : I → Prop)
    (off : ∀ i, clear i)
    (maximal : ∀ x, page x → ∀ d : I → Bool,
      (∀ i, d i ≠ atRoot i → clear i) →
      x = v ∨ ∃ i, d i = atRoot i) :
    ∀ x, page x → x = v := by
  intro x hx
  rcases maximal x hx (fun i => !(atRoot i)) (fun i _ => off i) with h|⟨i,hi⟩
  · exact h
  · cases h : atRoot i <;> simp [h] at hi

/-- 'chosen' lists all centres bought before the matching phase.
A surviving representative at each endpoint forces an edge to survive.
At the matching phase, incident surviving edges are identical. -/
theorem greedy_lock {E S : Type*} (uses : E → S → Prop)
    (chosen : S → Prop) (live : E → Prop)
    (phase : ∀ e, live e ↔ ∀ s, uses e s → ¬ chosen s)
    (matching : ∀ e f s, live e → live f → uses e s → uses f s → e = f)
    {e f g : E} {x y : S} (fx : uses f x) (gy : uses g y)
    (lf : live f) (lg : live g)
    (ex : uses e x) (ends : ∀ s, uses e s → s = x ∨ s = y) :
    e = f := by
  have le : live e := by
    apply (phase e).2
    intro s hs
    rcases ends s hs with h|h
    · exact h.symm ▸ (phase f).1 lf x fx
    · exact h.symm ▸ (phase g).1 lg y gy
  exact matching e f x le lf ex fx

/-- A whole family of disjoint pages can lock their transfers.
Both endpoints of a locked transfer are filled, by the transfer and the page. -/
theorem cut_choices {E R : Type*} (l r : E → R)
    (cut : E → Prop) (target : R → Prop) (old : E → Bool)
    (disjoint : ∀ e, ¬cut e → target (l e) → ¬target (r e)) :
    ∃ d : E → Bool, (∀ e, cut e → d e = old e) ∧
      (∀ e, target (l e) → cut e ∨ d e = false) ∧
      (∀ e, target (r e) → cut e ∨ d e = true) := by
  classical
  let d := fun e => if cut e then old e else decide (target (r e))
  refine ⟨d, ?_, ?_, ?_⟩
  · intro e he
    simp [d, he]
  · intro e he
    by_cases h : cut e
    · exact Or.inl h
    · exact Or.inr (by simp [d, h, disjoint e h he])
  · intro e he
    by_cases h : cut e
    · exact Or.inl h
    · exact Or.inr (by simp [d, h, he])

/-- A path on n vertices numbered 0 to n-1. -/
theorem alternate (n : ℕ) :
    (∀ i, i < (n+1)/2 → 2*i < n) ∧
    (∀ i j : ℕ, 2*i+1 ≠ 2*j) ∧
    2*((n+1)/2) = n+n%2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro i j
    omega
  · omega

/-- Aggregate over the paths in a cut cycle. If no gain is possible,
all path orders are even, and so is the original cycle. -/
theorem perfect_after_cut (n chosen oddPaths : ℕ)
    (count : 2*chosen = n + oddPaths) (optimal : chosen ≤ n/2) :
    oddPaths = 0 ∧ n%2 = 0 := by omega

/-- A non-full vertex between two full endpoints is paid automatically.
The conclusion concerns every uncovered page hitting the root. -/
theorem buy_sides {Slot Page : Type*} (paid : Slot → Prop) (uses : Page → Slot → Prop)
    (root : Page → Prop) (a b : Slot)
    (funded : paid a ∧ paid b) (leaf : ∀ p, root p → uses p a ∨ uses p b) :
    ∀ p, root p → ∃ s, paid s ∧ uses p s := by
  intro p hp
  rcases leaf p hp with ha|hb
  · exact ⟨a, funded.1, ha⟩
  · exact ⟨b, funded.2, hb⟩

/-- Full roots on a cycle take two transfers each. With no adjacent full
roots the remaining transfers are precisely the nonfull/nonfull gaps. -/
theorem gap_counts (n r full leaves semi gaps : ℕ)
    (order : n=2*r+1) (best : full = r)
    (parts : n=full+leaves+semi) (incoming : n=2*full+semi)
    (edgeCount : n=2*full+gaps) :
    leaves=r ∧ semi=1 ∧ gaps=1 := by omega

/-- Unpaid representatives inject two DISTINCT incidences each into
the global family of exceptional transfers. -/
theorem exceptions {P D : Type*} [Fintype P] [Fintype D]
    (f : P → Bool → D) (distinct : ∀ p, f p false ≠ f p true)
    (unique : ∀ p q i j, f p i = f q j → p = q) :
    2 * Fintype.card P ≤ Fintype.card D := by
  let h : P × Bool → D := fun x => f x.1 x.2
  have inj : Function.Injective h := by
    rintro ⟨p,i⟩ ⟨q,j⟩ he
    change f p i = f q j at he
    have ep := unique p q i j he
    subst q
    cases i <;> cases j <;> simp_all [Ne.symm (distinct p), distinct p]
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective h inj

end TuzaExchange
