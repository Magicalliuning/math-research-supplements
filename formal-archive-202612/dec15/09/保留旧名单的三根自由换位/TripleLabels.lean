import Mathlib.Tactic
open Finset
namespace Erdos564TripleLabels

/-- When an edge is charged, both endpoints were still present at its
own rank. An endpoint may disappear at the end of that very round. -/
def charged (rank deathX deathY depthX depthY : ℕ) : Prop :=
  rank ≤ deathX ∧ rank ≤ deathY ∧ rank ≤ depthX ∧ rank ≤ depthY

theorem detected {r l dx dy ux uy : ℕ} (low : r < l)
    (x : l ≤ dx) (y : l ≤ dy)
    (u : l ≤ ux+1) (v : l ≤ uy+1) : charged r dx dy ux uy := by
  unfold charged
  omega

/-- The two outer insertions cost one slot on each side. -/
theorem margins (i j k l : ℕ) (pos : 0 < l)
    (lo : 1+l ≤ i) (hi : j+l+2 ≤ k) :
    (1+(l-1) ≤ i-1 ∧ j+(l-1)+2 ≤ k) ∧
    (1+(l-1) ≤ i ∧ j+1+(l-1)+2 ≤ k) ∧ j+1 < k-1 := by
  omega

/-- One discarded endpoint uses up at least the threshold, counted once
over its incoming charged edges, including the crossing round. -/
theorem peel {X Y : Type*} (xs : Finset X) (ys lost : Finset Y)
    (f : X → Y → ℝ) (cap : X → ℝ) (w : ℝ)
    (sub : lost ⊆ ys)
    (nn : ∀ x ∈ xs, ∀ y ∈ ys, 0 ≤ f x y)
    (row : ∀ x ∈ xs, ∑ y ∈ ys, f x y ≤ cap x)
    (col : ∀ y ∈ lost, w ≤ ∑ x ∈ xs, f x y) :
    (lost.card : ℝ)*w ≤ ∑ x ∈ xs, cap x := by
  calc
    _ = ∑ _y ∈ lost, w := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ lost, ∑ x ∈ xs, f x y := sum_le_sum col
    _ = ∑ x ∈ xs, ∑ y ∈ lost, f x y := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      exact (sum_le_sum_of_subset_of_nonneg sub (fun y hy _ => nn x hx y hy)).trans (row x hx)

theorem survive {V : Type*} [DecidableEq V] (good removed bad₁ bad₂ : Finset V)
    (h : removed.card + bad₁.card + bad₂.card < good.card) :
    ∃ w ∈ good, w ∉ removed ∧ w ∉ bad₁ ∧ w ∉ bad₂ := by
  by_contra! none
  have sub : good ⊆ (removed ∪ bad₁) ∪ bad₂ := by
    intro w hw
    simp only [mem_union]
    by_cases a : w ∈ removed
    · exact .inl (.inl a)
    by_cases b : w ∈ bad₁
    · exact .inl (.inr b)
    exact .inr (none w hw a b)
  have aa := card_le_card sub
  have bb := card_union_le (removed ∪ bad₁) bad₂
  have cc := card_union_le removed bad₁
  omega

/-- Three child states have the indicated two-point prefixes, even in
the case of a left insertion before the first point. -/
theorem children {V : Type*} [LinearOrder V] (R : V → V → V → ℕ)
    (rank : V → V → ℕ) (st : ∀ a b c, a < b → b < c → R a b c = rank a b)
    {x y z w : V} (xy : x < y) (yz : y < z) (l : ℕ) (rr : rank x y = l) :
    (w < x → l ≤ rank w x → l ≤ rank w y →
        l ≤ R w x y ∧ l ≤ R w x z ∧ l ≤ R w y z) ∧
    (y < w → w < z → l ≤ rank x w → l ≤ rank y w →
        l ≤ R x y w ∧ l ≤ R x w z ∧ l ≤ R y w z) := by
  constructor
  · intro wx a b
    rw [st w x y wx xy, st w x z wx (xy.trans yz), st w y z (wx.trans xy) yz]
    exact ⟨a,a,b⟩
  · intro yw wz a b
    rw [st x y w xy yw, st x w z (xy.trans yw) wz, st y w z yw wz, rr]
    exact ⟨le_rfl,a,b⟩
/-- Index zero is the list block, and only an earlier completed late
block of the very same node may contribute an active first point. -/
def eligible (node source i j : ℕ) : Prop :=
  source = node ∧ 1 ≤ i ∧ i < j

theorem index_guard (node source i j : ℕ) :
    ¬ eligible node source 0 j ∧ ¬ eligible node source i 1 ∧
    (source ≠ node → ¬ eligible node source i j) ∧
    (eligible node source i j → 1 ≤ i ∧ i < j) := by
  unfold eligible
  omega

theorem label_domain {V : Type*} (node source i j : ℕ)
    (P U A : Set V) (X : ℕ → ℕ → Set V) (x : V)
    (early : eligible node source i j) (member : x ∈ X source i)
    (late : ∀ l, 1 ≤ l → l < j → X node l ⊆ U)
    (list : A ⊆ P) (dis : Disjoint P U) : x ∈ U ∧ x ∉ A := by
  obtain ⟨rfl, lo, hi⟩ := early
  have xu := late i lo hi member
  exact ⟨xu, fun ha => Set.disjoint_left.mp dis (list ha) xu⟩

#print axioms index_guard
#print axioms label_domain
#print axioms detected
#print axioms margins
#print axioms peel
#print axioms survive
#print axioms children
end Erdos564TripleLabels
