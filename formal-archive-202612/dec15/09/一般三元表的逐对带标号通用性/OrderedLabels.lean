import Mathlib.Tactic

namespace Erdos564OrderedLabels
open Finset

/-- Avoid all the exceptional sets, either bad candidates for a later
    interval or majority exceptions at already chosen vertices. -/
theorem remove_union {I V : Type*} [DecidableEq V]
    (s : Finset I) (t : Finset V) (D : I → Finset V) (b m : ℕ)
    (few : ∀ i ∈ s, (D i).card ≤ b) (room : m + s.card*b ≤ t.card) :
    m ≤ (t \ s.biUnion D).card := by
  have hu : (s.biUnion D).card ≤ s.card*b := calc
    _ ≤ ∑ i ∈ s, (D i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, b := sum_le_sum few
    _ = _ := by simp
  have hh : t ⊆ (t \ s.biUnion D) ∪ s.biUnion D := by
    intro x hx
    by_cases h : x ∈ s.biUnion D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have ha := card_le_card hh
  have hb := card_union_le (t \ s.biUnion D) (s.biUnion D)
  omega

theorem common_interval {I V : Type*} [DecidableEq V]
    (s : Finset I) (t : Finset V) (mixed : I → Finset V) (q : ℕ)
    (few : ∀ i ∈ s, (mixed i).card ≤ q) (many : s.card*q < t.card) :
    ∃ x ∈ t, ∀ i ∈ s, x ∉ mixed i := by
  have h := remove_union s t mixed q 1 few (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  exact ⟨x,a,fun i hi he => b (mem_biUnion.mpr ⟨i,hi,he⟩)⟩

/-- One scalar bound for the retaining step in an ordered embedding. -/
theorem retain (a e z : ℝ) (j : ℕ) (he : 0 ≤ e)
    (hs : (e/2)^j*a ≤ z) (z' : ℝ) (hn : e/2*z ≤ z') :
    (e/2)^(j+1)*a ≤ z' := by
  calc
    _ = e/2*((e/2)^j*a) := by ring
    _ ≤ e/2*z := mul_le_mul_of_nonneg_left hs (by linarith)
    _ ≤ _ := hn

/-- The selected ordered graph and the auxiliary labels prescribe all
    triples in the list of q prefix points followed by two tail points. -/
theorem pattern {V : Type*} (F : V → V → V → Bool) (G : V → V → Bool)
    (x : ℕ → V) (H : ℕ → ℕ → Bool) (w : ℕ → Bool) (q : ℕ)
    (stable : ∀ i j k, i < j → j < q → j < k → k < q+2 →
      F (x i) (x j) (x k) = G (x i) (x j))
    (graph : ∀ i j, i < j → j < q → G (x i) (x j) = H i j)
    (tags : ∀ i, i < q → F (x i) (x q) (x (q+1)) = w i)
    (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < q+2) :
    F (x i) (x j) (x k) = if j < q then H i j else w i := by
  split
  next h => exact (stable i j k hij h hjk hk).trans (graph i j hij h)
  next h =>
    have hj : j = q := by omega
    have h' : k = q+1 := by omega
    subst j k
    exact tags i hij

#print axioms remove_union
#print axioms common_interval
#print axioms retain
#print axioms pattern
end Erdos564OrderedLabels
