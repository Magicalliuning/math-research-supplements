import Packed
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace Words6

variable {L R : Type}

def graph (E : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj := Adj E
  symm := ⟨by rintro (i|r) (j|s) h <;> exact h⟩
  loopless := ⟨by rintro (i|r) h <;> exact h⟩

def Parts (G : SimpleGraph (L ⊕ R)) : Prop :=
  (∀ i j, ¬ G.Adj (.inl i) (.inl j)) ∧
  (∀ i j, ¬ G.Adj (.inr i) (.inr j))

def graphNumber {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ Packed G.Adj k ∧ ∀ j, 0 < j → j < k → ¬ Packed G.Adj j

theorem graph_number [Fintype L] [Fintype R] (E : L → R → Prop) (k : ℕ) :
    graphNumber (graph E) k ↔ Number E k := by
  change (0 < k ∧ Packed (Adj E) k ∧ ∀ j, 0 < j → j < k → ¬ Packed (Adj E) j) ↔ _
  simp only [← gap_free,Number]

theorem standardize (G : SimpleGraph (L ⊕ R)) (h : Parts G) :
    graph (fun i r => G.Adj (.inl i) (.inr r)) = G := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  cases i <;> cases j
  · exact iff_of_false id (h.1 _ _)
  · exact Iff.rfl
  · exact G.adj_comm _ _
  exact iff_of_false id (h.2 _ _)

end Words6
