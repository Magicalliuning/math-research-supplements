import CliqueEstimate
import Mathlib.Data.Finset.Max

/-! Independence number and a degree ordering on all induced vertex sets. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {S I : Finset (Fin n)}
variable {x y : Fin n}

def Stable (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

def Limit (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ I, Stable G I → I.card ≤ r

noncomputable def neighbors (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :=
  S.filter (G.Adj x)

noncomputable def around (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :=
  insert x (neighbors G S x)

lemma around_card (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (around G S x).card = (neighbors G S x).card+1 := by
  rw [around,card_insert_of_notMem]
  exact fun h => (mem_filter.mp h).2.ne rfl

lemma insert_stable (h : Stable G I) (hx : ∀ y ∈ I, ¬G.Adj y x) : Stable G (insert x I) := by
  intro i hi j hj e
  rcases mem_insert.mp hi with hix|hi' <;> rcases mem_insert.mp hj with hjx|hj'
  · exact e.ne (hix.trans hjx.symm)
  · exact hx _ hj' (hix ▸ e.symm)
  · exact hx _ hi' (hjx ▸ e)
  exact h _ hi' _ hj' e

lemma max_stable (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∃ I ⊆ S, Stable G I ∧ S ⊆ I.biUnion (around G S) := by
  let T := S.powerset.filter (Stable G)
  have h0 : ∅ ∈ T := by simp [T,Stable]
  obtain ⟨I,hI,hm⟩ := exists_max_image T Finset.card ⟨_,h0⟩
  have hi := (mem_filter.mp hI).2
  have hs := mem_powerset.mp (mem_filter.mp hI).1
  refine ⟨I,hs,hi,?_⟩
  intro x hx
  by_contra hn
  have hn' : x ∉ I := fun h => hn (mem_biUnion.mpr ⟨x,h,mem_insert_self _ _⟩)
  have he : ∀ y ∈ I, ¬G.Adj y x := fun y hy e =>
    hn (mem_biUnion.mpr ⟨y,hy,mem_insert_of_mem (mem_filter.mpr ⟨hx,e⟩)⟩)
  have ha : insert x I ∈ T := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx hs),insert_stable hi he⟩
  have ht := hm _ ha
  rw [card_insert_of_notMem hn'] at ht
  omega

lemma large_vertex (h : Limit G r) (hs : S.Nonempty) :
    ∃ x ∈ S, (S.card-1)/r ≤ (neighbors G S x).card := by
  obtain ⟨I,hi,hI,hsub⟩ := max_stable G S
  by_contra! hn
  have ht : (I.biUnion (around G S)).card ≤ ∑ x ∈ I, (S.card-1)/r := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i hmem
    rw [around_card]
    exact hn i (hi hmem)
  rw [sum_const,smul_eq_mul] at ht
  have hw := (card_le_card hsub).trans (ht.trans
    ((Nat.mul_le_mul_right _ (h _ hI)).trans (Nat.mul_div_le _ _)))
  have hp := card_pos.mpr hs
  omega

#print axioms max_stable
#print axioms large_vertex
end OMA.S_half_connected_spanning_subgraphs.Cuts
