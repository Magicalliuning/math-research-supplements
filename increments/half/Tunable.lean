import RowEstimate
import Mathlib.LinearAlgebra.Matrix.Block

/-! The sets Sⱼ choose the long-row neighbors of each independent vertex.
Each such vertex also meets its own vertex in the short clique. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Finset FairStates
open scoped Classical
variable {k : ℕ}

abbrev Columns (k : ℕ) := Fin k → Finset (Labels k)

def core (k : ℕ) : SimpleGraph (V k) where
  Adj x y := x ≠ y ∧ row x = row y ∧ row x ≠ 2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,fun e => h.2.2 (h.2.1.trans e)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def sides (S : Columns k) (x y : V k) :=
  ∃ j, y=t k j ∧ (x=b k j ∨ ∃ i ∈ S j, x=a k i)

def design (S : Columns k) := core k ⊔ SimpleGraph.fromRel (sides S)

lemma sides_target {S : Columns k} {x y : V k} (h : sides S x y) : row y=2 := by
  obtain ⟨j,rfl,_⟩ := h; exact row_t _

lemma sides_source {S : Columns k} {x y : V k} (h : sides S x y) : row x ≠ 2 := by
  obtain ⟨j,_,rfl|⟨i,_,rfl⟩⟩ := h <;> simp

lemma fan_iff (S : Columns k) (x : V k) (j : Fin k) :
    (design S).Adj x (t k j) ↔ x=b k j ∨ ∃ i ∈ S j, x=a k i := by
  constructor
  · rintro (h|h)
    · exact (h.2.2 (h.2.1.trans (row_t j))).elim
    rcases h.2 with h|h
    · obtain ⟨i,he,h⟩ := h
      have : j=i := trange k he
      subst i; exact h
    · exact (sides_source h (row_t _)).elim
  · intro h
    have he : sides S x (t k j) := ⟨j,rfl,h⟩
    exact Or.inr ⟨fun e => sides_source he ((congrArg row e).trans (row_t _)),Or.inl he⟩

lemma fan_a (S : Columns k) (i : Labels k) (j : Fin k) :
    (design S).Adj (a k i) (t k j) ↔ i ∈ S j := by
  rw [fan_iff]
  constructor
  · rintro (h|⟨y,hy,he⟩)
    · exact (ab i j h).elim
    exact (arange k he).symm ▸ hy
  exact fun h => Or.inr ⟨i,h,rfl⟩

lemma fan_b (S : Columns k) (i j : Fin k) :
    (design S).Adj (b k i) (t k j) ↔ i=j := by
  rw [fan_iff]
  constructor
  · rintro (he|⟨v,_,he⟩)
    · exact brange k he
    exact (ab v i he.symm).elim
  exact fun h => Or.inl (congrArg _ h)

theorem design_core (S : Columns k) : CoreRows (design S) (a k) (b k) (t k) := by
  refine ⟨⟨⟨arange k,brange k,ab,?_⟩,trange k,at_ne,bt,row_cover,
    fun i j => (fan_b S i j).mp⟩,?_,?_,?_⟩
  · intro i j
    rintro (h|h)
    · have he := h.2.1
      simp at he
    rcases h.2 with e|e <;> have he := sides_target e <;> simp at he
  · exact fun i j e => Or.inl ⟨(arange k).ne e,by simp,by simp⟩
  · exact fun i j e => Or.inl ⟨(brange k).ne e,by simp,by simp⟩
  · intro i j e
    rcases (fan_iff S _ _).mp e with he|⟨v,_,he⟩
    · exact bt j i he.symm
    exact at_ne v i he.symm

theorem degree_design (S : Columns k) (j : Fin k) :
    (design S).degree (t k j) = (S j).card+1 := by
  have he : (design S).neighborFinset (t k j) = insert (b k j) ((S j).image (a k)) := by
    ext x
    rw [mem_neighborFinset,SimpleGraph.adj_comm,fan_iff,mem_insert,mem_image]
    exact or_congr Iff.rfl (exists_congr fun i => and_congr Iff.rfl eq_comm)
  have hn : b k j ∉ (S j).image (a k) := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact ab i j he
  rw [← card_neighborFinset_eq_degree,he,card_insert_of_notMem hn,
    card_image_of_injective _ (arange k)]

def wire (S : Columns k) (π : Order k) := close (design S) (a k) (b k) π

theorem wire_floor (S : Columns k) (π : Order k) (d : ℕ)
    (hk : d ≤ k-1) (hd : ∀ i, d ≤ (S i).card+1) :
    d ≤ (wire S π).minDegree := by
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  intro v
  have h := design_core S
  rcases row_cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact le_trans (by omega : d ≤ k+1-1) (clique_lower (G:=wire S π) (a k) (arange k)
      (fun _ _ e => Or.inl (h.completeA _ _ e)) i)
  · exact le_trans hk (clique_lower (G:=wire S π) (b k) (brange k)
      (fun _ _ e => Or.inl (h.completeB _ _ e)) i)
  · unfold wire
    rw [degree_I h.toRows,degree_design]
    exact hd i

theorem wire_estimate (hk : 0 < k) (S : Columns k) (π : Order k) :
    let p := productTarget (fun i => (S i).card+1)
    p - loss k ≤ rel (wire S π) ∧ rel (wire S π) ≤ p := by
  have h := row_estimate hk (design_core S) π
  simp only [degree_design] at h
  exact h

#print axioms design_core
#print axioms degree_design
#print axioms wire_floor
#print axioms wire_estimate
end OMA.S_half_connected_spanning_subgraphs.Matching
