import GlobalLabels
import TerminalEntropy

/-! The two-block partition has exactly one label, the side containing s. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {s : Fin n} {G : Graph n}

def allTwo (G : Graph n) (s : Fin n) := {H | H ≤ G ∧ two s H}
def EdgeWidth (G : Graph n) (r : ℕ) : Prop :=
  ∀ S : Set (Fin n), S.Nonempty → (Sᶜ).Nonempty → r ≤ (crossing G S).edgeSet.ncard

def labelled (s : Fin n) (S : Set (Fin n)) (x : Edges n) : Prop := bond s S (g x)
def success (x : Edges n) : Prop := (g x).Connected

lemma total_two (G : Graph n) (s : Fin n) :
    (∑ S, cnt G.edgeSet.toFinset ∅ (labelled s S)) = ((allTwo G s).ncard:ℝ) := by
  have he := count_graph G (two s)
  unfold allTwo
  rw [← he]
  simp_rw [sum_cells,empty_union]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : two s (g x)
  · simp [labelled,bond,h]
  simp [labelled,bond,h]

lemma live_sides {F : Edges n} {S : Set (Fin n)} (hp : 0 < cnt F ∅ (labelled s S)) :
    s ∈ S ∧ Sᶜ.Nonempty := by
  have hne : 0 < (cells F ∅ (labelled s S)).card := Nat.cast_pos.mp hp
  obtain ⟨x,hx⟩ := card_pos.mp hne
  have hb := (mem_filter.mp hx).2
  rw [empty_union] at hb
  obtain ⟨⟨hc,t,ht⟩,rfl⟩ := hb
  exact ⟨Reachable.refl s, t, fun hr => hc (finish_touch ht hr)⟩

lemma graph_wide (hw : EdgeWidth G r) (s : Fin n) :
    Wide G.edgeSet.toFinset allcross (labelled s) r := by
  intro S hp
  obtain ⟨hs,ht⟩ := live_sides hp
  rw [cut_card]
  exact hw S ⟨s,hs⟩ ht

lemma graph_distinct (F : Edges n) (s : Fin n) :
    Distinguish F success allcross (labelled s) := by
  intro S T hS hT hne x _ e h
  have h₁ := live_sides hS
  have h₂ := live_sides hT
  unfold success at h
  by_contra hmiss
  obtain ⟨hx,hy⟩ := not_or.mp hmiss
  have cross (W : Set (Fin n)) (hp : 0 < cnt F ∅ (labelled s W))
      (hh : ¬(x ∩ allcross W).Nonempty) : e ∈ allcross W := by
    obtain ⟨hs,v,hv⟩ := live_sides hp
    by_contra hn
    have he : ∀ i j, (g (insert e x)).Adj i j → (i ∈ W ↔ j ∈ W) := by
      intro i j ha
      by_contra hd
      have hm := cross_iff.mpr ⟨ha.ne,hd⟩
      rcases mem_insert.mp (adj_iff.mp ha).1 with h'|h'
      · exact hn (h' ▸ hm)
      · exact hh ⟨_,mem_inter.mpr ⟨h',hm⟩⟩
    exact hv ((reach_prop _ he (h s v)).mp hs)
  have hs := cross S hS hx
  have ht := cross T hT hy
  have hm : ∀ i j, (g (insert e x)).Adj i j → ((i ∈ S ↔ i ∈ T) ↔ (j ∈ S ↔ j ∈ T)) := by
    intro i j ha
    rcases mem_insert.mp (adj_iff.mp ha).1 with he|he
    · have ha' := (cross_iff.mp (show s(i,j) ∈ allcross S from he.symm ▸ hs)).2
      have hb' := (cross_iff.mp (show s(i,j) ∈ allcross T from he.symm ▸ ht)).2
      tauto
    · have ha' : i ∈ S ↔ j ∈ S := by
        by_contra hn
        exact hx ⟨_,mem_inter.mpr ⟨he,cross_iff.mpr ⟨ha.ne,hn⟩⟩⟩
      have hb' : i ∈ T ↔ j ∈ T := by
        by_contra hn
        exact hy ⟨_,mem_inter.mpr ⟨he,cross_iff.mpr ⟨ha.ne,hn⟩⟩⟩
      exact iff_congr ha' hb'
  apply hne
  ext v
  exact (reach_prop _ hm (h s v)).mp (iff_of_true h₁.1 h₂.1)

#print axioms total_two
#print axioms graph_wide
#print axioms graph_distinct
end OMA.S_half_connected_spanning_subgraphs.CutFlower
