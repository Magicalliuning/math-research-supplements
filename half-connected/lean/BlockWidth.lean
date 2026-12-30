import TightBlocks

/-! A fixed-open block that can be bypassed has at most 2r-2
incident free edges. This is valid even after contractions. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R X : Edges n} {S P : Set (Fin n)} {s t i j v : Fin n}

def avoid (X : Edges n) (P : Set (Fin n)) := X \ allcross P
def bypass (P : Set (Fin n)) (s t : Fin n) (X : Edges n) : Prop :=
  (g (avoid X P)).Reachable s t

lemma avoid_ok (X : Edges n) (P : Set (Fin n)) : stable (avoid X P) P :=
  stable_of_away (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)

lemma avoid_sub (X : Edges n) (P : Set (Fin n)) : avoid X P ⊆ X := sdiff_subset

lemma avoid_adj : (g (avoid X P)).Adj i j ↔ (g X).Adj i j ∧ (i ∈ P ↔ j ∈ P) := by
  rw [adj_iff,adj_iff,avoid,mem_sdiff,cross_iff]
  tauto

lemma keep (h : stable W P) (hx : W ⊆ X) : W ⊆ avoid X P :=
  fun _ he => mem_sdiff.mpr ⟨hx he,Finset.disjoint_left.mp h.away he⟩

lemma avoid_mono (h : X ⊆ R) : avoid X P ⊆ avoid R P :=
  sdiff_subset_sdiff h (Subset.refl _)

lemma bypass.dest (h : bypass P s t X) (hs : s ∉ P) : t ∉ P :=
  fun ht => hs (((avoid_ok X P).reach h).mpr ht)

lemma cross_of_pass (h : bypass P s t X) (hs : s ∈ S) (ht : t ∉ S) :
    ∃ i j, (g (avoid X P)).Adj i j ∧ i ∈ S ∧ j ∉ S := by
  by_contra! hn
  have h₁ : stable (avoid X P) S :=
    fun i j e => ⟨hn i j e,hn j i e.symm⟩
  exact ht ((h₁.reach h).mp hs)

lemma overlap (h : bypass P s t X) (hsub : X ⊆ W ∪ R)
    (ha : apart W s t S) (hd : Disjoint S P) :
    (cut R S ∩ cut R (S ∪ P)).Nonempty := by
  obtain ⟨i,j,hij,hi,hj⟩ := cross_of_pass h ha.src ha.dst
  obtain ⟨had,he⟩ := avoid_adj.mp hij
  have hn : j ∉ P := fun hm => Set.disjoint_left.mp hd hi (he.mpr hm)
  have hr : (g R).Adj i j := by
    apply adj_iff.mpr
    refine ⟨(mem_union.mp (hsub (adj_iff.mp had).1)).resolve_left ?_,had.ne⟩
    intro hm
    exact hj ((ha.ok _ _ (adj_iff.mpr ⟨hm,had.ne⟩)).mp hi)
  exact ⟨s(i,j),mem_inter.mpr ⟨cut_iff.mpr ⟨hr,fun e => hj (e.mp hi)⟩,
    cut_iff.mpr ⟨hr,fun e => (e.mp (Or.inl hi)).elim hj hn⟩⟩⟩

lemma symmetric_bound (R : Edges n) (hd : Disjoint S P) :
    (cut R P).card + 2*(cut R S ∩ cut R (S ∪ P)).card ≤
      (cut R S).card + (cut R (S ∪ P)).card := by
  let A := cut R S
  let B := cut R (S ∪ P)
  have h : cut R P ⊆ (A ∪ B) \ (A ∩ B) := by
    intro e
    refine Sym2.inductionOn e ?_
    intro i j
    simp only [A,B,mem_sdiff,mem_union,mem_inter,cut_iff,Set.mem_union]
    have hi : i ∈ S → i ∉ P := fun hi => Set.disjoint_left.mp hd hi
    have hj : j ∈ S → j ∉ P := fun hj => Set.disjoint_left.mp hd hj
    tauto
  have hu : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have h₁ := card_le_card h
  rw [card_sdiff_of_subset hu] at h₁
  have h₂ := card_union_add_card_inter A B
  have h₃ := card_le_card hu
  change (cut R P).card + 2*(A ∩ B).card ≤ A.card + B.card
  omega

theorem small_block (hw : width W R s t r) (he : essential W R s t r)
    (hr : 0 < r) (hn : ¬(g W).Reachable s t) (hs : s ∉ side v (g W))
    (hsub : X ⊆ W ∪ R) (h : bypass (side v (g W)) s t X) :
    (cut R (side v (g W))).card + 2 ≤ 2*r := by
  obtain ⟨S,hS,hd,hT⟩ := tight_block hw he hr hn hs (h.dest hs)
  have h₁ := symmetric_bound R hd
  rw [hS.2,hT.2] at h₁
  have h₂ := card_pos.mpr (overlap h hsub hS.1 hd)
  omega

#print axioms small_block
end OMA.S_half_connected_spanning_subgraphs.CutFlower
