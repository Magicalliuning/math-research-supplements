import Transverse
import GeneralStructure

/-! If a binary subspace, with zero removed, lies in the union of all
open neighborhoods and all singleton sets, it has at most three members
whenever the connected count is prime to three. The analogous statement
for closed neighborhoods uses minimum degree at least two. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Structure
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
variable {M : Finset (Finset (Fin n))}

def closedDiff (M : Finset (Finset (Fin n))) : Prop :=
  ∀ S∈M, ∀ T∈M, S≠T → diff S T∈M

lemma distinct_sum (z : Labels n) (h : ∀ S∈M, combine z S≠0) (hm : closedDiff M) :
    M.card ≤ 3 := by
  have hi : Set.InjOn (combine z) (↑M : Set (Finset (Fin n))) := by
    intro S hs T ht he
    by_contra hne
    have hh := h _ (hm S hs T ht hne)
    rw [combine_diff,he,self_cancel] at hh
    exact hh rfl
  have ht : M.image (combine z) ⊆ univ.erase 0 := by
    intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨h S hs,mem_univ _⟩
  rw [← card_image_of_injOn hi]
  refine (card_le_card ht).trans ?_
  decide +kernel

theorem transverse_flat (hn : 2≤n) (hc : ¬3∣connectingCount G)
    (hm : closedDiff M) (p : Rule n) (hr : ∀ S∈M, ∃ i, S=testSet G p i) :
    M.card ≤ 3 := by
  obtain ⟨z,hz⟩ := all_choices hn hc p
  refine distinct_sum z ?_ hm
  intro S hs
  obtain ⟨i,rfl⟩ := hr _ hs
  exact hz i

lemma open_not_closed (G : SimpleGraph (Fin n)) (a b : Fin n) :
    G.neighborFinset a ≠ insert b (G.neighborFinset b) := by
  intro he
  have hb : b∈G.neighborFinset a := he.symm ▸ mem_insert_self _ _
  have ha : a∈G.neighborFinset b := (mem_neighborFinset _ _ _).mpr
    ((mem_neighborFinset _ _ _).mp hb).symm
  have hx : a∈G.neighborFinset a := by rw [he];exact mem_insert_of_mem ha
  exact ((mem_neighborFinset _ _ _).mp hx).ne rfl

lemma sym_single {i : Fin n} (hi : i∉S) :
    diff S {i}=insert i S := by
  ext x
  simp only [diff,mem_sdiff,mem_insert,mem_union,mem_inter,mem_singleton]
  grind

theorem open_flat (hn : 2≤n) (hc : ¬3∣connectingCount G) (hm : closedDiff M)
    (he : ∅∉M) (hr : ∀ S∈M, ∃ i, S={i} ∨ S=G.neighborFinset i) : M.card ≤3 := by
  let p : Rule n := fun i => if {i}∈M then 0 else 1
  refine transverse_flat hn hc hm p ?_
  intro S hs
  obtain ⟨i,hi|hi⟩ := hr S hs
  · subst S;exact ⟨i,by simp [testSet,p,hs]⟩
  subst S
  have h0 : i∉G.neighborFinset i := by simp
  by_cases ht : {i}∈M
  · have hx := hm _ hs _ ht (fun h => h0 (by rw [h];simp))
    rw [sym_single h0] at hx
    obtain ⟨j,hj|hj⟩ := hr _ hx
    · have h1 : (G.neighborFinset i).card ≠0 := fun h =>
        he ((card_eq_zero.mp h) ▸ hs)
      have h2 := congrArg Finset.card hj
      rw [card_insert_of_notMem h0,card_singleton] at h2
      omega
    exact (open_not_closed G j i hj.symm).elim
  exact ⟨i,by simp [testSet,p,ht]⟩

lemma sym_closed {i : Fin n} (hi : i∉S) :
    diff (insert i S) {i}=S := by
  ext x
  simp only [diff,mem_sdiff,mem_insert,mem_union,mem_inter,mem_singleton]
  grind

theorem closed_flat (hn : 3≤n) (hg : IsHalfConnected G) (hm : closedDiff M)
    (hr : ∀ S∈M, ∃ i, S={i} ∨ S=insert i (G.neighborFinset i)) : M.card ≤3 := by
  let p : Rule n := fun i => if {i}∈M then 0 else 2
  refine transverse_flat (by omega) (half_nonzero hg) hm p ?_
  intro S hs
  obtain ⟨i,hi|hi⟩ := hr S hs
  · subst S;exact ⟨i,by simp [testSet,p,hs]⟩
  subst S
  have h0 : i∉G.neighborFinset i := by simp
  have hd := half_min_deg_ge_two hn hg i
  rw [← card_neighborFinset_eq_degree] at hd
  by_cases ht : {i}∈M
  · have hne : insert i (G.neighborFinset i) ≠ ({i}:Finset (Fin n)) := by
      intro e
      have h := congrArg Finset.card e
      rw [card_insert_of_notMem h0,card_singleton] at h
      omega
    have hx := hm _ hs _ ht hne
    rw [sym_closed h0] at hx
    obtain ⟨j,hj|hj⟩ := hr _ hx
    · rw [hj,card_singleton] at hd
      omega
    exact (open_not_closed G i j hj).elim
  exact ⟨i,by simp [testSet,p,ht]⟩

#print axioms transverse_flat
#print axioms open_flat
#print axioms closed_flat
end OMA.S_half_connected_spanning_subgraphs.Phase
