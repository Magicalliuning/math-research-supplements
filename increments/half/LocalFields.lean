import LocalComplement
import SevenSets

/-! Choose at each vertex one of the singleton, its open neighborhood,
and its closed neighborhood. Under local complementation the choices
are permuted within each triple. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {A B : Finset (Fin n)} {G : SimpleGraph (Fin n)}
variable {a i : Fin n}

abbrev Labels (n : ℕ) := Fin n → V

def combine (z : Labels n) (S : Finset (Fin n)) := ∑ j∈S,z j

noncomputable def fieldAt (G : SimpleGraph (Fin n)) (z : Labels n) (i : Fin n) :=
  combine z (G.neighborFinset i)

def change (z : Labels n) (a : Fin n) (x : V) : Labels n :=
  fun i => if i=a then z i+x else z i

lemma thrice : ∀ x y : V, x+y+y=x := by decide +kernel

lemma combine_diff (z : Labels n) (A B : Finset (Fin n)) :
    combine z (diff A B)=combine z A+combine z B := by
  have hs : A∩B ⊆ A∪B := inter_subset_left.trans subset_union_left
  have h1 : combine z (diff A B) + combine z (A∩B) = combine z (A∪B) := sum_sdiff hs
  have h2 : combine z (A∪B)+combine z (A∩B) = combine z A+combine z B := sum_union_inter
  rw [← h2,← h1,thrice]

lemma combine_skip (z : Labels n) (x : V) (h : a∉A) :
    combine (change z a x) A=combine z A := by
  apply sum_congr rfl
  intro j hj
  exact if_neg (fun (he : j=a) => h (he ▸ hj))

lemma combine_change (z : Labels n) (x : V) (h : a∈A) :
    combine (change z a x) A=combine z A+x := by
  have he (f : Labels n) : combine f A=combine f (A.erase a)+f a :=
    (sum_erase_add _ _ h).symm
  rw [he,he z,combine_skip z x (notMem_erase _ _),change,if_pos rfl,add_assoc]

lemma combine_erase (z : Labels n) (h : a∈A) :
    combine z (A.erase a) = combine z A+z a := by
  have he : combine z A=combine z (A.erase a)+z a := (sum_erase_add _ _ h).symm
  rw [he,thrice]

lemma neighbor_switch (hi : G.Adj a i) :
    (localAt G a).neighborFinset i =
      diff (G.neighborFinset i) ((G.neighborFinset a).erase i) := by
  ext j
  simp only [mem_neighborFinset,local_adj,diff,mem_sdiff,mem_union,mem_inter,mem_erase]
  grind

lemma neighbor_still (hi : ¬G.Adj a i) :
    (localAt G a).neighborFinset i = G.neighborFinset i := by
  ext j
  simp [local_adj,hi]

noncomputable def mutate (G : SimpleGraph (Fin n)) (a : Fin n) (z : Labels n) :=
  change z a (fieldAt G z a)

theorem field_change (G : SimpleGraph (Fin n)) (z : Labels n) (a i : Fin n) :
    fieldAt (localAt G a) (mutate G a z) i =
      if G.Adj a i then fieldAt G z i + z i else fieldAt G z i := by
  have h0 : a∉G.neighborFinset a := by simp
  unfold mutate
  by_cases hi : G.Adj a i
  · have he : a∈G.neighborFinset i := (mem_neighborFinset _ _ _).mpr hi.symm
    have hj : i∈G.neighborFinset a := (mem_neighborFinset _ _ _).mpr hi
    have hn : a∉(G.neighborFinset a).erase i := fun h => h0 (mem_erase.mp h).2
    rw [if_pos hi,fieldAt,neighbor_switch hi,combine_diff,combine_change _ _ he,
      combine_skip _ _ hn,combine_erase _ hj]
    change (fieldAt G z i+fieldAt G z a)+(fieldAt G z a+z i)=_
    rw [← add_assoc,thrice]
  rw [if_neg hi,fieldAt,neighbor_still hi]
  exact combine_skip _ _ (fun h => hi ((mem_neighborFinset _ _ _).mp h).symm)

#print axioms neighbor_switch
#print axioms field_change
end OMA.S_half_connected_spanning_subgraphs.Phase
