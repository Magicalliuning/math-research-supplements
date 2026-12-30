import Incident

/-! Degree comparisons from undecorated edge lists. Avoid repeated
construction of finite sets inside the kernel reduction. -/
open SimpleGraph Finset
namespace OMA.S_half_connected_spanning_subgraphs.RootDP

variable {n k : ℕ}

def send (f : Fin k ↪ Fin n) (L : List (Fin k × Fin k)) :=
  L.map fun (p : Fin k × Fin k) => (f p.1, f p.2)

lemma lift_to_list (f : Fin k ↪ Fin n) (L : List (Fin k × Fin k)) :
    liftList f L.toFinset = (send f L).toFinset := by
  ext p
  simp [liftList, send]

lemma merge_lists (L R : List (Fin n × Fin n)) :
    L.toFinset ∪ R.toFinset = (L ++ R).toFinset := by
  ext p
  simp

def sees (L : List (Fin n × Fin n)) (i j : Fin n) : Bool :=
  decide (i ≠ j) && (L.contains (i,j) || L.contains (j,i))

def degreeFast (L : List (Fin n × Fin n)) (i : Fin n) :=
  ((List.finRange n).filter (sees L i)).length

def incidentFast (L : List (Fin n × Fin n)) (i : Fin n) (d : ℕ) :=
  ((List.finRange n).filter (fun j => sees L i j && (degreeFast L j == d))).length

private lemma count_bool (p : Fin n → Bool) :
    ((List.finRange n).filter p).length =
      (univ.filter fun j => p j = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  congr 1
  ext j
  simp

lemma degree_fast (L : List (Fin n × Fin n)) (i : Fin n) :
    valency (listed L.toFinset) i = degreeFast L i := by
  rw [valency_listed, degreeFast, count_bool]
  unfold degreeList
  congr 1
  ext j
  simp [sees]

lemma incident_fast (L : List (Fin n × Fin n)) (i : Fin n) (d : ℕ) :
    incident (listed L.toFinset) i d = incidentFast L i d := by
  rw [incident_listed, incidentFast, count_bool]
  unfold incidentList
  congr 1
  ext j
  simp only [← degree_fast, valency_listed]
  simp [sees]

#print axioms degree_fast
#print axioms incident_fast

end OMA.S_half_connected_spanning_subgraphs.RootDP
