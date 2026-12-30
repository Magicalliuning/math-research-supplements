import MatchingJoin
import PairRows

namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Stars Joins Bundle MatchingJoin
open scoped Classical
variable {r t : ℕ}

lemma match_left (G : SimpleGraph (Fin r)) (i : Fin t) (v : Fin (r+2*t))
    (h : (joinMatching G t).Adj (matchL r t i) v) :
    (∃ j,old r (2*t) j=v) ∨ v=matchR r t i := by
  rcases h with he|he
  · obtain ⟨j,_,hj⟩ := (adj_tip G _ ⟨2*i.val,by omega⟩ v).mp he
    exact Or.inl ⟨j,hj⟩
  obtain ⟨j,_,hj|hj⟩ := at_link he
  · have e := congrArg Fin.val ((tip r (2*t)).injective hj.1)
    dsimp only at e
    have hij : i=j := Fin.ext (by omega)
    exact Or.inr (hij.symm ▸ hj.2)
  have e := congrArg Fin.val ((tip r (2*t)).injective hj.2)
  dsimp only at e
  omega

lemma match_right (G : SimpleGraph (Fin r)) (i : Fin t) (v : Fin (r+2*t))
    (h : (joinMatching G t).Adj (matchR r t i) v) :
    (∃ j,old r (2*t) j=v) ∨ v=matchL r t i := by
  rcases h with he|he
  · obtain ⟨j,_,hj⟩ := (adj_tip G _ ⟨2*i.val+1,by omega⟩ v).mp he
    exact Or.inl ⟨j,hj⟩
  obtain ⟨j,_,hj|hj⟩ := at_link he
  · have e := congrArg Fin.val ((tip r (2*t)).injective hj.1)
    dsimp only at e
    omega
  have e := congrArg Fin.val ((tip r (2*t)).injective hj.2)
  dsimp only at e
  have hij : i=j := Fin.ext (by omega)
  exact Or.inr (hij.symm ▸ hj.1)

lemma match_rows (G : SimpleGraph (Fin r)) (t : ℕ) :
    Rows (joinMatching G t) (old r (2*t)) (matchL r t) (matchR r t) where
  cover := by
    intro v
    obtain ⟨j|j,rfl⟩ := (finSumFinEquiv (m:=r) (n:=2*t)).surjective v
    · exact Or.inl ⟨j,rfl⟩
    let i : Fin t := ⟨j.val/2,by omega⟩
    refine Or.inr ⟨i,?_⟩
    change tip r (2*t) j=matchL r t i ∨ tip r (2*t) j=matchR r t i
    have h : j.val=2*i.val ∨ j.val=2*i.val+1 := by unfold i;dsimp;omega
    exact h.elim (fun e => .inl (congrArg _ (Fin.ext e))) (fun e => .inr (congrArg _ (Fin.ext e)))
  separate := by
    intro i j v hi hj
    rcases hi with rfl|rfl <;> rcases hj with h|h <;>
      have e := congrArg Fin.val ((tip r (2*t)).injective h) <;> dsimp only at e <;>
      exact Fin.ext (by omega)
  left := fun i j => Or.inl ((adj_tip G _ _ _).mpr ⟨j,mem_univ _,rfl⟩)
  right := fun i j => Or.inl ((adj_tip G _ _ _).mpr ⟨j,mem_univ _,rfl⟩)
  internal := fun i h => Or.inr (present (mem_univ i) h)
  fromLeft := match_left G
  fromRight := match_right G

lemma all_tips (G : SimpleGraph (Fin r)) (i : Fin r) (j : Fin (2*t)) :
    (joinMatching G t).Adj (old r (2*t) i) (tip r (2*t) j) :=
  Or.inl ((adj_tip G _ j _).mpr ⟨i,mem_univ _,rfl⟩).symm

#print axioms match_rows
end OMA.S_half_connected_spanning_subgraphs.Clone
