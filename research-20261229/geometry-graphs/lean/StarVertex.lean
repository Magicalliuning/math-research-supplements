import CutRatioStrict
import FanIdentity

/-! Add a single new vertex (index 0) with exactly the prescribed
old neighbours. The old vertex i is sent to i.succ. -/
noncomputable section
open SimpleGraph Finset FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {G H : Graph n} {A B : Finset (Fin n)}

def starAdj (G : Graph n) (A : Finset (Fin n)) (i j : Fin (n+1)) : Prop :=
  Fin.cases (motive := fun _ : Fin (n+1) => Prop) (Fin.cases (motive := fun _ : Fin (n+1) => Prop) False (fun y => y ∈ A) j)
    (fun x => Fin.cases (motive := fun _ : Fin (n+1) => Prop) (x ∈ A) (G.Adj x) j) i

def addVertex (G : Graph n) (A : Finset (Fin n)) : Graph (n+1) where
  Adj := starAdj G A
  symm := by
    constructor
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [starAdj]
    exact fun h => h.symm
  loopless := by
    constructor
    intro i
    induction i using Fin.cases <;> simp [starAdj]

@[simp] lemma star_zero {v : Fin n} : (addVertex G A).Adj 0 v.succ ↔ v ∈ A := by
  simp [addVertex,starAdj]
@[simp] lemma zero_star {v : Fin n} : (addVertex G A).Adj v.succ 0 ↔ v ∈ A := by
  simp [addVertex,starAdj]
@[simp] lemma star_old {i j : Fin n} : (addVertex G A).Adj i.succ j.succ ↔ G.Adj i j := by
  simp [addVertex,starAdj]

lemma star_le : addVertex H B ≤ addVertex G A ↔ H ≤ G ∧ B ⊆ A := by
  constructor
  · exact fun h => ⟨fun _ _ he => star_old.mp (h (star_old.mpr he)),
      fun _ hi => star_zero.mp (h (star_zero.mpr hi))⟩
  rintro ⟨hh,hb⟩ i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact fun h => False.elim (h.ne rfl)
  · exact fun h => star_zero.mpr (hb (star_zero.mp h))
  · exact fun h => zero_star.mpr (hb (zero_star.mp h))
  exact fun h => star_old.mpr (hh (star_old.mp h))

lemma star_inj : addVertex H B = addVertex G A ↔ H = G ∧ B = A := by
  rw [le_antisymm_iff,star_le,star_le]
  exact ⟨fun h => ⟨le_antisymm h.1.1 h.2.1,Subset.antisymm h.1.2 h.2.2⟩,
    by rintro ⟨rfl,rfl⟩; exact ⟨⟨le_rfl,Subset.rfl⟩,⟨le_rfl,Subset.rfl⟩⟩⟩

lemma star_surj (K : Graph (n+1)) : ∃ H B, addVertex H B = K := by
  refine ⟨K.comap Fin.succ, {i ∈ (univ : Finset (Fin n)) | K.Adj 0 (Fin.succ i)},?_⟩
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · simp
  · simp
  · simp [adj_comm]
  exact star_old

def serves (H : Graph n) (B : Finset (Fin n)) := ∀ i, ∃ j ∈ B, H.Reachable j i

lemma star_connected : (addVertex H B).Connected ↔ serves H B := by
  constructor
  · intro hc
    let P := Fin.cases (motive := fun _ : Fin (n+1) => Prop) True
      (fun i => ∃ j ∈ B, H.Reachable j i)
    have hp : ∀ i j, (addVertex H B).Adj i j → (P i ↔ P j) := by
      intro i j he
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact Iff.rfl
      · rename_i j
        simp only [P,Fin.cases_zero,Fin.cases_succ,true_iff]
        exact ⟨j,star_zero.mp he,Reachable.refl _⟩
      · rename_i i
        simp only [P,Fin.cases_zero,Fin.cases_succ,iff_true]
        exact ⟨i,zero_star.mp he,Reachable.refl _⟩
      have hr := (star_old.mp he).reachable
      simp only [P,Fin.cases_succ]
      exact ⟨fun ⟨k,hk,h⟩ => ⟨k,hk,h.trans hr⟩,
        fun ⟨k,hk,h⟩ => ⟨k,hk,h.trans hr.symm⟩⟩
    intro i
    simpa [P] using (propagate hc P hp 0 i.succ).mp (by simp [P])
  intro hs
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0,?_⟩
  intro i
  induction i using Fin.cases
  · exact Reachable.refl _
  rename_i i
  obtain ⟨j,hj,hr⟩ := hs i
  exact (star_zero.mpr hj).reachable.trans (hr.map
    (show H →g addVertex H B from ⟨Fin.succ,fun h => star_old.mpr h⟩))

#print axioms star_surj
#print axioms star_connected
end OMA.S_half_connected_spanning_subgraphs.CutFlower
