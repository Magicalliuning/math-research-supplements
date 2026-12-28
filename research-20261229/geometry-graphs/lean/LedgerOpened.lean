import LedgerProof

/-! The charge has an open-state interpretation counting deletions of a bridge. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n} {e : Sym2 (Fin n)}

def breaks (e : Sym2 (Fin n)) (X : Edges n) := (g X).Connected ∧ ¬(g (X.erase e)).Connected

def bridges (R X : Edges n) := (R.filter fun e => breaks e X).card

lemma bridge_bit (s : Fin n) (he : e ∈ R) (hw : e ∉ W) :
    avg R W (mark (breaks e)) = -jump R W (level components 1) e := by
  have hne (x) (hx : x ∈ (R.erase e).powerset) : e ∉ W ∪ x :=
    fun h => notMem_erase _ _ (mem_powerset.mp hx ((mem_union.mp h).resolve_left hw))
  have h0 : avg (R.erase e) W (mark (breaks e)) = 0 := by
    rw [avg,sum_eq_zero,zero_div]
    intro x hx
    simp [mark,breaks,erase_eq_of_notMem (hne x hx)]
  have h1 : avg (R.erase e) (insert e W) (mark (breaks e)) =
      avg (R.erase e) (insert e W) (level components 1) -
      avg (R.erase e) W (level components 1) := by
    unfold avg
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro x hx
    simp only [level,mark,insert_union,one_region s,breaks,erase_insert (hne x hx)]
    by_cases h : (g (W ∪ x)).Connected
    · simp [h,h.mono (grow (subset_insert e _))]
    simp [h]
  have ha := FairCube.split W (mark (breaks e)) he
  rw [h0,h1] at ha
  rw [jump,← forced W _ he]
  linarith only [ha,FairCube.split W (level components 1) he]

theorem bridge_identity (s : Fin n) (hd : Disjoint W R) :
    avg R W (fun X => (bridges R X:ℝ)) = influence R W := by
  have hx : influence R W = ∑ e ∈ R, avg R W (mark (breaks e)) := by
    unfold influence total
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun e he => (bridge_bit s he
        (fun hm => Finset.disjoint_left.mp hd hm he)).symm)
  rw [hx]
  simp only [avg,div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  congr 1
  exact sum_congr rfl (fun x _ => by simp only [mark,sum_boole,bridges])

#print axioms bridge_identity

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
