import LedgerStep

/-! The pivotal mass of each edge is bounded below by the cost of hitting any active cut containing it. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

open BitEntropy
variable {n : ℕ} {R W : Edges n} {S : Set (Fin n)} {e : Sym2 (Fin n)}

lemma conn_count (s : Fin n) (R W : Edges n) :
    conn R W = cnt R W success / 2^R.card := by
  have he : (fun X : Edges n => components X ≤ 1) = success :=
    funext fun X => propext (one_region s X)
  rw [conn,level,avg_mark,he]

def localI (R W : Edges n) (S : Set (Fin n)) : ℝ :=
  ∑ e ∈ cut R S, -jump R W (level components 1) e

lemma edge_price (s : Fin n) (hd : Disjoint W R) (hS : stable W S)
    (he : e ∈ cut R S) :
    conn R W ≤ (2^(cut R S).card-1) * -jump R W (level components 1) e := by
  obtain ⟨hr,ht⟩ := mem_inter.mp he
  have hp := controller (cut_rules s) ht (notMem_erase e R) hS.away
      (hd.mono_right (erase_subset _ _))
  have hh : (R.erase e ∩ allcross S) = (cut R S).erase e := by
    ext a
    simp [cut]
  rw [insert_erase hr,hh,card_erase_add_one he] at hp
  have hz : cnt R W (pivot success e) = cnt (R.erase e) W (pivot success e) := by
    have h0 : cnt (R.erase e) (insert e W) (pivot success e) = 0 := by
      apply cnt_zero
      intro x _ hx
      apply hx.1
      simpa [insert_union] using hx.2
    have ha := cnt_split W (notMem_erase e R) (pivot success e)
    rwa [insert_erase hr,h0,add_zero] at ha
  have hδ : -jump R W (level components 1) e = cnt (R.erase e) W (pivot success e) / 2^R.card := by
    change -(conn R W - conn R (insert e W)) = _
    rw [conn_count s,conn_count s,neg_sub,← sub_div,← hz]
    exact congrArg (· / 2^R.card) (delta (cut_rules s).mono R W e)
  rw [hδ,conn_count s,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hp (by positivity)

lemma cut_price (s : Fin n) (hd : Disjoint W R) (hS : stable W S) :
    (cut R S).card * conn R W ≤ (2^(cut R S).card-1) * localI R W S := by
  have hh := sum_le_sum (fun e he => edge_price s hd hS (e := e) he)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  exact hh

lemma localI_nonneg (s : Fin n) (R W : Edges n) (S : Set (Fin n)) :
    0 ≤ localI R W S :=
  sum_nonneg fun _ he => ((region_law s).layer_jump 1 W (mem_inter.mp he).1).1

#print axioms cut_price

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
