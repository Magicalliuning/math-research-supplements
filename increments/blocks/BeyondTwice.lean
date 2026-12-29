import OneUnit
import Twice
import Inventory

/-!
An unbounded case one step past c=2n.
Liuning Peng with OpenAI Codex, based on the length-repair method of
@Alex-Bouchet, especially notes 3264765 and 3265117.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace Savings.Odd
open PositiveBlocks (band Down)
variable {c s k m n : ℕ} {P : Pool}

def tall : Bag →+ ℕ :=
  { toFun := fun A => (A.filter (fun v => 2 ≤ v)).card
    map_zero' := by simp
    map_add' := by intros; simp [Multiset.filter_add] }

lemma tall_total (k : ℕ) (y : ℕ → ℕ) :
    tall (band (k+1) (fun v => y (v+1))) = (Fill.high k y).card := by
  rw [band,sum_range_succ',map_add,map_sum,Fill.high_card]
  have zero : tall (Multiset.replicate (y (0+1+1)) (0+1)) = 0 := by
    change ((Multiset.replicate (y 2) 1).filter (fun v : ℕ => 2 ≤ v)).card = 0
    simp [Multiset.mem_replicate]
  rw [zero,add_zero]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (y (i+1+1+1)) (i+1+1)).filter (fun v => 2 ≤ v)).card = _
  rw [Multiset.filter_eq_self.mpr (by
    intro x hx; have := (Multiset.mem_replicate.mp hx).2; omega),Multiset.card_replicate]
  rw [show i+1+1+1=3+i by omega]

lemma contains_pair (h : P.card < tall P.sum) :
    ∃ p q R, p ::ₘ q ::ₘ R ∈ P ∧ 2 ≤ p ∧ p ≤ q := by
  have ex : ∃ A ∈ P, 2 ≤ tall A := by
    by_contra! bad
    have le : tall P.sum ≤ P.card := by
      clear h
      induction P using Multiset.induction_on with
      | empty => simp
      | cons A P ih =>
        have := bad A (by simp)
        have := ih (fun B h => bad B (by simp [h]))
        rw [Multiset.card_cons,Multiset.sum_cons,map_add]
        omega
    omega
  obtain ⟨A,ha,size⟩ := ex
  have take (B : Bag) (sz : 1 ≤ tall B) : ∃ p ∈ B, 2 ≤ p := by
    obtain ⟨p,hp⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < (B.filter (fun v => 2 ≤ v)).card from sz)
    exact ⟨p,Multiset.mem_filter.mp hp⟩
  obtain ⟨p,hp,pp⟩ := take A (by omega)
  obtain ⟨B,e⟩ := Multiset.exists_cons_of_mem hp
  have sm : 1 ≤ tall B := by
    have one : tall {p} = 1 := by
      change ((p ::ₘ (0 : Bag)).filter (fun v => 2 ≤ v)).card = 1
      rw [Multiset.filter_cons,if_pos pp];simp
    rw [e,← Multiset.singleton_add,map_add,one] at size; omega
  obtain ⟨q,hq,pq⟩ := take B sm
  obtain ⟨R,f⟩ := Multiset.exists_cons_of_mem hq
  rw [e,f] at ha
  rcases le_total p q with le|le
  · exact ⟨p,q,R,ha,pp,le⟩
  · rw [Multiset.cons_swap] at ha
    exact ⟨q,p,R,ha,pq,le⟩

lemma optimal (hs : 128 ≤ s) (cs : c+1=2*s) (h : Best c s P) (many : P.card < tall P.sum)
    (avg : ∀ u, (6*s-2)*P.card ≤ charge (fee s u) P.sum) :
    ∀ B ∈ P, s ≤ B.sum := by
  intro B hb
  by_contra! bad
  have small : c-weight B < 2 := lt_of_not_ge fun enough => no_regular hs cs h avg hb bad enough
  have eq := exceptional cs (h.ok B hb).pos bad small
  rw [eq] at hb
  obtain ⟨p,q,R,hR,pp,pq⟩ := contains_pair many
  obtain ⟨Q,hq,card,cover,X,hx,bx,units⟩ := escape cs h hb hR pp pq
  exact no_regular hs cs hq (fun u => by rw [card,cover];exact avg u) hx bx units

lemma dense (hn : 127 ≤ n) (hk : k+2 ≤ c) (cn : c=2*n+1)
    (y : ℕ → ℕ) (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) (many : m < (Fill.high k y).card) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n (k+2) c (B i)) ∧
      ∑ i, B i = countMultiset (k+2) y := by
  obtain ⟨R,hR,r,ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
  obtain ⟨P,hp,e,best⟩ := minimize (c-n) R ok
  have card := hp.trans hR
  have cover := e.trans r
  have H := moments y mass wt
  rw [← cover] at H
  have down : Down (k+1) (fun i => y (i+1)) := by
    intro i j _ ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (hy (j+1) (by omega)).trans (ih (by omega))
  have avg : (6*(c-n)-2)*P.card ≤ charge raw P.sum := by
    have h1 := hy 0 (by omega)
    rw [raw_total,card,show 6*(c-n)-2 = 2*(c+(c-n)) by omega]
    have h := H.2
    unfold weight at h
    have a := H.1
    have w : (c-n)*m+n*m = c*m := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    nlinarith only [h1,h,a,w]
  refine reassemble y P card cover best.ok (optimal (by omega) (by omega) best ?_ ?_) H.1 H.2
  · rw [card,cover,tall_total]; exact many
  · intro u
    apply le_trans avg
    rw [cover]
    exact price_all (c:=c) (by omega) (by omega) (by omega) down u

theorem one_more :
    ∀ n K m c : ℕ, 127 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → c ≤ 2*n+1 →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hk cn y hy mass wt
  rcases le_or_gt c (2*n) with h|h
  · exact twice n K m c (by omega) hK hm hk h y hy mass wt
  obtain _|_|k := K
  · omega
  · exact Fill.binary hm y mass wt
  · rcases le_or_gt (Fill.high k y).card m with few|many
    · exact Fill.sparse (by omega) hm hk y hy mass wt few
    · exact dense hn hk (by omega) y hy mass wt many
end Savings.Odd
