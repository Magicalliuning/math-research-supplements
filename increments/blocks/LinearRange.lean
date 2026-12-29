import LinearThreeWay
import Twice

/-!
Uniform extension for 63*(c−2n) ≤ n, with natural subtraction.
Liuning Peng with OpenAI Codex, following the paper route of
@Alex-Bouchet #3265117. No certificate or numerical premise.
-/
namespace Savings.Linear
open PositiveBlocks (band Down)
open Finset OMA.S_finance_monotone_count_vector_blocks

lemma count_index (v k : ℕ) (pv : 1 ≤ v) (y : ℕ → ℕ) :
    Multiset.count v (band k (fun i => y (i+1))) =
    if v ≤ k then y (v+1) else 0 := by
  let L : Bag →+ ℕ := {
    toFun := Multiset.count v
    map_zero' := by simp
    map_add' := by intros; simp }
  have rep (i) : L (Multiset.replicate (y (i+1+1)) (i+1)) =
      if i+1=v then y (i+1+1) else 0 := Multiset.count_replicate v (i+1) _
  have e (i : ℕ) : i+1=v ↔ i=v-1 := by omega
  change L (band k (fun i => y (i+1))) = _
  simp only [band,map_sum,rep,e,sum_ite_eq',mem_range]
  rw [Nat.sub_add_cancel pv]
  split_ifs <;> first | rfl | omega

lemma total_units {c s : ℕ} {P : Pool} (h : Best c s P) :
    amount c P + weight P.sum = c*P.card := by
  have legal := h.ok
  clear h
  induction P using Multiset.induction_on with
  | empty => simp [amount,weight]
  | cons X P ih =>
    have le := (legal X (by simp)).cap
    have l := ih (fun Y hy => legal Y (by simp [hy]))
    have e : amount c (X ::ₘ P) = units c X + amount c P := by simp [amount]
    rw [e,Multiset.sum_cons,weight_add,Multiset.card_cons,Nat.mul_succ]
    unfold units;omega

lemma extra_range {k m n c b : ℕ} (hk : k+1 ≤ c) (pb : 1 ≤ b)
    (cs : c=2*n+b) (hs : 63*b ≤ n)
    (y : ℕ → ℕ) (hy : ∀ i, i < k+1 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+1+1), y i = n*m)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n (k+1) c (B i)) ∧
      ∑ i, B i = countMultiset (k+1) y := by
  let s := c-n
  have rel : c+b=2*s := by dsimp [s];omega
  have size : 64*b ≤ s := by omega
  obtain ⟨R,hR,r,ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
  obtain ⟨P,hp,e,best⟩ := minimize s R ok
  have card := hp.trans hR
  have cover := e.trans r
  have H := moments y mass wt
  rw [← cover] at H
  have down : Down k (fun i => y (i+1)) := by
    intro i j _ ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (hy (j+1) (by omega)).trans (ih (by omega))
  have h1 : y 1 ≤ y 0 := hy 0 (by omega)
  have tw : P.sum.count 1 ≤ y 1 := by
    rw [cover,count_index _ _ le_rfl]
    split
    · next hk => exact hy 1 (by omega)
    · omega
  have high : P.sum.count (c-2) ≤ P.sum.count (c-3) := by
    rw [cover,count_index (c-2) k (by omega),count_index (c-3) k (by omega)]
    split
    · next le =>
      rw [if_pos (by omega),show c-2+1=(c-3+1)+1 by omega]
      exact hy _ (by omega)
    · omega
  have w : s*m+n*m = c*m := by unfold s;rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have m1 := H.1
  have m2 := H.2
  unfold weight at m2
  have avg : (6*s-2*b)*P.card ≤ charge raw P.sum := by
    rw [raw_total,card,show 6*s-2*b = 2*(c+s) by omega]
    nlinarith only [h1,m1,m2,w]
  have big : s*P.card ≤ charge (pay s b) P.sum := by
    apply le_trans (b:=charge index P.sum)
    · have eq := idx P.sum
      rw [card];omega
    · rw [cover]
      exact pay_all pb rel (by omega) down
  have units := total_units best
  rw [card] at units
  refine reassemble y P card cover best.ok (growing_repair pb size rel best ?_ big ?_ high)
    H.1 H.2
  · intro u
    apply le_trans avg
    rw [cover]
    exact price_all pb size rel (by omega) down u
  · have : y 1=amount c P := by have := H.2;omega
    exact tw.trans_eq this

theorem growing :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → 63*(c-2*n) ≤ n →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hk cn y hy mass wt
  rcases le_or_gt c (2*n) with h|h
  · exact twice n K m c hn hK hm hk h y hy mass wt
  cases K with
  | zero => omega
  | succ k => exact extra_range hk (b:=c-2*n) (by omega) (by omega) cn y hy mass wt
end Savings.Linear
