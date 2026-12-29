import Lift
/-!
Denewade 2.27 throughout c ≤ 2n.
Liuning Peng with OpenAI Codex. The positive grouping and length
repair follow the board arguments of @Alex-Bouchet, especially
#3261366, #3261370 and #3262445. See the accompanying note.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace Savings
open PositiveBlocks (band Down)
variable {n k m c : ℕ}

lemma moments (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (k+1+1), y i = n*m)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    let H := band k (fun i => y (i+1))
    H.card + y 1 + y 0 = n*m ∧ weight H + y 1 = c*m := by
  intro H
  have first := (PositiveBlocks.mass_total (k+1) y).trans mass
  have second := (PositiveBlocks.weight_total (k+1) y).trans wt
  rw [← stock,Multiset.card_add,decode_size,Multiset.card_replicate] at first
  rw [← stock,Multiset.sum_add,decode_weight,Multiset.sum_replicate,smul_eq_mul,mul_one] at second
  exact ⟨first,second⟩

lemma reassemble (y : ℕ → ℕ) (P : Pool)
    (hp : P.card=m) (eq : P.sum=band k (fun i => y (i+1)))
    (ok : ∀ A ∈ P, Legal c A) (saves : ∀ A ∈ P, c-n ≤ A.sum)
    (mass : P.sum.card + y 1 + y 0 = n*m) (wt : weight P.sum + y 1 = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n (k+1) c (B i)) ∧
      ∑ i, B i = countMultiset (k+1) y := by
  obtain ⟨f,e,hf⟩ := enumerate hp
  let a := fun i => c-weight (f i)
  let b := fun i => n-((f i).card + a i)
  have sumA : (∑ i, a i) = y 1 := by
    have h : weight P.sum + ∑ i, a i = c*m := by
      rw [← e,weight,Multiset.sum_sum,Multiset.card_sum,← sum_add_distrib,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, c := by
          exact sum_congr rfl fun i _ => Nat.add_sub_of_le (ok _ (hf i)).cap
        _ = _ := by simp [mul_comm]
    exact Nat.add_left_cancel (h.trans wt.symm)
  have le (i) : (f i).card + a i ≤ n := by
    have h := saves _ (hf i)
    have w := (ok _ (hf i)).cap
    dsimp [a,weight] at *
    omega
  have sumB : ∑ i, b i = y 0 := by
    have h : P.sum.card + (∑ i, a i) + (∑ i, b i) = n*m := by
      rw [← e,Multiset.card_sum,← sum_add_distrib,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.add_sub_of_le (le i)
        _ = _ := by simp [mul_comm]
    rw [sumA] at h
    exact Nat.add_left_cancel (h.trans mass.symm)
  let B := fun i => decode (f i) + Multiset.replicate (a i) 1 + Multiset.replicate (b i) 0
  have pool : ∑ i, B i = countMultiset (k+1) y := by
    simp only [B,sum_add_distrib,← map_sum,Fill.pool,e,eq,sumA,sumB,stock]
    exact (PositiveBlocks.split _ _).symm
  refine ⟨B,fun i => ⟨?_,?_,?_⟩,pool⟩
  · simp only [B,Multiset.card_add,Multiset.card_replicate,decode_size]
    exact Nat.add_sub_of_le (le i)
  · intro v hv
    have mem : v ∈ countMultiset (k+1) y := by
      rw [← pool]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
    obtain ⟨j,hj,he⟩ := Multiset.mem_sum.mp mem
    rw [(Multiset.mem_replicate.mp he).2]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  · simp only [B,Multiset.sum_add,decode_weight,Multiset.sum_replicate,smul_eq_mul,
      mul_one,mul_zero,add_zero]
    exact Nat.add_sub_of_le (ok _ (hf i)).cap

lemma intermediate {n k m c : ℕ} (hk : k+1 ≤ c) (nc : n < c) (cn : c ≤ 2*n)
    (y : ℕ → ℕ) (hy : ∀ i, i < k+1 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+1+1), y i = n*m)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n (k+1) c (B i)) ∧
      ∑ i, B i = countMultiset (k+1) y := by
  obtain ⟨R,hR,r,ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
  obtain ⟨P,hp,e,best⟩ := minimize (c-n) R ok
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
  have avg : 2*(c+(c-n))*P.card ≤ charge raw P.sum := by
    have h1 := hy 0 (by omega)
    rw [raw_total,card]
    have h := H.2
    unfold weight at h
    have a := H.1
    have w : (c-n)*m+n*m = c*m := by rw [← Nat.add_mul,Nat.sub_add_cancel nc.le]
    nlinarith only [h1,h,a,w]
  refine reassemble y P card cover best.ok (no_loss (by omega) best ?_) H.1 H.2
  intro u
  apply le_trans avg
  rw [cover]
  exact price_all (by omega) (by omega) down u

theorem twice :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → c ≤ 2*n →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hk cn y hy mass wt
  rcases le_or_gt c n with h|h
  · exact PositiveBlocks.all_long_rows n K m c hn hK hm hk h y hy mass wt
  · cases K with
    | zero => omega
    | succ k => exact intermediate hk h cn y hy mass wt
end Savings
