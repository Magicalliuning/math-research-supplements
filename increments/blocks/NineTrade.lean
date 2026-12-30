import NinePrice
import BeyondTwice
import ConditionalRepair

/-!
A two-price length repair for size four and sum nine.
Liuning Peng with OpenAI Codex, after @Alex-Bouchet's length argument
in note 3264765. The auxiliary price forces a donor with two twos.
-/
namespace Savings.Nine
open Finset PositiveBlocks
open _root_.Savings.Odd (twos exceptional escape substitute tall tall_total contains_pair)
variable {P : Pool} {A B D R : Bag}

lemma all_tight (h : Best 9 5 P) (v : B ∈ P) (bad : B.sum<5) (room : 2≤9-weight B)
    (A) (ha : A ∈ P) : Tight 5 A :=
  tight_of_ready (n:=4) h v bad (by decide) (.inl ⟨by decide,room⟩) A ha

lemma ready_with_two (h : Best 9 5 P) (v : B ∈ P) (bad : B.sum<5)
    (room : 2≤9-weight B) (two : 1 ∈ B)
    (avg : 28*P.card≤charge (price 9 5 false) P.sum) : False := by
  obtain ⟨D,hd,high⟩ := overcharged avg v (first_small (h.ok B v) bad)
  obtain ⟨a,R,rfl,pa,sa,tr⟩ := real_donor (h.ok _ hd) (all_tight h v bad room D hd) high
  obtain ⟨U,e⟩ := Multiset.exists_cons_of_mem two
  have ne : B ≠ a ::ₘ R := by
    intro r;rw [r,Multiset.sum_cons] at bad;omega
  have pu := (pos_cons.mp (e ▸ (h.ok _ v).pos : Pos (1 ::ₘ U))).2
  have pr := (pos_cons.mp (h.ok _ hd).pos).2
  have cap := (h.ok _ hd).cap
  rw [weight_cons] at cap
  rw [e,weight_cons] at room
  have g1 : Legal 9 (a ::ₘ U) := ⟨pos_cons.mpr ⟨by omega,pu⟩,by rw [weight_cons];omega⟩
  have g2 : Legal 9 (1 ::ₘ R) := ⟨pos_cons.mpr ⟨by omega,pr⟩,by rw [weight_cons];omega⟩
  have same : a ::ₘ U + (1 ::ₘ R) = B + (a ::ₘ R) := by
    rw [e];simp only [← Multiset.singleton_add];ac_rfl
  have diff : loss 5 (a ::ₘ U)+loss 5 (1 ::ₘ R) < loss 5 B+loss 5 (a ::ₘ R) := by
    rw [e,Multiset.sum_cons] at bad
    simp only [loss,e,Multiset.sum_cons];omega
  obtain ⟨_,_,_,_,_,no⟩ := substitute h v hd ne g1 g2 same diff.le
  exact diff.ne no

lemma ready (h : Best 9 5 P) (v : B ∈ P) (bad : B.sum<5) (room : 2≤9-weight B)
    (avg : 28*P.card≤charge (price 9 5 false) P.sum)
    (avg₂ : 28*P.card≤charge second P.sum) : False := by
  by_cases two : 1 ∈ B
  · exact ready_with_two h v bad room two avg
  have none := Multiset.count_eq_zero.mpr two
  obtain ⟨D,hd,large⟩ := overcharged avg₂ v (second_small (h.ok _ v).pos bad (by omega))
  have cd := twos_forced (h.ok _ hd).pos (all_tight h v bad room D hd) large
  have ne : D≠B := by intro e;rw [e] at cd;omega
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (show 0<D.count 1 by omega))
  have cr : 1∈R := by
    rw [e,Multiset.count_cons] at cd;simp at cd
    exact Multiset.count_pos.mp (by omega)
  have cp := (h.ok _ hd).cap
  have pp := (h.ok _ hd).pos
  rw [e,pos_cons] at pp
  rw [e,weight_cons] at cp
  have g1 : Legal 9 R := ⟨pp.2,by omega⟩
  have g2 : Legal 9 (1 ::ₘ B) := ⟨pos_cons.mpr ⟨by omega,(h.ok _ v).pos⟩,by rw [weight_cons];omega⟩
  have same : R + (1 ::ₘ B) = D+B := by rw [e,Multiset.add_cons,Multiset.cons_add]
  have le : loss 5 R+loss 5 (1 ::ₘ B) ≤ loss 5 D+loss 5 B := by
    simp only [e,loss,Multiset.sum_cons];omega
  obtain ⟨Q,best,mem,card,cover,eq⟩ := substitute h hd v ne g1 g2 same le
  simp only [e,loss,Multiset.sum_cons] at eq
  exact ready_with_two best mem (by omega) (by omega) cr (by rw [card,cover];exact avg)

lemma optimum (h : Best 9 5 P) (many : P.card<tall P.sum)
    (avg : 28*P.card≤charge (price 9 5 false) P.sum)
    (avg₂ : 28*P.card≤charge second P.sum) : ∀ B ∈ P, 5 ≤ B.sum := by
  intro B v
  by_contra! bad
  by_cases room : 2 ≤ 9-weight B
  · exact ready h v bad room avg avg₂
  have e := exceptional (c:=9) (s:=5) (by decide) (h.ok _ v).pos bad (by omega)
  rw [e] at v
  obtain ⟨p,q,R,d,pp,pq⟩ := contains_pair many
  obtain ⟨Q,bq,card,cover,A,ha,ba,u⟩ := escape (s:=5) (by decide) h v d pp pq
  exact ready bq ha ba u (by rw [card,cover];exact avg) (by rw [card,cover];exact avg₂)

open OMA.S_finance_monotone_count_vector_blocks
lemma dense {k m : ℕ} (hk : k+2≤9) (y : ℕ → ℕ)
    (hy : ∀ i, i<k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = 4*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = 9*m) (many : m < (Fill.high k y).card) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock 4 (k+2) 9 (B i)) ∧
      ∑ i, B i = countMultiset (k+2) y := by
  obtain ⟨R,hR,r,ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
  obtain ⟨P,hp,e,best⟩ := minimize 5 R ok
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
  have av : 28*P.card ≤ charge raw P.sum := by
    have h1 : y 1 ≤ y 0 := hy 0 (by omega)
    rw [raw_total,card]
    have m1 : P.sum.card+y 1+y 0=4*m := H.1
    have m2 : weight P.sum+y 1=9*m := H.2
    unfold weight at m2
    omega
  refine reassemble y P card cover best.ok (optimum best ?_ ?_ ?_) H.1 H.2
  · rw [card,cover,tall_total];exact many
  · apply le_trans av;rw [cover];exact price_all (by decide) (by omega) down false
  · apply le_trans av;rw [cover];exact all (by omega) down

theorem size_four {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : K≤9)
    (y : ℕ → ℕ) (hy : ∀ i, i<K → y (i+1)≤y i)
    (mass : ∑ i ∈ range (K+1), y i = 4*m)
    (wt : ∑ i ∈ range (K+1), i*y i = 9*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock 4 K 9 (B i)) ∧ ∑ i, B i=countMultiset K y := by
  obtain _|_|k := K
  · omega
  · exact Fill.binary hm y mass wt
  · rcases le_or_gt (Fill.high k y).card m with few|many
    · exact Fill.sparse (by decide) hm hk y hy mass wt few
    · exact dense hk y hy mass wt many
end Savings.Nine
