import High

/-!
Denewade 2.27 for at most m entries ≥ 3. Liuning Peng, with OpenAI Codex.
This uses the earlier threshold inequality with d = 1. No divisibility by
individual levels and no bound on the number of different values are assumed.
-/
open Finset
open OMA.S_finance_monotone_count_vector_blocks
namespace Fill

def ct (v : ℕ) : Multiset ℕ →+ ℕ :=
  { toFun := Multiset.count v
    map_zero' := by simp
    map_add' := by intros; simp }

lemma ct_high {k v : ℕ} (y : ℕ → ℕ) :
    ct v (high k y) = if 3 ≤ v ∧ v ≤ k+2 then y v else 0 := by
  unfold high
  rw [map_sum]
  have rep (w r : ℕ) : ct v (Multiset.replicate r w) = if w = v then r else 0 :=
    Multiset.count_replicate v w r
  simp only [rep]
  by_cases hv : 3 ≤ v
  · have e (i) : 3+i = v ↔ i = v-3 := by omega
    simp only [e,sum_ite_eq',mem_range]
    split_ifs <;> first | omega | rw [show 3+(v-3) = v by omega]
  · rw [if_neg (by omega)]
    exact sum_eq_zero fun i _ => if_neg (by omega)

lemma ct_single (v w : ℕ) : ct v {w} = if v = w then 1 else 0 :=
  Multiset.count_singleton v w

lemma odd_total {k m c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = high k y) (hs : ∀ i, t i = 0 ∨ ∃ v ∈ high k y, t i = {v})
    (hk : k+2 ≤ c) (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (wt : y 1 + 2*y 2 + (high k y).sum = c*m) :
    ∑ i, (c-(t i).sum)%2 ≤ y 1 := by
  have h21 : y 2 ≤ y 1 := hy 1 (by omega)
  by_cases four : c = 4
  · subst c
    have h3 : ct 3 (high k y) ≤ y 1 := by
      rw [ct_high]
      split
      · have := hy 2 (by omega)
        exact le_trans this h21
      · omega
    rw [← ht,map_sum] at h3
    apply le_trans (sum_le_sum ?_) h3
    intro i _
    rcases hs i with e|⟨v,hv,e⟩
    · simp [e]
    · have := high_mem hv
      rw [e,ct_single,Multiset.sum_singleton]
      split <;> omega
  have mono : ct (c-1) (high k y) ≤ ct (c-2) (high k y) := by
    rw [ct_high,ct_high]
    split
    · next h =>
      have e := hy (c-2) (by omega)
      rw [show c-2+1 = c-1 by omega] at e
      rwa [if_pos (by omega)]
    · omega
  have bound (i : Fin m) :
      3*((c-(t i).sum)%2) + 2*ct (c-2) (t i) + (t i).sum ≤ c + 2*ct (c-1) (t i) := by
    rcases hs i with e|⟨v,hv,e⟩
    · simp [e]; omega
    · have := high_mem hv
      rw [e,ct_single,ct_single,Multiset.sum_singleton]
      split_ifs <;> omega
  have all := sum_le_sum (s:=univ) fun i _ => bound i
  simp only [sum_add_distrib, ← mul_sum, ← map_sum, ← Multiset.sum_sum, ht, sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul] at all
  rw [Nat.mul_comm m c] at all
  omega

lemma ceiling {k m n c : ℕ} {y : ℕ → ℕ} (hm : 1 ≤ m) (hk : k+2 ≤ c)
    (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (sparse : (high k y).card ≤ m)
    (mass : y 0+y 1+y 2+(high k y).card = n*m)
    (wt : y 1+2*y 2+(high k y).sum = c*m) :
    c ≤ 2*n ∨ (c = 2*n+1 ∧ (high k y).card = m) := by
  have avg := high_avg hk hy
  have h0 := hy 0 (by omega)
  have h1 := hy 1 (by omega)
  have le : 2*c*m ≤ 2*n*m + (c+1)*(high k y).card := by
    nlinarith only [mass,wt,h0,h1,avg]
  have up := Nat.mul_le_mul_left (c+1) sparse
  have h : c ≤ 2*n+1 := by
    apply Nat.le_of_mul_le_mul_right _ hm
    nlinarith only [up,le]
  rcases h.eq_or_lt with e|e
  · right
    refine ⟨e,le_antisymm sparse ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < c+1 by omega)
    nlinarith only [le,congrArg (fun z => z*m) e]
  · left; omega

theorem sparse {k n m c : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hk : k+2 ≤ c)
    (y : ℕ → ℕ) (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m)
    (few : (high k y).card ≤ m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n (k+2) c (B i)) ∧
      ∑ i, B i = countMultiset (k+2) y := by
  have M : y 0 + y 1 + y 2 + (high k y).card = n*m := by
    rw [high_card]
    rw [show k+2+1 = 3+k by omega,sum_range_add] at mass
    simpa [sum_range_succ] using mass
  have W : y 1 + 2 * y 2 + (high k y).sum = c*m := by
    rw [high_sum]
    rw [show k+2+1 = 3+k by omega,sum_range_add] at wt
    simpa [sum_range_succ] using wt
  obtain ⟨t,ht,hs,hf⟩ := deal (high k y) few
  have up := ceiling hm hk hy few M W
  refine finish t ht (expand k y) ?_ ?_ M W ?_
    (zero_total t ht hs hn hk hy mass wt) (odd_total t ht hs hk hy W)
  · intro i
    rcases hs i with e|⟨v,_,e⟩ <;> simp [e]; omega
  · intro i
    rcases hs i with e|⟨v,hv,e⟩
    · simp [e]
    · have := high_mem hv
      simp [e]; omega
  · intro i
    rcases hs i with e|⟨v,hv,e⟩
    · have : c ≤ 2*n := by
        rcases up with h|⟨_,h⟩
        · exact h
        · have := hf h i
          simp [e] at this
      simpa [e]
    · have := high_mem hv
      rw [e,Multiset.card_singleton,Multiset.sum_singleton]
      omega
end Fill
