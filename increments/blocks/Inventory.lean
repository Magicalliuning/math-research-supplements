import SingleTail

/-!
A sufficient condition directly on Denewade's original counts.
Liuning Peng with OpenAI Codex.
-/

open Finset OMA.S_finance_monotone_count_vector_blocks

namespace Fill

lemma binary {n m c : ℕ} (hm : 1 ≤ m) (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (1+1), y i = n*m)
    (wt : ∑ i ∈ range (1+1), i*y i = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n 1 c (B i)) ∧
      ∑ i, B i = countMultiset 1 y := by
  simp [sum_range_succ] at mass wt
  have cn : c ≤ n := Nat.le_of_mul_le_mul_right (by omega) hm
  have eq : (n-c)*m = y 0 := by rw [Nat.sub_mul]; omega
  let B : Multiset ℕ := Multiset.replicate (n-c) 0 + Multiset.replicate c 1
  refine ⟨fun _ => B,fun _ => ⟨?_,?_,?_⟩,?_⟩
  · simp [B]; omega
  · intro v hv
    simp only [B,Multiset.mem_add,Multiset.mem_replicate] at hv
    omega
  · simp [B,Multiset.sum_replicate]
  · unfold B
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,Multiset.nsmul_replicate]
    rw [mul_comm m (n-c),mul_comm m c,eq,← wt]
    simp [countMultiset,sum_range_succ]

theorem one_high_per_block :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      (∑ v ∈ range (K+1) with 3 ≤ v, y v) ≤ m →
      ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hc y hy mass wt few
  obtain _|_|k := K
  · omega
  · exact binary hm y mass wt
  · apply sparse hn hm hc y hy mass wt
    rw [high_card]
    rw [sum_filter,show k+2+1 = 3+k by omega,sum_range_add] at few
    simpa [sum_range_succ] using few

end Fill
