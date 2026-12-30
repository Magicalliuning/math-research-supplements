import ZeroRoom
import PairReserves

/-!
Combining two sufficient conditions for exact integer blocks.
Liuning Peng with OpenAI Codex, building on @Alex-Bouchet's positive
partition and adjacent-pair methods. See the individual source files.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks

/-- One of two numerical criteria suffices. Below the first threshold
no bound on the mean is required. -/
theorem alternatives {n K m c : ℕ} (pk : 1 ≤ K) (hm : 1 ≤ m) (kc : K ≤ c)
    (y : ℕ → ℕ) (down : ∀ i, i<K → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (either : (K-2)*(m-1) ≤ y 0 ∨ y 0/m + K+2 ≤ n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  rcases either with high|low
  · exact BlockTrade.enough_zeros pk kc y (fun i _ => down i) mass wt high
  · exact available hm y down mass wt low

theorem scaled {n K m c : ℕ} (pk : 1 ≤ K) (hm : 1 ≤ m) (kc : K ≤ c)
    (y : ℕ → ℕ) (down : ∀ i, i<K → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (lim : (K-2)*(m-1)+(K+1)*m ≤ n*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  apply alternatives pk hm kc y down mass wt
  by_cases high : (K-2)*(m-1) ≤ y 0
  · exact .inl high
  right
  have d := Nat.div_mul_le_self (y 0) m
  have lt : (y 0/m+(K+1))*m < n*m := by rw [Nat.add_mul];omega
  have := Nat.lt_of_mul_lt_mul_right lt
  omega

/-- Original block count, length, sum and inventory. The only added
restriction is 2K ≤ n+1. -/
theorem wide :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → 2*K ≤ n+1 →
    ∀ y : ℕ → ℕ, (∀ i, i<K → y (i+1) ≤ y i) →
      ∑ i ∈ range (K+1), y i=n*m →
      ∑ i ∈ range (K+1), i*y i=c*m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  intro n K m c hn pk hm kc kn y down mass wt
  apply scaled pk hm kc y down mass wt
  have bd := Nat.mul_le_mul_right m (show (K-2)+(K+1)≤n by omega)
  rw [Nat.add_mul] at bd
  have := Nat.mul_le_mul_left (K-2) (show m-1 ≤ m by omega)
  omega
end Reserves
