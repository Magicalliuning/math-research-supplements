import Mathlib
open Finset
namespace OMA.S_finance_monotone_count_vector_blocks

def countMultiset (K : ℕ) (y : ℕ → ℕ) : Multiset ℕ :=
  ∑ v ∈ Finset.range (K + 1), Multiset.replicate (y v) v

def IsBlock (n K c : ℕ) (B : Multiset ℕ) : Prop :=
  Multiset.card B = n ∧ (∀ x ∈ B, x ≤ K) ∧ B.sum = c

end OMA.S_finance_monotone_count_vector_blocks

open OMA.S_finance_monotone_count_vector_blocks
namespace OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1

/-- Only the upper sum and the parity count remain. -/
def H1 : Prop :=
  ∀ n k m c : ℕ, 2 ≤ n → k+3 < m → k+2 ≤ c → c ≤ n →
    ∀ y : ℕ → ℕ, (∀ i < k+2, y (i+1) ≤ y i) →
    ∑ i ∈ range (k+2+1), y i = n*m →
    ∑ i ∈ range (k+2+1), i*y i = c*m →
    m < (∑ v ∈ range k, y (3+v)) →
    ∃ t : Fin m → Multiset ℕ,
      (∑ i, t i) = ∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v) ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c-(t i).sum)%2) ≤ y 1

/-- Also bound the total number of forced zeros. -/
def H2 : Prop :=
  ∀ n k m c : ℕ, 2 ≤ n → k+3 < m → k+2 ≤ c → n < c → c ≤ 2*n →
    ∀ y : ℕ → ℕ, (∀ i < k+2, y (i+1) ≤ y i) →
    ∑ i ∈ range (k+2+1), y i = n*m →
    ∑ i ∈ range (k+2+1), i*y i = c*m →
    m < (∑ v ∈ range k, y (3+v)) →
    ∃ t : Fin m → Multiset ℕ,
      (∑ i, t i) = ∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v) ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c-(t i).sum)%2) ≤ y 1 ∧
      (∑ i, ((n-(t i).card)-(c-(t i).sum))) ≤ y 0

end OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1
