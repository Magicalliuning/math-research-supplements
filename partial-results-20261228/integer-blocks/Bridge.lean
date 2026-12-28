import Mathlib

/-!
Integer equal-load blocks for a non-increasing inventory.
Statement and definitions adapted from @SkylerIreland's OMA problem at
https://github.com/lefttosolve2/open-math-agents/blob/7706a5d30fbd49f0dcec31fef3c0e24f9e03cc71/statements/finance-monotone-count-vector-blocks.lean .
No proof of that statement is imported.
-/

open Finset

namespace OMA.S_finance_monotone_count_vector_blocks

def countMultiset (K : ℕ) (y : ℕ → ℕ) : Multiset ℕ :=
  ∑ v ∈ Finset.range (K + 1), Multiset.replicate (y v) v

def IsBlock (n K c : ℕ) (B : Multiset ℕ) : Prop :=
  Multiset.card B = n ∧ (∀ x ∈ B, x ≤ K) ∧ B.sum = c

def BlockQuestion : Prop :=
  ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ Finset.range (K + 1), y v = n * m →
      ∑ v ∈ Finset.range (K + 1), v * y v = c * m →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

namespace Tagged

variable {k m K c : ℕ}

structure Table (k m : ℕ) where
  low : Fin m → Fin k → ℕ
  tag : Fin m → ℕ

def load (x : Table k m) (i : Fin m) : ℕ := x.tag i + ∑ j, x.low i j

def bag (x : Table k m) (i : Fin m) : Multiset ℕ :=
  {x.tag i} + ∑ j, {x.low i j}

def inventory (x : Table k m) : Multiset ℕ := ∑ i, bag x i

theorem total (x : Table k m) : (inventory x).sum = ∑ i, load x i := by
  simp [inventory, bag, load, Multiset.sum_sum]

theorem cardBag (x : Table k m) (i : Fin m) : (bag x i).card = k+1 := by
  simp [bag, Multiset.card_sum]

theorem entryBound {y : ℕ → ℕ} {a : ℕ} (ha : a ∈ countMultiset K y) :
    a ≤ K := by
  simp [countMultiset, Multiset.mem_sum] at ha
  obtain ⟨j,hj,h⟩ := ha
  have : a = j := (Multiset.mem_replicate.mp h).2
  omega

theorem blocks {x : Table k m} {y : ℕ → ℕ}
    (hy : inventory x = countMultiset K y) (h : ∀ i, load x i = c) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock (k+1) K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  refine ⟨bag x, fun i => ⟨cardBag x i, ?_, ?_⟩,hy⟩
  · intro a ha
    apply entryBound (y := y)
    rw [← hy]
    exact Multiset.mem_sum.mpr ⟨i,mem_univ i,ha⟩
  · simpa [bag, load, Multiset.sum_sum] using h i


theorem inventory_card (y : ℕ → ℕ) :
    (countMultiset K y).card = ∑ v ∈ range (K+1), y v := by
  simp [countMultiset, Multiset.card_sum]

theorem inventory_sum (y : ℕ → ℕ) :
    (countMultiset K y).sum = ∑ v ∈ range (K+1), v * y v := by
  simp [countMultiset, Multiset.sum_sum, mul_comm]

theorem inventory_count (y : ℕ → ℕ) {v : ℕ} (hv : v ≤ K) :
    Multiset.count v (countMultiset K y) = y v := by
  simp [countMultiset, Multiset.count_sum', Multiset.count_replicate, hv]

theorem loads_total {x : Table k m} {y : ℕ → ℕ}
    (hy : inventory x = countMultiset K y)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m) :
    ∑ i, load x i = c * m := by
  rw [← total,hy,inventory_sum,hs]

theorem flat_of_small_spread {x : Table k m} {y : ℕ → ℕ}
    (hy : inventory x = countMultiset K y)
    (hs : ∑ v ∈ range (K+1), v * y v = c * m)
    (h : ∀ i j, load x i ≤ load x j + 1) : ∀ i, load x i = c := by
  have ht := loads_total hy hs
  have hc : ∑ _i : Fin m, c = c * m := by simp [mul_comm]
  intro i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl|hg
  · have he : ∑ j, load x j < ∑ _j : Fin m, c :=
      sum_lt_sum (fun j _ => by have := h j i; omega) ⟨i,mem_univ i,hl⟩
    omega
  · have he : ∑ _j : Fin m, c < ∑ j, load x j :=
      sum_lt_sum (fun j _ => by have := h i j; omega) ⟨i,mem_univ i,hg⟩
    omega

end Tagged
end OMA.S_finance_monotone_count_vector_blocks

#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.blocks
#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.inventory_card
#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.inventory_count
#print axioms OMA.S_finance_monotone_count_vector_blocks.Tagged.flat_of_small_spread

