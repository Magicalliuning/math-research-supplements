import FullThreeRange
import ShiftTwoExact

/-!
Unified bounded-support theorem for Denewade 2.27 under `2K ≤ n`, `c ≤ 4n`, `K ≤ 11`,
and unconditional `K ≤ 8, 2K ≤ n` (all `c ≥ K`, all `m ≥ 1`).
Combines `Savings.FullThree.bounded` (`c ≤ 3n`) with `ShiftTwo.above_three_K_le_11` (`3n < c ≤ 4n`).
-/
namespace ShiftTwo
open Finset OMA.S_finance_monotone_count_vector_blocks

/-- Denewade 2.27 for all `2K ≤ n`, `c ≤ 4n`, and `K ≤ 11` (all `m ≥ 1`). -/
theorem bounded_K_le_11 {n K m c : ℕ}
    (hn : 2 ≤ n) (hK1 : 1 ≤ K) (hK11 : K ≤ 11) (hm : 1 ≤ m) (hKc : K ≤ c)
    (h2K : 2 * K ≤ n) (hc : c ≤ 4 * n)
    (y : ℕ → ℕ) (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (wt : ∑ v ∈ range (K + 1), v * y v = c * m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  rcases le_or_gt c (3 * n) with hle | hgt
  · exact Savings.FullThree.bounded n K m c hn hK1 hm hKc h2K hle y hy mass wt
  · exact above_three_K_le_11 hn hK1 hK11 hm hKc h2K hgt hc y hy mass wt

/-- Denewade 2.27 unconditionally for all `K ≤ 8` with `2K ≤ n` (all `c ≥ K`, all `m ≥ 1`),
settling all `K = 7, n ≥ 14` and `K = 8, n ≥ 16` instances via `2c ≤ Kn`. -/
theorem support_le_eight {n K m c : ℕ}
    (hn : 2 ≤ n) (hK1 : 1 ≤ K) (hK8 : K ≤ 8) (hm : 1 ≤ m) (hKc : K ≤ c)
    (h2K : 2 * K ≤ n)
    (y : ℕ → ℕ) (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (wt : ∑ v ∈ range (K + 1), v * y v = c * m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have href : 2 * c ≤ K * n := by
    cases K with
    | zero => omega
    | succ k => exact Savings.Support.reflect hm y hy mass wt
  have hc4 : c ≤ 4 * n := by nlinarith only [href, hK8]
  exact bounded_K_le_11 hn hK1 (by omega) hm hKc h2K hc4 y hy mass wt

end ShiftTwo
