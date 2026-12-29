import ShiftTwoRepair
import ShiftTwoBudget

/-!
End-to-end `Shift-by-2` theorem for Denewade 2.27 in the range `2K ≤ n`, `3n < c ≤ 4n`, `K ≤ 11`.
Combines:
- `ShiftTwo.repair_length_two` (`ShiftTwoRepair.lean`): legal `p = 2` pool with all `B.sum ≥ s = c - 2n`,
- `ShiftTwo.minimizeExc1` + `ShiftTwo.zero_budget_two` (`ShiftTwoBudget.lean`): zero-budget `totalExc1 ≤ y 0`,
- `ShiftTwo.m_le_y1_of_K_le_11` + `ShiftTwo.parity_trivial_of_m_le_y1` (`ShiftTwoBudget.lean`): parity `≤ y 1`,
- `ShiftTwo.fill_two` (`ShiftTwoFill.lean`): exact `{0, 1, 2}` completion to `m` blocks of size `n` and sum `c`.

In particular, since monotonicity implies `2c ≤ Kn`, this settles the entire `(3n, 4n]` band
for all `K ≤ 11` with `2K ≤ n` (including all `K = 7, n ≥ 14` and `K = 8, n ≥ 16` above `3n`).
-/
namespace ShiftTwo
open Finset OMA.S_finance_monotone_count_vector_blocks

/-- Denewade 2.27 for all `2K ≤ n`, `3n < c ≤ 4n`, and `K ≤ 11` (all `m ≥ 1`). -/
theorem above_three_K_le_11 {n K m c : ℕ}
    (hn : 2 ≤ n) (_hK1 : 1 ≤ K) (hK11 : K ≤ 11) (hm : 1 ≤ m) (_hKc : K ≤ c)
    (h2K : 2 * K ≤ n) (hc_lo : 3 * n < c) (hc_hi : c ≤ 4 * n)
    (y : ℕ → ℕ) (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (wt : ∑ v ∈ range (K + 1), v * y v = c * m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have hK3 : 3 ≤ K := by
    by_contra! hle2
    have hwt_le : ∑ v ∈ range (K + 1), v * y v ≤ K * ∑ v ∈ range (K + 1), y v := by
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      have hv' : v ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hv)
      exact Nat.mul_le_mul_right (y v) hv'
    rw [mass, wt] at hwt_le
    have hle' : c * m ≤ (K * n) * m := by linarith
    have hcn : c ≤ K * n := Nat.le_of_mul_le_mul_right hle' (by omega)
    nlinarith only [hcn, hle2, hc_lo, hn]
  let k := K - 2
  have hk_eq : k + 2 = K := by dsimp [k]; omega
  have hk_eq' : 2 + k = K := by omega
  let b := c - 3 * n
  let s := n + b
  have hc : c = 3 * n + b := by dsimp [b]; omega
  have hs : s = n + b := rfl
  have hb1 : 1 ≤ b := by dsimp [b]; omega
  have hb : b ≤ n := by dsimp [b]; omega
  have h2k : 2 * (2 + k) ≤ n := by omega
  have hy2 : ∀ v, v < 2 + k → y (v + 1) ≤ y v := fun v hv => hy v (by omega)
  have mass2 : ∑ v ∈ range (2 + k + 1), y v = n * m := by rwa [hk_eq']
  have wt2 : ∑ v ∈ range (2 + k + 1), v * y v = c * m := by rwa [hk_eq']
  have mass2' : ∑ v ∈ range (k + 2 + 1), y v = n * m := by rwa [hk_eq]
  have wt2' : ∑ v ∈ range (k + 2 + 1), v * y v = c * m := by rwa [hk_eq]
  obtain ⟨R, hRcard, hRsum, hRok⟩ :=
    repair_length_two y hc hs hb1 hb h2k hy2 mass2 wt2
  obtain ⟨P, hPcard, hPsum, hBest⟩ := minimizeExc1 (c := c) (n := n) (s := s) R hRok
  have hcard : P.card = m := hPcard.trans hRcard
  have hsum : P.sum = bandP 2 k y := hPsum.trans hRsum
  have hzero : totalExc1 c n P ≤ y 0 :=
    zero_budget_two y hm hc hs hb1 hb h2k hy2 mass2 wt2 hcard hsum hBest
  have hm_le_y1 : m ≤ y 1 :=
    m_le_y1_of_K_le_11 y (by omega) (by omega) hc_lo (fun v hv => hy v (by omega)) wt2'
  have hodd : (P.map (fun B => deltaP s B % 2)).sum ≤ y 1 :=
    parity_trivial_of_m_le_y1 hcard hm_le_y1
  have hres := fill_two y (by omega : s + 2 * n = c) mass2' wt2' hcard hsum
    (fun B hB => (hBest.ok B hB).1) (fun B hB => (hBest.ok B hB).2) hodd hzero
  rwa [hk_eq] at hres

end ShiftTwo
