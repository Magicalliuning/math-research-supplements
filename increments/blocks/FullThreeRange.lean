import FullThreeRepair
import SupportRange

/-!
Bounded-support theorem for Denewade 2.27 under `2K ≤ n` and `c ≤ 3n`.
Removes the `c + 4 ≤ 3n` boundary gap from `Savings.Wide.bounded`.
Liuning Peng with Antigravity.
-/
namespace Savings.FullThree
open Savings.Shift Savings.Support
open Finset OMA.S_finance_monotone_count_vector_blocks

lemma above_twice {k m n c b : ℕ} (hm : 1 ≤ m) (hk : k + 1 ≤ c) (pb : 1 ≤ b)
    (cs : c = 2 * n + b) (ks : 2 * (k + 1) ≤ n) (mg : b ≤ n)
    (y : ℕ → ℕ) (hy : ∀ i, i < k + 1 → y (i + 1) ≤ y i)
    (mass : ∑ i ∈ range (k + 1 + 1), y i = n * m)
    (wt : ∑ i ∈ range (k + 1 + 1), i * y i = c * m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n (k + 1) c (B i)) ∧
      ∑ i, B i = countMultiset (k + 1) y := by
  by_cases mg4 : 4 + b ≤ n
  · -- Wait: reuse Support/Wide style directly if desired, or handle c + 3 ≥ 3n below.
    let s := c - n
    have rel : c + b = 2 * s := by dsimp [s]; omega
    obtain ⟨R, hR, r, ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
    obtain ⟨P, hp, e, best⟩ := minimize s R ok
    have card := hp.trans hR
    have cover := e.trans r
    have H := moments y mass wt
    rw [← cover] at H
    have width : Fits k P := by
      intro i hi
      by_cases pi : 1 ≤ i
      · have := Multiset.count_pos.mpr hi
        rw [cover, count_index i k pi] at this
        split at this <;> omega
      · omega
    have h1 : y 1 ≤ y 0 := hy 0 (by omega)
    have tw : P.sum.count 1 ≤ y 1 := by
      rw [cover, count_index _ _ le_rfl]
      split
      · next hk => exact hy 1 (by omega)
      · omega
    have w : s * m + n * m = c * m := by unfold s; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have m1 := H.1
    have m2 := H.2
    unfold weight at m2
    have avg : (6 * s - 2 * b) * P.card ≤ charge raw P.sum := by
      rw [raw_total, card, show 6 * s - 2 * b = 2 * (c + s) by omega]
      nlinarith only [h1, m1, m2, w]
    have big : s * P.card ≤ charge index P.sum := by
      have eq := idx P.sum; rw [card]; omega
    have units := total_units best
    rw [card] at units
    refine reassemble y P card cover best.ok
      (Savings.Wide.repair pb (by omega) (by omega) rel width best avg big ?_) H.1 H.2
    have : y 1 = amount c P := by have := H.2; omega
    exact tw.trans_eq this
  -- Now c + 3 ≥ 3n, so reflect (2c ≤ Kn) and 2K ≤ n force K ≥ 6 (k ≥ 5) and n ≥ 12.
  have ref := reflect hm y hy mass wt
  have hk5 : 5 ≤ k := by
    by_contra! h4
    have h4' : 2 * c ≤ 4 * n → False := by omega
    by_cases hk3 : k ≤ 3
    · exact h4' (ref.trans (Nat.mul_le_mul_right n (by omega)))
    · have hke4 : k = 4 := by omega
      have hn10 : 10 ≤ n := by omega
      have h5 := ref.trans (Nat.mul_le_mul_right n (show k + 1 ≤ 5 by omega))
      omega
  have hn12 : 12 ≤ n := by omega
  let s := c - n
  have rel : c + b = 2 * s := by dsimp [s]; omega
  obtain ⟨R, hR, r, ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
  obtain ⟨P, hp, e, best⟩ := minimize s R ok
  have card := hp.trans hR
  have cover := e.trans r
  have H := moments y mass wt
  rw [← cover] at H
  have width : Fits k P := by
    intro i hi
    by_cases pi : 1 ≤ i
    · have := Multiset.count_pos.mpr hi
      rw [cover, count_index i k pi] at this
      split at this <;> omega
    · omega
  have down_y (i j : ℕ) (ij : i ≤ j) (jk : j ≤ k + 1) : y j ≤ y i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
  have h1 : y 1 ≤ y 0 := hy 0 (by omega)
  have tw : P.sum.count 1 ≤ y 1 := by
    rw [cover, count_index _ _ le_rfl]
    rw [if_pos (by omega)]; exact hy 1 (by omega)
  have y23 : P.sum.count 2 ≤ P.sum.count 1 := by
    rw [cover, count_index 2 k (by omega), count_index 1 k (by omega)]
    rw [if_pos (by omega), if_pos (by omega)]
    exact hy 2 (by omega)
  have yk : P.sum.count k ≤ P.sum.count 1 := by
    rw [cover, count_index k k (by omega), count_index 1 k (by omega)]
    rw [if_pos le_rfl, if_pos (by omega)]
    exact down_y 2 (k + 1) (by omega) le_rfl
  have w : s * m + n * m = c * m := by unfold s; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have m1 := H.1
  have m2 := H.2
  unfold weight at m2
  have avg : (6 * s - 2 * b) * P.card ≤ charge raw P.sum := by
    rw [raw_total, card, show 6 * s - 2 * b = 2 * (c + s) by omega]
    nlinarith only [h1, m1, m2, w]
  have big : s * P.card ≤ charge index P.sum := by
    have eq := idx P.sum; rw [card]; omega
  have units := total_units best
  rw [card] at units
  refine reassemble y P card cover best.ok
    (repair pb (by omega) (by omega) hk5 (by omega) rel width best avg big ?_ y23 yk) H.1 H.2
  have : y 1 = amount c P := by have := H.2; omega
  exact tw.trans_eq this

theorem bounded :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → 2 * K ≤ n → c ≤ 3 * n →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m →
      ∑ v ∈ range (K + 1), v * y v = c * m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hk kn cn y hy mass wt
  rcases le_or_gt c (2 * n) with h | h
  · exact twice n K m c hn hK hm hk h y hy mass wt
  cases K with
  | zero => omega
  | succ k => exact above_twice hm hk (b := c - 2 * n) (by omega) (by omega) kn (by omega) y hy mass wt
end Savings.FullThree
