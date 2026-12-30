import OMAReductions.R_oeis_a303462_R1
import Mathlib

-- Reduction oeis-a303462.R1.H2.R7 of step oeis-a303462.R1.H2
-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- Source: https://oeis.org/A303462

/-!
Unified even-cut nonzero-head half-window recurrence reduction for surjectivity of OEIS A303462 (`R1.H2`).

Dual counterpart to `R1.H2.R5`: instead of odd term boundaries capturing even-length integers,
this reduction works strictly along **even** term boundaries `cut k = 2 u`, where every odd-length
`(2 r + 1)`-digit integer automatically leaves an odd total tape length `2 u + 2 r + 1` (hence
`Erasure.next = 1 ≠ 0` with zero lookahead guard), and transfers all even-length integers via
`10 * m + 1`:

* `H1` (unconditionally provable from the local greedy criterion):
  1. (Even-cut half-window batch capture) For every positive odd-length integer `m` (`2 r + 1` digits,
     `r : ℕ`), there exists `K` such that whenever `k ≥ K` has even prefix length
     `(digitStr (fun i => a (i + 1)) k).length % 2 = 0` and the length-`(r + 1)` half-cut window
     `D[cut k / 2 .. cut k / 2 + r]` matches the `r + 1` even-indexed decimal digits of `m`,
     `m` must already have appeared strictly before step `k`.
  2. (Even-to-odd length transfer) For every `m ≥ 1`, if `10 * m + 1` appears in `a`, then `m`
     also appears in `a`.
* `H2` (Even-cut nonzero-head half-window recurrence): every finite decimal word
  `v : Fin (r + 1) → Fin 10` with nonzero leading digit `(v ⟨0, ...⟩).val ≠ 0` appears infinitely
  often in the half-cut window `D[cut k / 2 .. cut k / 2 + r]` along even term boundaries
  `cut k % 2 = 0`.
-/

namespace OMA.R_oeis_a303462_R1_H2_R7

open OMA.S_oeis_a303462

def H1 : Prop :=
  (∀ m r : ℕ, 1 ≤ m → (Nat.digits 10 m).length = 2 * r + 1 →
    ∃ K : ℕ, ∀ k ≥ K,
      (digitStr (fun i => a (i + 1)) k).length % 2 = 0 →
      (∀ j : Fin (r + 1),
        (digitStr (fun i => a (i + 1)) k).getD
          ((digitStr (fun i => a (i + 1)) k).length / 2 + j.val) 0 =
        (Nat.digits 10 m).reverse.getD (2 * j.val) 0) →
      ∃ i < k, a (i + 1) = m) ∧
  (∀ m k : ℕ, 1 ≤ m → a (k + 1) = 10 * m + 1 → ∃ i : ℕ, 1 ≤ i ∧ a i = m)

def H2 : Prop :=
  ∀ (r : ℕ) (v : Fin (r + 1) → Fin 10) (K : ℕ),
    (v ⟨0, Nat.zero_lt_succ r⟩).val ≠ 0 →
    ∃ k ≥ K,
      (digitStr (fun i => a (i + 1)) k).length % 2 = 0 ∧
      ∀ j : Fin (r + 1),
        (digitStr (fun i => a (i + 1)) k).getD
          ((digitStr (fun i => a (i + 1)) k).length / 2 + j.val) 0 = (v j).val

lemma odd_len_attained (h1 : H1) (h2 : H2) {m r : ℕ}
    (hm : 1 ≤ m) (hlen : (Nat.digits 10 m).length = 2 * r + 1) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨K, hK⟩ := h1.1 m r hm hlen
  let v : Fin (r + 1) → Fin 10 := fun j =>
    ⟨(Nat.digits 10 m).reverse.getD (2 * j.val) 0, by
      have hidx : 2 * j.val < (Nat.digits 10 m).reverse.length := by
        rw [List.length_reverse, hlen]; omega
      rw [List.getD_eq_getElem _ _ hidx]
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp (List.getElem_mem _))⟩
  have hv0 : (v ⟨0, Nat.zero_lt_succ r⟩).val ≠ 0 := by
    dsimp [v]
    have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hrev : (Nat.digits 10 m).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
    rw [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr hrev)]
    simpa [List.getElem_reverse, List.getLast_eq_getElem] using Nat.getLast_digit_ne_zero 10 (by omega)
  obtain ⟨k, hk, heven, hmatch⟩ := h2 r v K hv0
  obtain ⟨i, _, hi⟩ := hK k hk heven hmatch
  exact ⟨i + 1, by omega, hi⟩

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1.H2 := by
  intro h1 h2 m hm
  have hlen_pos : 1 ≤ (Nat.digits 10 m).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  by_cases hpar : (Nat.digits 10 m).length % 2 = 1
  · exact odd_len_attained h1 h2 hm (r := (Nat.digits 10 m).length / 2) (by omega)
  · have hdig' : Nat.digits 10 (10 * m + 1) = 1 :: Nat.digits 10 m := by
      rw [Nat.digits_def' (by decide) (by omega)]
      simp [show (10 * m + 1) % 10 = 1 by omega, show (10 * m + 1) / 10 = m by omega]
    have hlen' : (Nat.digits 10 (10 * m + 1)).length = 2 * ((Nat.digits 10 m).length / 2) + 1 := by
      rw [hdig', List.length_cons]; omega
    obtain ⟨i, hi, hai⟩ := odd_len_attained h1 h2 (m := 10 * m + 1) (by omega) hlen'
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact h1.2 m k hm hai

end OMA.R_oeis_a303462_R1_H2_R7
