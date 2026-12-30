import MissingForest
import KLEffective

/-!
# Zero-Run Odd-Cut Corridors, Corridor Interior Classification, and Shifted Half-Window Capture

Analyzes the effect of consecutive zero runs `D[a₀ .. a₀ + L) = 0^L` in the infinite digit stream
`D` of OEIS A303462 on term boundaries inside the doubled interval `[2 * a₀, 2 * (a₀ + L))`:

* `even_cut_half_digit_nonzero`: every positive even cut `cut k = 2u > 0` satisfies `D u ≠ 0`.
* `zero_run_forbids_even_cuts`: inside the doubled interval `[2 * a₀, 2 * (a₀ + L))` of any zero
  run `D[a₀ .. a₀ + L) = 0^L`, EVERY positive term boundary `cut k` MUST be odd (`cut k % 2 = 1`).
* `zero_run_interior_term_even_len_and_odd_zeros`: every term `W k` lying strictly inside a
  doubled zero-run corridor (`2 * a₀ ≤ cut k`, `cut (k + 1) < 2 * (a₀ + L)`, `0 < cut k`) has odd
  start parity, EVEN digit length, and ALL odd-indexed digits equal to `0` (hence lies in the
  `expandZero` family).
* `zero_run_corridor_all_even_lengths`: if `cut k` and `cut (k + m)` both lie in `[2 * a₀, 2 * (a₀ + L))`
  (`0 < cut k`), then every intermediate cut `cut (k + t)` (`0 ≤ t ≤ m`) is odd and every
  intermediate term `W (k + t)` (`0 ≤ t < m`) has even digit length.
* `infinitely_many_zero_run_pattern_corridors`: using `BlockNormality.base10_normality`, for every
  `L ≥ 1`, `r ≥ 1`, every pattern `v : Fin r → Fin 10`, and every threshold `A₀`, there exists
  `a₀ ≥ A₀` where `D` equals `0^L ++ v`.
* `zero_run_corridor_exit_captures_shifted_pattern`: if `D` equals `0^L ++ v` at `a₀ ≥ 1` and at
  least one cut lies in `[2 * a₀, 2 * (a₀ + L))`, then the LAST cut `k*` inside `[2 * a₀, 2 * (a₀ + L))`
  is odd with shift `s := a₀ + L - 1 - cut k* / 2 < L`, its half-cut window equals `0^s ++ v`, and
  it captures EVERY `2(s + r)`-digit integer `m < a (k* + 1)` whose odd-indexed digits are `0^s ++ v`.
* `exact_corridor_exit_captures_all`: in the exact-exit case `cut k* = 2 * (a₀ + L) - 1` (`s = 0`),
  every `2r`-digit integer `m < a (k* + 1)` whose odd-indexed digits equal `v` (all `9 * 10^(r - 1)`
  of them simultaneously) already appeared strictly before step `k*`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Every positive even cut `cut k = 2u > 0` has `D (cut k / 2) ≠ 0` (from `Erasure.next ≠ 0`). -/
theorem even_cut_half_digit_nonzero {k : ℕ} (hpos : 0 < cut k) (heven : cut k % 2 = 0) :
    D (cut k / 2) ≠ 0 := by
  have hnext : Erasure.next (stream k) ≠ 0 := (good k).2
  unfold Erasure.next at hnext
  have hcond : 0 < (stream k).length ∧ (stream k).length % 2 = 0 := ⟨hpos, heven⟩
  rw [if_pos hcond] at hnext
  have hlt : (stream k).length / 2 < cut k := by change cut k / 2 < cut k; omega
  rwa [stable hlt] at hnext

/-- Zero-run odd-cut corridor law: if `D (a₀ + j) = 0` for all `j < L`, then EVERY positive term
boundary `cut k` lying in `[2 * a₀, 2 * (a₀ + L))` MUST be odd (`cut k % 2 = 1`). -/
theorem zero_run_forbids_even_cuts {a₀ L k : ℕ}
    (hzeros : ∀ j < L, D (a₀ + j) = 0)
    (hpos : 0 < cut k) (hlo : 2 * a₀ ≤ cut k) (hhi : cut k < 2 * (a₀ + L)) :
    cut k % 2 = 1 := by
  by_contra hne
  have heven : cut k % 2 = 0 := by omega
  have hnz := even_cut_half_digit_nonzero hpos heven
  have hge : a₀ ≤ cut k / 2 := by omega
  have hlt : cut k / 2 - a₀ < L := by omega
  have hzero : D (cut k / 2) = 0 := by
    have heq : a₀ + (cut k / 2 - a₀) = cut k / 2 := by omega
    rw [← heq]; exact hzeros _ hlt
  exact hnz hzero

/-- Every term `W k` lying strictly inside a doubled zero-run corridor `[2 * a₀, 2 * (a₀ + L))`
has odd start parity, even digit length, and all odd-indexed digits equal to `0`. -/
theorem zero_run_interior_term_even_len_and_odd_zeros {a₀ L k : ℕ}
    (hzeros : ∀ j < L, D (a₀ + j) = 0)
    (hpos : 0 < cut k) (hlo : 2 * a₀ ≤ cut k) (hhi : cut (k + 1) < 2 * (a₀ + L)) :
    cut k % 2 = 1 ∧ (W k).length % 2 = 0 ∧
      ∀ j < (W k).length, j % 2 = 1 → (W k).getD j 0 = 0 := by
  have hstep : cut (k + 1) = cut k + (W k).length := add k
  have hlt_k : cut k < 2 * (a₀ + L) := by omega
  have hodd_k : cut k % 2 = 1 := zero_run_forbids_even_cuts hzeros hpos hlo hlt_k
  have hpos_k1 : 0 < cut (k + 1) := by omega
  have hlo_k1 : 2 * a₀ ≤ cut (k + 1) := by omega
  have hodd_k1 : cut (k + 1) % 2 = 1 := zero_run_forbids_even_cuts hzeros hpos_k1 hlo_k1 hhi
  have heven_len : (W k).length % 2 = 0 := by omega
  refine ⟨hodd_k, heven_len, fun j hj hj_odd => ?_⟩
  have hdig := digit k j hj
  have h2 : cut k + j = 2 * ((cut k + j) / 2) := by omega
  rw [← hdig, h2, copied]
  have hge : a₀ ≤ (cut k + j) / 2 := by omega
  have hlt : (cut k + j) / 2 - a₀ < L := by omega
  have heq : a₀ + ((cut k + j) / 2 - a₀) = (cut k + j) / 2 := by omega
  rw [← heq]
  exact hzeros _ hlt

/-- Every intermediate cut inside a zero-run corridor is odd and every intermediate term has even
digit length. -/
theorem zero_run_corridor_all_even_lengths {a₀ L k m : ℕ}
    (hzeros : ∀ j < L, D (a₀ + j) = 0)
    (hpos : 0 < cut k) (hlo : 2 * a₀ ≤ cut k) (hhi : cut (k + m) < 2 * (a₀ + L)) :
    (∀ t ≤ m, cut (k + t) % 2 = 1) ∧ (∀ t < m, (W (k + t)).length % 2 = 0) := by
  have hcuts : ∀ t ≤ m, cut (k + t) % 2 = 1 := by
    intro t ht
    have hge : cut k ≤ cut (k + t) := mono.monotone (by omega)
    have hle : cut (k + t) ≤ cut (k + m) := mono.monotone (by omega)
    exact zero_run_forbids_even_cuts hzeros (by omega) (by omega) (by omega)
  refine ⟨hcuts, fun t ht => ?_⟩
  have h1 := hcuts t (by omega)
  have h2 := hcuts (t + 1) (by omega)
  have hadd : cut (k + (t + 1)) = cut (k + t) + (W (k + t)).length := by
    rw [show k + (t + 1) = (k + t) + 1 by omega]; exact add (k + t)
  omega

/-- Unconditional existence of arbitrarily late `0^L ++ v` corridors in `D`, with effective
KL-based position bound. -/
theorem infinitely_many_zero_run_pattern_corridors (L r : ℕ) (v : Fin r → Fin 10) (A₀ : ℕ) :
    ∃ a₀ ≥ A₀, (∀ j < L, D (a₀ + j) = 0) ∧ ∀ j : Fin r, D (a₀ + L + j.val) = (v j).val := by
  let h := A₀ + L + r + 1
  have hh : 1 ≤ h := by dsimp [h]; omega
  let u : Fin h → Fin 10 := fun i =>
    if hi : i.val < A₀ + L then ⟨0, by decide⟩
    else if hi2 : i.val < A₀ + L + r then v ⟨i.val - (A₀ + L), by omega⟩
    else ⟨0, by decide⟩
  obtain ⟨y, _, hy⟩ := block_first_occurrence_kl hh (le_refl _) u
  refine ⟨y + A₀, by omega, fun j hj => ?_, fun j => ?_⟩
  · have hm := hy ⟨A₀ + j, by dsimp [h]; omega⟩
    dsimp [u] at hm
    rw [dif_pos (by omega)] at hm
    rw [Nat.add_assoc]; exact hm
  · have hm := hy ⟨A₀ + L + j.val, by dsimp [h]; omega⟩
    dsimp [u] at hm
    rw [dif_neg (by omega), dif_pos (by omega)] at hm
    have hidx : (⟨A₀ + L + j.val - (A₀ + L), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
    rw [hidx] at hm
    rw [show y + A₀ + L + j.val = y + (A₀ + L + j.val) by omega]
    exact hm

/-- Corridor-exit shifted batch capture: if `D` equals `0^L ++ v` starting at `a₀ ≥ 1` and at least
one cut `cut k₀` lies in `[2 * a₀, 2 * (a₀ + L))` with `L + r ≤ a₀`, then the LAST cut `k*` inside
`[2 * a₀, 2 * (a₀ + L))` is odd with shift `s := a₀ + L - 1 - cut k* / 2 < L`, its half-cut window
equals `0^s ++ v`, and EVERY `2(s + r)`-digit positive integer `m < a (k* + 1)` whose odd-indexed
digits equal `0^s ++ v` already appeared strictly before step `k*`. -/
theorem zero_run_corridor_exit_captures_shifted_pattern {a₀ L r k₀ : ℕ}
    (ha₀ : 1 ≤ a₀) (hr : 1 ≤ r) (hroom : L + r ≤ a₀)
    (v : Fin r → Fin 10)
    (hzeros : ∀ j < L, D (a₀ + j) = 0)
    (hpat : ∀ j : Fin r, D (a₀ + L + j.val) = (v j).val)
    (hk₀_lo : 2 * a₀ ≤ cut k₀) (hk₀_hi : cut k₀ < 2 * (a₀ + L)) :
    ∃ kStar s : ℕ,
      2 * a₀ ≤ cut kStar ∧ cut kStar < 2 * (a₀ + L) ∧ 2 * (a₀ + L) ≤ cut (kStar + 1) ∧
      cut kStar % 2 = 1 ∧ s < L ∧ cut kStar / 2 + 1 + s = a₀ + L ∧
      (∀ j < s, D (cut kStar / 2 + 1 + j) = 0) ∧
      (∀ j : Fin r, D (cut kStar / 2 + 1 + s + j.val) = (v j).val) ∧
      ∀ m : ℕ, 1 ≤ m → (word m).length = 2 * (s + r) → m < a (kStar + 1) →
        (∀ j < s, (word m).getD (2 * j + 1) 0 = 0) →
        (∀ j : Fin r, (word m).getD (2 * (s + j.val) + 1) 0 = (v j).val) →
        ∃ i < kStar, a (i + 1) = m := by
  -- Locate the unique cut `kStar` whose interval `[cut kStar, cut (kStar + 1))` contains `2 * (a₀ + L) - 1`.
  obtain ⟨kStar, hkS_lo, hkS_hi⟩ := locate (2 * (a₀ + L) - 1)
  have hk0_le_kS : k₀ ≤ kStar := by
    by_contra hlt
    have h1 : kStar + 1 ≤ k₀ := by omega
    have h2 : cut (kStar + 1) ≤ cut k₀ := mono.monotone h1
    omega
  have hkS_ge_lo : 2 * a₀ ≤ cut kStar := hk₀_lo.trans (mono.monotone hk0_le_kS)
  have hkS_lt_hi : cut kStar < 2 * (a₀ + L) := by omega
  have hkS_next_ge : 2 * (a₀ + L) ≤ cut (kStar + 1) := by omega
  have hodd : cut kStar % 2 = 1 :=
    zero_run_forbids_even_cuts hzeros (by omega) hkS_ge_lo hkS_lt_hi
  let s := a₀ + L - 1 - cut kStar / 2
  have hs_lt : s < L := by dsimp [s]; omega
  have hs_eq : cut kStar / 2 + 1 + s = a₀ + L := by dsimp [s]; omega
  have hshift_zero : ∀ j < s, D (cut kStar / 2 + 1 + j) = 0 := by
    intro j hj
    have hge : a₀ ≤ cut kStar / 2 + 1 + j := by omega
    have hltL : cut kStar / 2 + 1 + j - a₀ < L := by omega
    have heq : a₀ + (cut kStar / 2 + 1 + j - a₀) = cut kStar / 2 + 1 + j := by omega
    rw [← heq]; exact hzeros _ hltL
  have hshift_v : ∀ j : Fin r, D (cut kStar / 2 + 1 + s + j.val) = (v j).val := by
    intro j; rw [hs_eq]; exact hpat j
  refine ⟨kStar, s, hkS_ge_lo, hkS_lt_hi, hkS_next_ge, hodd, hs_lt, hs_eq, hshift_zero, hshift_v, ?_⟩
  intro m hm_pos hm_len hm_lt hm_z hm_v
  have hcut_ge : 2 * (s + r) + 1 ≤ cut kStar := by omega
  apply odd_cut_half_window_captures_all (by omega : 1 ≤ s + r) hcut_ge hodd hm_pos hm_len hm_lt
  intro j
  have hidx_lt : cut kStar / 2 + 1 + j.val < cut kStar := by omega
  rw [stable hidx_lt]
  by_cases hj_s : j.val < s
  · rw [hshift_zero j.val hj_s, hm_z j.val hj_s]
  · let j' : Fin r := ⟨j.val - s, by omega⟩
    have hj_eq : j.val = s + j'.val := by dsimp [j']; omega
    have hD : D (cut kStar / 2 + 1 + j.val) = (v j').val := by
      rw [hj_eq, ← Nat.add_assoc]; exact hshift_v j'
    have hM : (word m).getD (2 * j.val + 1) 0 = (v j').val := by
      rw [hj_eq]; exact hm_v j'
    exact hD.trans hM.symm

/-- Exact-exit batch capture: if a cut `cut k` hits the exact end `2 * (a₀ + L) - 1` of a zero-run
pattern corridor `0^L ++ v` (`a₀ ≥ r + 1`), then EVERY `2r`-digit positive integer `m < a (k + 1)`
whose odd-indexed digits equal `v` (all `9 * 10^(r - 1)` of them simultaneously) already appeared
strictly before step `k`. -/
theorem exact_corridor_exit_captures_all {a₀ L r k : ℕ} (hr : 1 ≤ r) (hroom : r + 1 ≤ a₀ + L)
    (v : Fin r → Fin 10)
    (hpat : ∀ j : Fin r, D (a₀ + L + j.val) = (v j).val)
    (hexit : cut k = 2 * (a₀ + L) - 1)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_len : (word m).length = 2 * r) (hm_lt : m < a (k + 1))
    (hmatch : ∀ j : Fin r, (word m).getD (2 * j.val + 1) 0 = (v j).val) :
    ∃ i < k, a (i + 1) = m := by
  have hodd : cut k % 2 = 1 := by omega
  have hcut_ge : 2 * r + 1 ≤ cut k := by omega
  apply odd_cut_half_window_captures_all hr hcut_ge hodd hm_pos hm_len hm_lt
  intro j
  have hidx_lt : cut k / 2 + 1 + j.val < cut k := by omega
  rw [stable hidx_lt]
  have heq : cut k / 2 + 1 + j.val = a₀ + L + j.val := by omega
  rw [heq, hpat j, hmatch j]

end
end Suffix303

#print axioms Suffix303.even_cut_half_digit_nonzero
#print axioms Suffix303.zero_run_forbids_even_cuts
#print axioms Suffix303.zero_run_interior_term_even_len_and_odd_zeros
#print axioms Suffix303.zero_run_corridor_all_even_lengths
#print axioms Suffix303.infinitely_many_zero_run_pattern_corridors
#print axioms Suffix303.zero_run_corridor_exit_captures_shifted_pattern
#print axioms Suffix303.exact_corridor_exit_captures_all
