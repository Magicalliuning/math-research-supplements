import SharpLength
/-!
# Two-sided sharp bounds on total tape length `cut N` and bulk term widths

Derives the unconditional two-sided sandwich on the cumulative digit length `cut N`
of OEIS A303462 from injectivity and `SharpLength.length_le_three_halves_log10`:

* `short_term_count_le`: at most `10^k` terms `p < N` have `(W p).length ≤ k`.
* `bulk_length_lower_card`: for every `N ≥ 10`, at least `9/10` of the first `N`
  terms have length `≥ Nat.log 10 N` (`9 * N ≤ 10 * #{p < N : Nat.log 10 N ≤ (W p).length}`).
* `cut_ge_log10`: unconditional lower bound `9 * N * Nat.log 10 N ≤ 9 * cut N + N`
  for all `N ≥ 1` (i.e. `cut N / N ≥ ⌊log₁₀ N⌋ - 1/9`).
* `cut_le_three_halves_log10`: sharp upper bound
  `2 * cut N ≤ N * (3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220)`
  (improving `LongPrefix.cut_le_log10` and `SharpLength.cut_le_two_log10` from `2 log₁₀ N`
  to `(3/2) log₁₀ N + O(log log N)`).
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- At most `10^k` terms `p < N` have digit length `≤ k`. -/
theorem short_term_count_le (N k : ℕ) :
    ((Finset.range N).filter fun p => (W p).length ≤ k).card ≤ 10 ^ k := by
  let S := (Finset.range N).filter fun p => (W p).length ≤ k
  have hcard : S.card ≤ (Finset.range (10 ^ k)).card := by
    apply Finset.card_le_card_of_injOn (fun p => a (p + 1))
    · intro p hp
      have hlen : (W p).length ≤ k := (Finset.mem_filter.mp hp).2
      have hlt : a (p + 1) < 10 ^ (W p).length := by
        simpa [W, word, List.length_reverse] using
          Nat.lt_base_pow_length_digits (b := 10) (m := a (p + 1)) (by decide)
      exact Finset.mem_range.mpr (hlt.trans_le (Nat.pow_le_pow_right (by decide) hlen))
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hp₁).1
      have h2 : p₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp hp₂).1
      have eq1 := terms_getD_eq_a (n := p₁ + 1) (N := N) (by omega) (by omega)
      have eq2 := terms_getD_eq_a (n := p₂ + 1) (N := N) (by omega) (by omega)
      have i1 : p₁ < (terms N).length := by rw [terms_length]; exact h1
      have i2 : p₂ < (terms N).length := by rw [terms_length]; exact h2
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ i1] at eq1
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ i2] at eq2
      exact (good N).1.1.getElem_inj_iff.mp (eq1.trans (heq.trans eq2.symm))
  simpa only [Finset.card_range] using hcard

private theorem sum_pow_ten_lt (t : ℕ) : 9 * ∑ k ∈ Finset.range t, 10 ^ k + 1 = 10 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem cut_eq_sum_len (N : ℕ) : cut N = ∑ p ∈ Finset.range N, (W p).length := by
  induction N with
  | zero => simp [cut, stream, terms, tape]
  | succ N ih =>
    rw [add, ih, Finset.sum_range_succ]

/-- For every `N ≥ 10`, at least `9/10` of the first `N` terms have length `≥ Nat.log 10 N`. -/
theorem bulk_length_lower_card {N : ℕ} (hN : 10 ≤ N) :
    9 * N ≤ 10 * ((Finset.range N).filter fun p => Nat.log 10 N ≤ (W p).length).card := by
  let t := Nat.log 10 N
  have ht1 : 1 ≤ t := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have h10t : 10 ^ t ≤ N := Nat.pow_log_le_self 10 (by omega)
  have h10tm : 10 * 10 ^ (t - 1) ≤ N := by
    have : 10 * 10 ^ (t - 1) = 10 ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  have hshort : ((Finset.range N).filter fun p => (W p).length ≤ t - 1).card ≤ 10 ^ (t - 1) :=
    short_term_count_le N (t - 1)
  have hpart :
      ((Finset.range N).filter fun p => (W p).length ≤ t - 1).card +
      ((Finset.range N).filter fun p => t ≤ (W p).length).card = N := by
    have hdisj : Disjoint
        ((Finset.range N).filter fun p => (W p).length ≤ t - 1)
        ((Finset.range N).filter fun p => t ≤ (W p).length) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hunion :
        ((Finset.range N).filter fun p => (W p).length ≤ t - 1) ∪
        ((Finset.range N).filter fun p => t ≤ (W p).length) = Finset.range N := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : (W p).length ≤ t - 1
        · exact .inl ⟨h, hle⟩
        · exact .inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  change 9 * N ≤ 10 * ((Finset.range N).filter fun p => t ≤ (W p).length).card
  omega

/-- Unconditional sharp lower bound on `cut N`: `9 * N * Nat.log 10 N ≤ 9 * cut N + N`
for every `N ≥ 1`. -/
theorem cut_ge_log10 {N : ℕ} (hN : 1 ≤ N) :
    9 * N * Nat.log 10 N ≤ 9 * cut N + N := by
  let t := Nat.log 10 N
  have h10t : 10 ^ t ≤ N := Nat.pow_log_le_self 10 (by omega)
  have hlayer (k : ℕ) :
      N ≤ 10 ^ k + ((Finset.range N).filter fun p => k < (W p).length).card := by
    have hshort := short_term_count_le N k
    have hpart :
        ((Finset.range N).filter fun p => (W p).length ≤ k).card +
        ((Finset.range N).filter fun p => k < (W p).length).card = N := by
      have hdisj : Disjoint
          ((Finset.range N).filter fun p => (W p).length ≤ k)
          ((Finset.range N).filter fun p => k < (W p).length) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
      have hunion :
          ((Finset.range N).filter fun p => (W p).length ≤ k) ∪
          ((Finset.range N).filter fun p => k < (W p).length) = Finset.range N := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : (W p).length ≤ k
          · exact .inl ⟨h, hle⟩
          · exact .inr ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    omega
  have hsum_layers :
      ∑ k ∈ Finset.range t, ((Finset.range N).filter fun p => k < (W p).length).card ≤ cut N := by
    rw [cut_eq_sum_len]
    calc ∑ k ∈ Finset.range t, ((Finset.range N).filter fun p => k < (W p).length).card
        = ∑ k ∈ Finset.range t, ∑ p ∈ Finset.range N, if k < (W p).length then 1 else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_boole]; simp
      _ = ∑ p ∈ Finset.range N, ∑ k ∈ Finset.range t, if k < (W p).length then 1 else 0 :=
            Finset.sum_comm
      _ ≤ ∑ p ∈ Finset.range N, (W p).length := by
            apply Finset.sum_le_sum; intro p _
            rw [Finset.sum_boole]
            have hsub : (Finset.range t).filter (fun k => k < (W p).length) ⊆
                Finset.range (W p).length := fun k hk =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            simpa only [Finset.card_range, Nat.cast_id] using Finset.card_le_card hsub
  have hsum_N : N * t ≤ (∑ k ∈ Finset.range t, 10 ^ k) + cut N := by
    calc N * t = ∑ _k ∈ Finset.range t, N := by simp [mul_comm]
      _ ≤ ∑ k ∈ Finset.range t, (10 ^ k + ((Finset.range N).filter fun p => k < (W p).length).card) :=
          Finset.sum_le_sum fun k _ => hlayer k
      _ = (∑ k ∈ Finset.range t, 10 ^ k) +
          ∑ k ∈ Finset.range t, ((Finset.range N).filter fun p => k < (W p).length).card :=
          Finset.sum_add_distrib
      _ ≤ (∑ k ∈ Finset.range t, 10 ^ k) + cut N := Nat.add_le_add_left hsum_layers _
  have hgeom := sum_pow_ten_lt t
  have hmul : 9 * (N * t) ≤ 9 * (∑ k ∈ Finset.range t, 10 ^ k) + 9 * cut N := by
    have := Nat.mul_le_mul_left 9 hsum_N
    rw [Nat.mul_add] at this; exact this
  change 9 * N * t ≤ 9 * cut N + N
  rw [Nat.mul_assoc]
  omega

/-- Sharp `(3/2) log₁₀ N + O(log log N)` upper bound on total tape length `cut N`. -/
theorem cut_le_three_halves_log10 (N : ℕ) :
    2 * cut N ≤
      N * (3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220) := by
  rw [cut_eq_sum_len, Finset.mul_sum]
  calc ∑ p ∈ Finset.range N, 2 * (W p).length
      ≤ ∑ _p ∈ Finset.range N,
          (3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220) := by
        apply Finset.sum_le_sum; intro p hp
        exact length_le_three_halves_log10 (Finset.mem_range.mp hp)
    _ = N * (3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220) := by
        simp

end
end Suffix303
#print axioms Suffix303.short_term_count_le
#print axioms Suffix303.bulk_length_lower_card
#print axioms Suffix303.cut_ge_log10
#print axioms Suffix303.cut_le_three_halves_log10
