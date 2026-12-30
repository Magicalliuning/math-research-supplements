import Midpoint
import OMAReductions.R_oeis_a266191_R1_H1_R1

/-!
# Comparison with the earlier byte hypotheses
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Based on @MonMothma1ABY's PR #392646, including its finite lift count
and its argument for the levels above the full product.
Neither pair of analytic hypotheses is assumed to have been proved.
-/

namespace Odd266Comparison
open OMA.S_oeis_a266191
open Classical

noncomputable def P (i : ℕ) := (a (i+2) * a (i+3)).divMaxPow 2

noncomputable def window (u d : ℕ) : Finset ℕ :=
  (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)

noncomputable def count (u d j : ℕ) : ℕ :=
  ((window u d).filter (fun i => IsFibbinary (u * P i % (4*256^j)))).card

noncomputable def loss (f : ℕ → ℕ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, 10^j * (f j - 10 * f (j+1))

lemma geom (m C : ℕ) :
    (∑ j ∈ Finset.range m, 10^j * (C * 8^(m-j))) + 4 * C * 8^m =
    4 * C * 10^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul]
    simp_rw [show ∀ j : ℕ, 10^(j+1) * (C * 8^(m-j)) =
      10 * (10^j * (C * 8^(m-j))) from fun j => by rw [pow_succ']; ring]
    rw [← Finset.mul_sum, pow_succ, pow_succ]
    nlinarith only [congrArg (10 * ·) ih]

lemma loss_le (f : ℕ → ℕ) (m C : ℕ)
    (h : ∀ j, f j ≤ 10 * f (j+1) + C * 8^(m-j)) :
    loss f m ≤ 4 * C * 10^m := by
  rw [← geom]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_left _ (by have := h j; omega)

lemma initial (u d : ℕ) (hu : Odd u) : count u d 0 = (window u d).card := by
  unfold count
  rw [Finset.filter_true_of_mem]
  intro i hi
  exact OMA.R_oeis_a266191_R1_H1_R1.start_bits hu (Finset.mem_filter.mp hi).2.2

/-- The old comparison implies a per-byte inequality at u.
The large-modulus case follows by exact truncation. -/
lemma old_step (old : OMA.R_oeis_a266191_R1_H1_R1.H2) (u : ℕ) (hu : Odd u) :
    ∃ C : ℕ, ∀ d j, count u d j ≤ 10 * count u d (j+1) + C * 8^(d-j) := by
  obtain ⟨C,hC⟩ := old u hu
  refine ⟨C, fun d j => ?_⟩
  have hu' := Nat.odd_iff.mp hu
  have ho (i : ℕ) (hi : i ∈ window u d) : Odd (P i) := by
    have hr : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
    exact Nat.odd_iff.mpr (by omega)
  by_cases h : 4 * 256^j < u * 256^d
  · have hsum : 34 * count u d j ≤ 340 * count u d (j+1) + C * 8^(d-j) := by
      unfold count
      rw [pow_succ, ← mul_assoc 4]
      exact (OMA.R_oeis_a266191_R1_H1_R1.lift_sum (window u d) P ho u j).trans (hC d j h)
    omega
  · have hle : count u d j ≤ count u d (j+1) := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
      have hp : P i < 256^d := (Finset.mem_filter.mp hi).2.1
      have ht := (Nat.mul_lt_mul_of_pos_left hp (show 0 < u by omega)).trans_le (le_of_not_gt h)
      have ht' : u * P i < 4 * 256^(j+1) := by rw [pow_succ, ← mul_assoc]; omega
      rw [Nat.mod_eq_of_lt ht] at hf
      exact Finset.mem_filter.mpr ⟨hi, by rwa [Nat.mod_eq_of_lt ht']⟩
    omega

/-- Control over every suffix, not just the midpoint. -/
theorem tail (old : OMA.R_oeis_a266191_R1_H1_R1.H2) (u : ℕ) (hu : Odd u) :
    ∃ C : ℕ, ∀ d k L : ℕ, loss (fun j => count u d (k+j)) (d-k+L) ≤
      4 * C * 10^(d-k+L) := by
  obtain ⟨C,hC⟩ := old_step old u hu
  refine ⟨C, fun d k L => loss_le _ _ _ ?_⟩
  intro j
  exact (hC d (k+j)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) _)

/-- Even the starting depth may be chosen freely as a function of d. -/
theorem supply (small : OMA.R_oeis_a266191_R1_H1_R1.H1)
    (old : OMA.R_oeis_a266191_R1_H1_R1.H2) (u : ℕ) (hu : Odd u)
    (k : ℕ → ℕ) (hk : ∀ d, k d ≤ d) (K : ℕ) :
    ∃ d : ℕ, K * 10^(d-k d) < count u d (k d) := by
  obtain ⟨C,hC⟩ := old_step old u hu
  have hu' := Nat.odd_iff.mp hu
  obtain ⟨d, hd⟩ := small (u%4) (by omega) (K+4*C)
  change (K+4*C)*10^d < (window u d).card at hd
  rw [← initial u d hu, add_mul] at hd
  have hl := loss_le (count u d) d C (hC d)
  have hs : loss (count u d) (k d) ≤ loss (count u d) d := by
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (hk d))
  have hb : count u d 0 ≤ 10^(k d) * count u d (k d) + loss (count u d) (k d) :=
    OMA.R_oeis_a266191_R2_H3_R1.cumulative_bound _ _
  refine ⟨d, ?_⟩
  by_contra! h
  have h' := Nat.mul_le_mul_left (10^(k d)) h
  rw [mul_left_comm (10^(k d)) K, ← pow_add, Nat.add_sub_of_le (hk d)] at h'
  omega

theorem comparison (small : OMA.R_oeis_a266191_R1_H1_R1.H1)
    (old : OMA.R_oeis_a266191_R1_H1_R1.H2) :
    OMA.R_oeis_a266191_R2_H3_R1.H1 ∧ OMA.R_oeis_a266191_R2_H3_R1.H2 := by
  constructor
  · intro u _ hu _ K
    exact supply small old u hu (· / 2) (by intro d; omega) K
  · intro u _ hu _
    obtain ⟨C,hC⟩ := tail old u hu
    let L := Nat.log 256 u + 1
    refine ⟨2 * (4 * C) * 10^L, fun d => ?_⟩
    change 2 * loss (fun j => count u d (d/2+j)) (d-d/2+L) ≤
      count u d (d/2+0) + 2 * (4 * C) * 10^L * 10^(d-d/2)
    refine (Nat.mul_le_mul_left 2 (hC d (d/2) L)).trans ?_
    rw [pow_add]
    exact le_trans (le_of_eq (by ring)) (Nat.le_add_left _ _)

end Odd266Comparison
