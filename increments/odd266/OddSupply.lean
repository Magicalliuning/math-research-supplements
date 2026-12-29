import Occupancy
import Tails

/-!
# A266191. One weighted tail over actual odd choices suffices for small pairs
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
This tests only odd entries. It does not assume a bound on how many
powers of two a ray consumes. The target is H1 of PR #392646.
-/

namespace Odd266.Trace
open OMA.S_oeis_a266191 Odd266.Count
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1

lemma room {d : ℕ} (hd : 1 ≤ d) : 11^d + 3 ≤ 16^d := by
  cases d with
  | zero => omega
  | succ d =>
    have h := Nat.pow_le_pow_left (show 11 ≤ 16 by decide) d
    have : 0 < 11^d := by positivity
    rw [pow_succ,pow_succ]
    omega

/-- Removing each oversized occurrence costs at most two candidate pairs.
We reuse the two residue progressions in Tails.adjacent. -/
lemma pair_bound (d r : ℕ) (hd : 1 ≤ d) (hr : r = 1 ∨ r = 3) :
    11^d / 3 ≤ ((Finset.range (16^d)).filter (fun i =>
      (a (i+2)*a (i+3)).divMaxPow 2 < 256^d ∧
      (a (i+2)*a (i+3)).divMaxPow 2 % 4 = r)).card + 2 * mass (11^d) (16^d) := by
  let J := Finset.range (11^d / 3)
  let S := visits (11^d) (16^d)
  let g := fun j : ℕ => 3*j + (if r = 1 then 1 else 2)
  let A := J.filter (fun j => g j + 2 ∉ S)
  let W := A.filter (fun j => g j + 3 ∉ S)
  have hg : Function.Injective g := by intro i j h; unfold g at h; omega
  have h₁ : J.card ≤ A.card + S.card :=
    retain (g := fun j => g j + 2) (fun i j h => hg (Nat.add_right_cancel h))
  have h₂ : A.card ≤ W.card + S.card :=
    retain (g := fun j => g j + 3) (fun i j h => hg (Nat.add_right_cancel h))
  have hs (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 11^d+3) (h : i ∉ S) :
      (a i).divMaxPow 2 < 16^d := by
    exact lt_of_not_ge (fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hi'⟩,he⟩))
  have hsize := room hd
  refine le_trans (b := W.card + 2 * mass (11^d) (16^d)) ?_ (Nat.add_le_add_right ?_ _)
  · have hp : 0 < 11^d := by positivity
    have h0 : S.card ≤ mass (11^d) (16^d) := occupancy (by omega) hsize
    unfold J at h₁
    rw [Finset.card_range] at h₁
    omega
  · apply Finset.card_le_card_of_injOn g
    · intro j hj
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj,hc⟩ := Finset.mem_filter.mp ha
      have hj' : j < 11^d/3 := Finset.mem_range.mp hj
      have hgj : g j < 11^d := by unfold g; split <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,?_⟩
      · rw [OMA.R_oeis_a266191_R1_H1_R1_H1_R1.core_mul (positive _) (positive (g j+1))]
        exact (Nat.mul_lt_mul_of_lt_of_lt (hs _ (by omega) (by omega) hc)
          (hs _ (by omega) (by omega) hb)).trans_eq (mul_pow 16 16 d).symm
      · rw [residue]
        unfold g
        split_ifs <;> omega
    · exact hg.injOn

/-- A single tail condition over actual odd values, with no pair,
residue or valuation statistic. -/
theorem small_pairs
    (h : ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧ 12 * mass (11^d) (16^d) ≤ 11^d) :
    OMA.R_oeis_a266191_R1_H1_R1.H1 := by
  intro r hr K
  obtain ⟨d,hd,hm⟩ := h (60*K+100)
  have hp := pair_bound d r (by omega) hr
  have hg := (Nat.mul_le_mul_right (10^d) (show 60*K+100 ≤ d+10 by omega)).trans (gap d)
  have hpos : 0 < 10^d := by positivity
  rw [add_mul,mul_assoc] at hg
  refine ⟨d,?_⟩
  dsimp only
  omega

/-- An explicit criterion for the valuation estimate from PR #400372:
only the much further tail of actual odd values above M matters. -/
theorem exponent_tail
    (h : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∃ M : ℕ, 11^d + 3 ≤ M ∧
      cost M + 2 ≤ 2^d ∧ 2 * mass (11^d) M ≤ 10^d) :
    OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2 := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D,fun d hd => ?_⟩
  obtain ⟨M,hM,hc,hb⟩ := hD d hd
  have hp : 0 < 11^d := by positivity
  refine le_trans ?_ ((high_exponents (by omega : 4 ≤ M) hM).trans hb)
  apply Finset.card_le_card_of_injOn (fun i => i+2)
  · intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    have hil := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,hc.trans he⟩
  · exact fun _ _ _ _ he => Nat.add_right_cancel he

end Odd266.Trace
