import ThabitSieveCount
import ThabitUnionEstimate
import ThabitSieveFrequencies

/-! Infinitude of exponents missed by all earlier whole Thabit divisors. -/
namespace ThabitDensityEscape

open ThabitSieveCount (DivisorHit)
open Finset Classical

set_option maxRecDepth 16384 in
/-- A subunit linear coefficient with the stated square-root endpoint error suffices
for arbitrarily late misses. The witness interval below is chosen to absorb all endpoints. -/
theorem escapes_of_quantitative_bound
    (h : ∀ k : ℕ, 10000 ≤ k →
      let X := k^2
      (((range X).filter fun n => ∃ m, DivisorHit m n).card : ℚ) ≤
        (199/200 : ℚ)*X + 3780 + 3*(2*k+36)) :
    ∀ B : ℕ, ∃ n > B, ∀ m, ¬ DivisorHit m n := by
  intro B
  let k := B+10000
  let X := k^2
  let H := (range X).filter fun n => ∃ m, DivisorHit m n
  have bound : (H.card : ℚ) ≤ (199/200 : ℚ)*X + 3780 + 3*(2*k+36) := h k (by dsimp [k]; omega)
  by_contra! cover
  have incl : range X ⊆ range (B+1) ∪ H := by
    intro n hn
    by_cases hb : n ≤ B
    · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,cover n (by omega)⟩))
  have hc : X ≤ B+1+H.card := by
    simpa only [card_range] using ((card_le_card incl).trans (card_union_le (range (B+1)) H))
  have gap : 200 * (B+1+3780+3*(2*k+36)) < X := by
    dsimp [X,k]; ring_nf; omega
  have hc' : (X:ℚ) ≤ B+1+H.card := by exact_mod_cast hc
  have gap' : 200*((B:ℚ)+1+3780+3*(2*k+36)) < X := by exact_mod_cast gap
  linarith

/-- The large-index hypothesis of the quantitative bound follows from the true
period of `2`, since this period is itself a positive exponent returning one. -/
private theorem tail_actual (m : ℕ) (hm : 36 ≤ m) :
    m * (m/2+1) ≤ ThabitEarlierDivisors.period m := by
  have hpos := ThabitEarlierDivisors.period_pos (m:=m) (by omega)
  refine ThabitPeriodBound.period_lower_bound (by omega) hpos ?_
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ThabitEarlierDivisors.period] using
    pow_orderOf_eq_one (2 : ZMod (ThabitNumber.thabitNumber m))

private theorem initial_periods : ThabitSieveCount.HeadPeriods := by
  unfold ThabitSieveCount.HeadPeriods
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ThabitSieveFrequencies.order_eq_table _ (by decide) (by decide)

private theorem small_bounds (i : Fin 9) :
    ThabitUnionEstimate.initialPeriodLower i ≤ ThabitEarlierDivisors.period (6+i) := by
  change _ ≤ orderOf (2 : ZMod (ThabitNumber.thabitNumber (6+i.val)))
  rw [ThabitSieveFrequencies.order_eq_table (6+i.val) (by omega) (by have := i.isLt; omega)]
  exact (show ∀ j : Fin 9, ThabitUnionEstimate.initialPeriodLower j ≤
    ThabitSieveFrequencies.orderTable (6+j.val) by decide +kernel) i

private theorem middle_bounds (m : ℕ) (hm : m ∈ Ico 15 36) :
    10000 ≤ ThabitEarlierDivisors.period m := by
  obtain ⟨hL,hU⟩ := Finset.mem_Ico.mp hm
  exact ThabitSieveFrequencies.order_ge_10000 _ hL (by omega)

/-- The `199/200` linear bound and explicit remainder hold at every positive cutoff. -/
theorem covered_count_bound (X : ℕ) (hX : 0 < X) :
    (((range X).filter fun n => ∃ m, DivisorHit m n).card : ℚ) ≤
      (199/200 : ℚ)*X + 3780 + 3*(((4*X).sqrt : ℚ)+36) := by
  let U := (4*X).sqrt+36
  have hcard := ThabitSieveCount.card_hits_le X U (by dsimp [U]; omega) initial_periods
  have h := ThabitUnionEstimate.union_estimate ThabitEarlierDivisors.period U X
    (by dsimp [U]; omega) hX (fun m hm => ThabitEarlierDivisors.period_pos (by omega))
    small_bounds middle_bounds tail_actual
  have hcast : (((range X).filter fun n => ∃ m, DivisorHit m n).card : ℚ) ≤
      ((X/5060+1)*3780 + ∑ m ∈ Ico 6 U, 3*(X/ThabitEarlierDivisors.period m+1) : ℕ) :=
    Nat.cast_le.mpr hcard
  simpa only [U,Nat.cast_add,Nat.cast_ofNat] using hcast.trans h

/-- Infinitely many exponents have no *whole* earlier Thabit divisor in any of their
three candidates. Individual prime factors of earlier composite terms remain possible. -/
theorem unbounded_escape : ∀ B : ℕ, ∃ n > B, ∀ m, ¬ DivisorHit m n := by
  apply escapes_of_quantitative_bound
  intro k hk
  have h := covered_count_bound (k^2) (by positivity)
  rw [show 4*k^2=(2*k)^2 by ring, Nat.sqrt_eq'] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

#print axioms covered_count_bound
#print axioms unbounded_escape
#print axioms escapes_of_quantitative_bound

end ThabitDensityEscape
