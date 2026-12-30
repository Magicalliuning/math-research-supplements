import ThabitMixedSeedEstimate
import Mathlib.Data.Nat.Sqrt

/-! Explicit count of positive exponents passing all whole-seed tests, up to an arbitrary cutoff. -/
namespace ThabitMixedSeedAllCutoffs
open Finset Classical
open ThabitSmoothCompleteEscape (Clear)
open ThabitMixedSeedCounting (bad)

noncomputable def survivors (N : ℕ) := (range N).filter (fun n => 0 < n ∧ Clear n)

private theorem partition_bound (X N : ℕ) (le : X ≤ N) : X ≤ 1+(survivors N).card+(bad X).card := by
  have sub : range X ⊆ ({0} ∪ survivors N) ∪ bad X := by
    intro n mem
    have lt := mem_range.mp mem
    by_cases pos : 0 < n
    · by_cases clear : Clear n
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),pos,clear⟩))))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem,pos,clear⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_singleton.mpr (by omega)))))
  have h := (card_le_card sub).trans (card_union_le _ _)
  have f := card_union_le ({0}:Finset ℕ) (survivors N)
  simp only [card_range,card_singleton] at h f
  omega

theorem lower (budget : ThabitMixedSeedEstimate.Budget) (N : ℕ) :
    N ≤ 200*(survivors N).card + 3202*N.sqrt + 2934000 := by
  let k := N.sqrt
  have sub := partition_bound (k^2) N (by simpa [k,pow_two] using Nat.sqrt_le N)
  have next : N < (k+1)^2 := by simpa [k,pow_two] using Nat.lt_succ_sqrt N
  have low : N ≤ k^2+2*k := by nlinarith only [next]
  have cnt := ThabitMixedSeedEstimate.covered budget k
  have part : ((k:ℚ)^2) ≤ 1 + (survivors N).card + (bad (k^2)).card := by exact_mod_cast sub
  have magnitude : (N:ℚ) ≤ (k:ℚ)^2+2*k := by exact_mod_cast low
  exact_mod_cast (show (N:ℚ) ≤ 200*(survivors N).card+3202*k+2934000 by linarith only [part,cnt,magnitude])

#print axioms lower
end ThabitMixedSeedAllCutoffs
