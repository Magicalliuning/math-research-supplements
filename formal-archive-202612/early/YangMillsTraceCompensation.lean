import Mathlib

namespace YangMillsTraceCompensation
open Filter Set
open scoped Topology
noncomputable section

/-- Columns are the true readings of the chosen high-mass windows. A
small error in any finite list of readings can be repaired with strictly
positive multiplicative factors on those windows. -/
theorem repair {n : ℕ} (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    ∀ᶠ error : Fin n → ℝ in 𝓝 0, ∃ factor : Fin n → ℝ,
      (∀ j, 0 < factor j) ∧ A (factor - 1) = error := by
  have hj (j : Fin n) : ∀ᶠ e : Fin n → ℝ in 𝓝 0, -1 < A.symm e j := by
    have cont : Continuous (fun e : Fin n → ℝ => A.symm e j) :=
      (continuous_apply j).comp A.symm.continuous
    exact cont.continuousAt.eventually (Ioi_mem_nhds (show (-1:ℝ) < A.symm 0 j by simp))
  filter_upwards [eventually_all.mpr hj] with e he
  refine ⟨1 + A.symm e, ?_, ?_⟩
  · intro j
    change 0 < 1 + A.symm e j
    linarith [he j]
  · simp

/-- Distinct exponential rates isolate the slowest surviving coefficient
on any unbounded sequence of physical masses. -/
theorem slowest_coefficient {n : ℕ} (f : Fin n → ℕ → ℝ) (a : Fin n → ℝ)
    (j : Fin n) (nz : ∀ᶠ k in atTop, f j k ≠ 0)
    (small : ∀ i, i ≠ j → a i ≠ 0 → Tendsto (fun k => f i k / f j k) atTop (𝓝 0))
    (rel : ∀ᶠ k in atTop, ∑ i, a i * f i k = 0) : a j = 0 := by
  let lim (i : Fin n) := if i = j then a j else 0
  have each (i : Fin n) : Tendsto (fun k => a i * (f i k / f j k)) atTop (𝓝 (lim i)) := by
    by_cases eq : i = j
    · subst i
      apply tendsto_const_nhds.congr'
      filter_upwards [nz] with k hk
      simp [lim, hk]
    · by_cases h : a i = 0
      · simp [lim, eq, h]
      · simpa [lim, eq] using (small i eq h).const_mul (a i)
  have total := tendsto_finsetSum Finset.univ (fun i _ => each i)
  have zero : ∀ᶠ k in atTop, (∑ i, a i * (f i k / f j k)) = 0 := by
    filter_upwards [rel] with k hk
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hk, zero_div]
  have same := tendsto_nhds_unique total ((tendsto_const_nhds (x := (0 : ℝ))).congr' (zero.mono fun _ h => h.symm))
  simpa [lim] using same
end
end YangMillsTraceCompensation
