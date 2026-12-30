import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

/-! A common error envelope turns independent finite candidates into one infinite set. -/

open Finset Filter Set AdditiveCombinatorics
open scoped Topology Classical

namespace Erdos66FiniteCriterion

private theorem count_congr {A B : Set ℕ} {n : ℕ}
    (h : ∀ i ≤ n, i ∈ A ↔ i ∈ B) : sumRep A n = sumRep B n := by
  rw [sumRep_def, sumRep_def]
  congr 1
  ext ⟨x,y⟩
  simp only [Finset.mem_filter, Finset.mem_antidiagonal]
  by_cases he : x+y=n
  · rw [h x (by omega),h y (by omega)]
  · simp [he]

private def selected (w : ℕ → Bool) : Set ℕ := {i | w i = true}

private theorem continuous_count (n : ℕ) : Continuous (fun w : ℕ → Bool ↦ sumRep (selected w) n) := by
  let restrict (w : ℕ → Bool) : Fin (n+1) → Bool := fun i ↦ w i.val
  let count (v : Fin (n+1) → Bool) := sumRep {i : ℕ | ∃ h : i < n+1, v ⟨i,h⟩ = true} n
  have hc : Continuous count := continuous_of_discreteTopology
  have hr : Continuous restrict := continuous_pi fun i ↦ continuous_apply i.val
  convert hc.comp hr using 1
  ext w
  apply count_congr
  intro i hi
  simp [selected,restrict,hi]

/-- Each finite initial interval may use a different candidate, with the same allowed counts. -/
theorem realize (good : ℕ → Set ℕ)
    (hfin : ∀ H : ℕ, ∃ B : Finset ℕ, ∀ n ≤ H, sumRep (B : Set ℕ) n ∈ good n) :
    ∃ A : Set ℕ, ∀ n, sumRep A n ∈ good n := by
  classical
  let F (H : ℕ) : Set (ℕ → Bool) := {w | ∀ n ≤ H, sumRep (selected w) n ∈ good n}
  have closed (H : ℕ) : IsClosed (F H) := by
    have he : F H = ⋂ n : Fin (H+1), {w : ℕ → Bool | sumRep (selected w) n.val ∈ good n.val} := by
      ext w
      simp only [F,Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun h n ↦ h n.val (by have := n.isLt; omega),fun h n hn ↦ h ⟨n,by omega⟩⟩
    rw [he]
    exact isClosed_iInter fun n ↦ (isClosed_discrete (good n.val)).preimage (continuous_count n.val)
  have nonempty (H : ℕ) : (F H).Nonempty := by
    obtain ⟨B,hB⟩ := hfin H
    let w (i : ℕ) := decide (i ∈ B)
    have he : selected w = (B : Set ℕ) := by ext i; simp [selected,w]
    refine ⟨w, fun n hn ↦ ?_⟩
    rw [he]
    exact hB n hn
  have dec (H : ℕ) : F (H+1) ⊆ F H := fun _ h n hn ↦ h n (by omega)
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F dec nonempty (closed 0).isCompact closed
  exact ⟨selected w,fun n ↦ (Set.mem_iInter.mp hw n) n le_rfl⟩

/-- The envelope is chosen before the truncation horizon and is common to all finite candidates. -/
theorem finite_criterion (c : ℝ) :
    (∃ A : Set ℕ, Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) ↔
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ H : ℕ, ∃ B : Finset ℕ,
      B ⊆ Finset.range (H+1) ∧
      ∀ n ≤ H, |(sumRep (B : Set ℕ) n : ℝ) / Real.log n - c| ≤ d n := by
  classical
  constructor
  · rintro ⟨A,ha⟩
    refine ⟨fun n ↦ |(sumRep A n : ℝ) / Real.log n - c|, ?_, ?_⟩
    · simpa only [sub_self,abs_zero] using
        (ha.sub (tendsto_const_nhds (x := c))).abs
    · intro H
      let B := (Finset.range (H+1)).filter (· ∈ A)
      refine ⟨B,Finset.filter_subset _ _,fun n hn ↦ ?_⟩
      have he : sumRep (B : Set ℕ) n = sumRep A n := by
        apply count_congr
        intro i hi
        simp [B,hi.trans hn]
      rw [he]
  · rintro ⟨d,hd,hfin⟩
    let good (n : ℕ) : Set ℕ := {r | |(r : ℝ) / Real.log n - c| ≤ d n}
    obtain ⟨A,hA⟩ := realize good (fun H ↦ by
      obtain ⟨B,_,hB⟩ := hfin H
      exact ⟨B,hB⟩)
    refine ⟨A,Metric.tendsto_atTop.mpr ?_⟩
    intro ε hε
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hd ε hε
    refine ⟨M,fun n hn ↦ ?_⟩
    have he := hM n hn
    rw [Real.dist_eq,sub_zero] at he
    rw [Real.dist_eq]
    exact (hA n).trans_lt ((le_abs_self _).trans_lt he)

/-- The full nonzero-constant question, with the same quantifier order as the upstream theorem. -/
theorem original_iff_finite :
    (∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) ↔
    ∃ (c : ℝ) (d : ℕ → ℝ), c ≠ 0 ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ H : ℕ, ∃ B : Finset ℕ, B ⊆ Finset.range (H+1) ∧
        ∀ n ≤ H, |(sumRep (B : Set ℕ) n : ℝ) / Real.log n - c| ≤ d n := by
  constructor
  · rintro ⟨A,c,hc,ha⟩
    obtain ⟨d,hd,hf⟩ := (finite_criterion c).mp ⟨A,ha⟩
    exact ⟨c,d,hc,hd,hf⟩
  · rintro ⟨c,d,hc,hd,hf⟩
    obtain ⟨A,ha⟩ := (finite_criterion c).mpr ⟨d,hd,hf⟩
    exact ⟨A,c,hc,ha⟩

end Erdos66FiniteCriterion
