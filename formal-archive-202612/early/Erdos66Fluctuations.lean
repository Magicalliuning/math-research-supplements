import Mathlib

/-! Frequency and deletion estimates for fluctuations of ordered additive counts. -/

namespace Erdos66Fluctuations

open Finset MeasureTheory Set
open scoped Interval ENNReal

/-- Fourier coefficients of the discrepancy of moduli on any finite set of lags
are paid for by the full squared error of the complex squares. -/
theorem lag_budget (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) (S : Finset ℤ) :
    let D := fun t ↦ ((‖F t‖^2 - ‖G t‖ : ℝ) : ℂ)
    (∑ h ∈ S, ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) D h‖^2) ≤
      ∫ t in (0:ℝ)..1, ‖(F t)^2 - G t‖^2 := by
  let D := fun t ↦ ((‖F t‖^2 - ‖G t‖ : ℝ) : ℂ)
  change (∑ h ∈ S, ‖fourierCoeffOn _ D h‖ ^ 2) ≤ _
  have hD : Continuous D := Complex.continuous_ofReal.comp ((hF.norm.pow 2).sub hG.norm)
  have hp := hasSum_sq_fourierCoeffOn (f := D) (by norm_num : (0:ℝ) < 1)
      ((memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).2
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).1
          ((hD.norm.pow 2).intervalIntegrable ..)))
  have bound := hp.summable.sum_le_tsum S (fun i _ ↦ sq_nonneg _)
  rw [hp.tsum_eq] at bound
  simp only [sub_zero, inv_one, one_smul] at bound
  apply bound.trans
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hD.norm.pow 2).intervalIntegrable ..) ((((hF.pow 2).sub hG).norm.pow 2).intervalIntegrable ..)
  intro t _
  have rev := abs_norm_sub_norm_le ((F t)^2) (G t)
  rw [norm_pow] at rev
  change ‖D t‖^2 ≤ ‖(F t)^2 - G t‖^2
  simpa only [D, Complex.norm_real, Real.norm_eq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) rev 2

/-- At zero lag the estimate compares the integrated squared modulus of the
factor with the integrated modulus of the desired convolution. -/
theorem mass_floor (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) :
    ((∫ t in (0:ℝ)..1, ‖F t‖^2) - ∫ t in (0:ℝ)..1, ‖G t‖)^2 ≤
      ∫ t in (0:ℝ)..1, ‖(F t)^2 - G t‖^2 := by
  have h := lag_budget F G hF hG {0}
  simp only [sum_singleton, fourierCoeffOn_eq_integral, neg_zero, fourier_zero,
    sub_zero, div_one, one_smul] at h
  have hf : IntervalIntegrable (fun t ↦ ‖F t‖^2) volume 0 1 :=
    (show Continuous (fun t ↦ ‖F t‖^2) by fun_prop).intervalIntegrable ..
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub hf (hG.norm.intervalIntegrable ..)] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- The mean part of a squared error is orthogonal to its centered part. -/
theorem centered_energy {ι : Type*} (S : Finset ι) (w x : ι → ℝ) (m : ℝ)
    (hw : ∑ i ∈ S, w i = 1) (hm : ∑ i ∈ S, w i*x i = m) :
    (∑ i ∈ S, w i*x i^2) = m^2 + ∑ i ∈ S, w i*(x i-m)^2 := by
  have expand (i : ι) : w i*(x i-m)^2 = w i*x i^2 - (w i*x i)*(2*m) + w i*m^2 := by ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hw, hm]
  ring

/-- Deleting one coordinate can reduce the excess above a fixed level by at
most the number of appearances of that coordinate in the row. -/
theorem excess_loss (count lost level : ℝ) (hl : 0 ≤ lost) :
    0 ≤ max (count-level) 0 - max (count-lost-level) 0 ∧
    max (count-level) 0 - max (count-lost-level) 0 ≤ lost := by
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · by_cases h : count ≤ level
    · rw [max_eq_right (by linarith : count-level ≤ 0), max_eq_right (by linarith : count-lost-level ≤ 0)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ count-level)]
      linarith [le_max_left (count-lost-level) 0]

/-- A sum over both endpoints in each chosen distinct pair counts it twice. -/
theorem endpoint_budget {ι : Type*} [DecidableEq ι] (V : Finset ι) (E : Finset (ι × ι))
    (ok : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    (∑ v ∈ V, (E.filter fun e ↦ e.1 = v ∨ e.2 = v).card) = 2 * E.card := by
  simp only [card_filter]
  rw [sum_comm]
  have counts (e : ι × ι) (he : e ∈ E) :
      (∑ v ∈ V, if e.1 = v ∨ e.2 = v then 1 else 0) = (2 : ℕ) := by
    obtain ⟨ha,hb,hne⟩ := ok e he
    have split (v : ι) : (if e.1 = v ∨ e.2 = v then 1 else 0) =
        (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
      split_ifs <;> grind
    simp_rw [split]
    simp [sum_add_distrib, ha, hb]
  simpa [Nat.mul_comm] using sum_congr (s₁ := E) rfl counts

/-- A maximal disjoint collection meets every witness. This converts a uniform
incidence bound into a bound on the total number of old collisions. -/
theorem witness_cover {ι : Type*} [DecidableEq ι] (W M : Finset (Finset ι)) (arity degree : ℕ)
    (size : ∀ e ∈ M, e.card ≤ arity)
    (hit : ∀ w ∈ W, ∃ e ∈ M, ∃ v ∈ e, v ∈ w)
    (inc : ∀ v, (W.filter fun w ↦ v ∈ w).card ≤ degree) :
    W.card ≤ M.card * arity * degree := by
  classical
  let V := M.biUnion id
  have cover : W ⊆ V.biUnion (fun v ↦ W.filter fun w ↦ v ∈ w) := by
    intro w hw
    obtain ⟨e,he,v,hv,hvw⟩ := hit w hw
    exact mem_biUnion.mpr ⟨v,mem_biUnion.mpr ⟨e,he,hv⟩,mem_filter.mpr ⟨hw,hvw⟩⟩
  have vertices : V.card ≤ M.card*arity := by
    calc V.card ≤ ∑ e ∈ M, e.card := card_biUnion_le
         _ ≤ ∑ _e ∈ M, arity := sum_le_sum size
         _ = _ := by simp
  calc W.card ≤ _ := card_le_card cover
       _ ≤ ∑ v ∈ V, (W.filter fun w ↦ v ∈ w).card := card_biUnion_le
       _ ≤ ∑ _v ∈ V, degree := sum_le_sum (fun v _ ↦ inc v)
       _ = V.card * degree := by simp
       _ ≤ _ := Nat.mul_le_mul_right degree vertices

/-- Two inserted upper endpoints hit an unintended sum only if the two
reservoir partners represent one prescribed old sum. -/
theorem reservoir_pairs (U V : Finset ℤ) (n s m : ℤ) :
    ((U ×ˢ V).filter fun p ↦ (n-p.1)+(s-p.2)=m) =
      ((U ×ˢ V).filter fun p ↦ p.1+p.2=n+s-m) := by
  ext p
  simp only [mem_filter]
  exact and_congr_right (fun _ ↦ by omega)

end Erdos66Fluctuations

#print axioms Erdos66Fluctuations.lag_budget
#print axioms Erdos66Fluctuations.centered_energy
#print axioms Erdos66Fluctuations.excess_loss
#print axioms Erdos66Fluctuations.endpoint_budget

#print axioms Erdos66Fluctuations.mass_floor

#print axioms Erdos66Fluctuations.witness_cover
#print axioms Erdos66Fluctuations.reservoir_pairs
