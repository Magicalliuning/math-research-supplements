import YangMillsPeriodicHeat

/-! A finite-state Gibbs family tests the order of the two limits. The
ground eigenvalue is simple. Every excited energy is at least one, but a
bounded observable swapping excited doublets detects a common sequence of
transition energies tending to zero in the limiting thermal readings. -/
namespace YangMillsThermalMultiplicity
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
noncomputable section

def period (N : ℕ) : ℝ := (N:ℝ) * Real.log 2
def delta (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹
def weight (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)
def multiplicity (N j : ℕ) : ℕ := 2^(N-(j+1))
def partition (N : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range N, weight j * (1+Real.exp (-(period N)*delta j))
def forward (N : ℕ) : Measure ℝ :=
  ∑ j ∈ Finset.range N, ENNReal.ofReal (weight j / partition N) • Measure.dirac (delta j)

theorem boltzmann_multiplicity {N j : ℕ} (hj : j < N) :
    (multiplicity N j : ℝ) * Real.exp (-period N) = weight j := by
  rw [period,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  change ((2^(N-(j+1)) : ℕ) : ℝ) * (2^N : ℝ)⁻¹ = _
  push_cast
  rw [← div_eq_mul_inv,div_eq_iff (by positivity : (2:ℝ)^N ≠ 0)]
  have k : N-(j+1)+(j+1) = N := Nat.sub_add_cancel (by omega)
  conv_rhs => rw [← k, pow_add]
  simp only [weight, one_div, inv_pow]
  field_simp

private theorem positive_weight (j : ℕ) : 0 < weight j := by unfold weight; positivity
private theorem pos_delta (j : ℕ) : 0 < delta j := by unfold delta; positivity

private theorem geom (N : ℕ) : (∑ j ∈ Finset.range N, weight j) = 1-(1/2:ℝ)^N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; simp only [weight,pow_succ]; ring

theorem partition_bounds (N : ℕ) : 1 ≤ partition N ∧ partition N ≤ 3 := by
  have be (j : ℕ) : Real.exp (-(period N)*delta j) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))) (pos_delta j).le
  have pos (j : ℕ) : 0 ≤ weight j * (1+Real.exp (-(period N)*delta j)) :=
    mul_nonneg (positive_weight j).le (by positivity)
  have le := Finset.sum_le_sum (s := Finset.range N) fun j _ =>
    mul_le_mul_of_nonneg_left (show 1+Real.exp (-(period N)*delta j) ≤ 2 by linarith [be j]) (positive_weight j).le
  rw [← Finset.sum_mul,geom] at le
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => pos j)
  · unfold partition
    linarith [show 0 ≤ (1/2:ℝ)^N by positivity]

theorem fixed_atom {N j : ℕ} (h : j < N) :
    ENNReal.ofReal (weight j / 3) ≤ forward N {delta j} := by
  have z := partition_bounds N
  have w := positive_weight j
  have bound := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left w.le
    (lt_of_lt_of_le zero_lt_one z.1) z.2)
  apply bound.trans
  unfold forward
  rw [Measure.finsetSum_apply]
  have hj := Finset.single_le_sum (f := fun k : ℕ =>
    (ENNReal.ofReal (weight k / partition N) • Measure.dirac (delta k)) ({delta j} : Set ℝ))
    (fun _ _ => bot_le) (Finset.mem_range.mpr h)
  simpa using hj

/-- For every candidate gap there is one fixed compact interior window
whose Gibbs transition weight stays uniformly positive as the period grows. -/
theorem persistent_window (m : ℝ) (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ a < m ∧ ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ N : ℕ in atTop, c ≤ forward N (Icc a a) := by
  obtain ⟨j,hj⟩ := exists_nat_gt m⁻¹
  refine ⟨delta j,pos_delta j,?_,ENNReal.ofReal (weight j/3),
    ENNReal.ofReal_pos.mpr (div_pos (positive_weight _) (by norm_num)),?_⟩
  · unfold delta
    rw [inv_lt_comm₀ (by positivity) hm]
    linarith
  · filter_upwards [eventually_gt_atTop j] with N hN
    simpa using fixed_atom hN

end
end YangMillsThermalMultiplicity
