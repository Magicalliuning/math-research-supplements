import YangMillsRestRotation
import Mathlib

namespace YangMillsMovingWindow
open MeasureTheory Set Filter
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsLightfrontWindow
open scoped Topology
noncomputable section

/-- Once the Fourier variable is rescaled, this controls its weighted
absolute integral using one Schwartz seminorm, at fixed physical cutoff. -/
theorem scaled_weight (D : ℕ) {ε x : ℝ} (he : 0<ε) (h1 : ε≤1) (hx : 0≤x) :
    (1+x/ε)^D ≤ (1+x)^D/ε^D := by
  rw [←div_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply (le_div_iff₀ he).mpr
  field_simp
  nlinarith

/-- R=2^(n²) beats each fixed polynomial loss in inverse resolution.
The remaining factor is at most 2^(-n) after any prescribed rescaling. -/
theorem separation_budget (n d k : ℕ) (hn : d+k+1 ≤ n) :
    (2:ℝ)^(d*n)*(2:ℝ)^(k*n)/((2:ℝ)^(n*n))^2 ≤ (1/2:ℝ)^n := by
  rw [one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← pow_add,←pow_add,one_mul,←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have h := Nat.mul_le_mul_right n hn
  nlinarith

/-- At stage n only the first n physical packet experiments contribute.
A fixed positive signal in one experiment survives any cofinal subsequence. -/
theorem persistent_packet (weight : ℕ → ℝ) (readout : ℕ → ℕ → ℝ)
    (hw : ∀ i, 0<weight i) (hr : ∀ i n, 0≤readout i n) {i : ℕ} {c : ℝ}
    (hc : 0<c) (visible : ∀ᶠ n in atTop, c≤readout i n) :
    ∃ b : ℝ, 0<b ∧ ∀ᶠ n in atTop,
      b ≤ ∑ j ∈ Finset.range n, weight j*readout j n := by
  refine ⟨weight i*c,mul_pos (hw i) hc,?_⟩
  filter_upwards [visible,eventually_gt_atTop i] with n hn hi
  exact (mul_le_mul_of_nonneg_left hn (hw i).le).trans
    (Finset.single_le_sum (f:=fun j => weight j*readout j n)
      (fun j _ => mul_nonneg (hw j).le (hr j n)) (Finset.mem_range.mpr hi))

/-- The Wilson estimate needed for the finite-list detector need only
reach arbitrarily small normalized readings on an unbounded set of scales. -/
theorem gap_of_finite_readings {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (M : ℝ) (weight : ℕ → ℝ) (readout : ℕ → ℕ → ℝ)
    (hw : ∀ i, 0<weight i) (hr : ∀ i n, 0≤readout i n)
    (detection : T.energyMomentum.projection (band (M/2))≠0 →
      ∃ i c, 0<c ∧ ∀ᶠ n in atTop, c≤readout i n)
    (small : ∀ b : ℝ, 0<b → ∃ᶠ n in atTop,
      ∑ j ∈ Finset.range n, weight j*readout j n < b) :
    T.energyMomentum.projection (band (M/2))=0 := by
  by_contra h
  obtain ⟨i,c,hc,hi⟩ := detection h
  obtain ⟨b,hb,h⟩ := persistent_packet weight readout hw hr hc hi
  exact (small b hb) (h.mono fun _ hle => not_lt.mpr hle)

end
end YangMillsMovingWindow
