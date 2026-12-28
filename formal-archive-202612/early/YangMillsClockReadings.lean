import YangMillsOrderedHeat
import Mathlib
namespace YangMillsClockReadings
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPhaseInfrared YangMillsOrderedHeat Filter MeasureTheory
open scoped Topology
noncomputable section

/-- An arbitrary signed probe can be compared without a cutoff-uniform
bound on its amplitude. The loss is paid in its true absolute first moment. -/
theorem signed_reading {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f w : X → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (less : δ < 1)
    (low : ∀ᵐ x ∂μ, 1-δ ≤ w x) (high : ∀ᵐ x ∂μ, w x ≤ 1)
    (iw : Integrable w μ) (iff : Integrable f μ) (ip : Integrable (fun x => w x*f x) μ) :
    |(∫ x, w x*f x ∂μ)/(∫ x,w x ∂μ)-(∫ x,f x ∂μ)| ≤
      δ/(1-δ)*(∫ x, |f x| ∂μ) := by
  let z := ∫ x, w x ∂μ
  have lo : 1-δ ≤ z := by simpa [z] using integral_mono_ae (integrable_const (1-δ)) iw low
  have hi : z ≤ 1 := by simpa [z] using integral_mono_ae iw (integrable_const 1) high
  have pos : 0<z := lt_of_lt_of_le (sub_pos.mpr less) lo
  have diff := ip.sub (iff.const_mul z)
  have q := integral_mono_ae diff.abs (iff.abs.const_mul δ) ((low.and high).mono fun x hx => by
    change |w x*f x-z*f x| ≤ δ*|f x|
    rw [←sub_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [hx.1,hi],by linarith only [hx.2,lo]⟩)
  have normed := (abs_integral_le_integral_abs (f:=fun x => w x*f x-z*f x) (μ:=μ)).trans q
  rw [integral_sub ip (iff.const_mul z), integral_const_mul, integral_const_mul] at normed
  change |(∫ x,w x*f x ∂μ)/z-(∫ x,f x ∂μ)| ≤ _
  rw [div_sub' pos.ne',abs_div,abs_of_pos pos]
  have hle : δ*(∫ x, |f x| ∂μ)/z ≤ δ*(∫ x, |f x| ∂μ)/(1-δ) :=
    div_le_div_of_nonneg_left (mul_nonneg hδ (integral_nonneg fun x => abs_nonneg (f x)))
      (sub_pos.mpr less) lo
  calc
    _ ≤ δ*(∫ x, |f x| ∂μ)/z := by
      apply div_le_div_of_nonneg_right _ pos.le
      simpa only [mul_comm z] using normed
    _ ≤ _ := by convert hle using 1; ring

/-- A single positive tolerance covers the integrals of every chosen
probe and finite volume up to n, whatever their actual growth. -/
theorem choose_tolerance (B : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/2 ∧ ∀ j≤n, ∀ p≤n, 2*δ*|B j n p| ≤ 1/((n:ℝ)+1) := by
  let I := Finset.range (n+1)
  let S := ∑ j ∈ I, ∑ p ∈ I, |B j n p|
  have sn : 0≤S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ := 1/(2*((n:ℝ)+1)*(1+S))
  have dp : 0<δ := by dsimp [δ]; positivity
  have budget : 2*δ*(1+S)=1/((n:ℝ)+1) := by
    dsimp [δ]; field_simp
  have cap : 1/((n:ℝ)+1)≤1 := by
    apply (div_le_iff₀ (by positivity)).mpr; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨δ,dp,by nlinarith only [budget,cap,mul_nonneg dp.le sn],?_⟩
  intro j hj p hp
  have jp : j∈I := Finset.mem_range.mpr (by omega)
  have pp : p∈I := Finset.mem_range.mpr (by omega)
  have one := Finset.single_le_sum (f:=fun k => |B j n k|) (fun k _ => abs_nonneg _) pp
  have two := Finset.single_le_sum (f:=fun k => ∑ q ∈ I, |B k n q|)
    (fun k _ => Finset.sum_nonneg fun q _ => abs_nonneg _) jp
  have total : |B j n p|≤S := one.trans two
  rw [←budget]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The physical hierarchy T and its original mesh-then-volume limit are
kept fixed. For each test, the onset of the error bound may depend on the
test and the physical volume. -/
theorem same_hierarchy {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (prop : T.Properties order) (probe : ℕ → WilsonProbe C)
    (altered : ℕ → ℕ → ℕ → ℝ)
    (bd : ∀ j p, ∀ᶠ n : ℕ in atTop,
      |altered j n p - (probe j).finiteReading n p| ≤ 1/((n:ℝ)+1)) (j : ℕ) :
    Tendsto (fun z : ℕ × ℕ => altered j z.2 (order z.1)) cutoffs
      (𝓝 ((probe j).limitReading T)) := by
  have diff : Tendsto (fun z : ℕ × ℕ =>
      altered j z.2 (order z.1) - (probe j).finiteReading z.2 (order z.1)) cutoffs (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    apply eventually_curry_iff.mpr
    apply Eventually.of_forall
    intro k
    filter_upwards [bd j (order k),tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds he)] with n hb hs
    simpa only [Real.dist_eq,sub_zero] using hb.trans_lt hs
  have h := diff.add (probe_limit prop (probe j))
  change Tendsto (fun z : ℕ × ℕ => (altered j z.2 (order z.1) -
    (probe j).finiteReading z.2 (order z.1))+(probe j).finiteReading z.2 (order z.1))
    cutoffs (𝓝 (0 + (probe j).limitReading T)) at h
  simpa only [sub_add_cancel,zero_add] using h

end
end YangMillsClockReadings
