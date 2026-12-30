import MonotonePlane
import UnitaryAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone-Fiber Unification for Complete Mixability of Convex Bodies

This file proves two general-dimension (`d ≥ 2`) unifying theorems connecting
convex geometry and probability coupling, together with explicit asymmetric
corollaries in every dimension `D ≥ 2`:

1. **General 1D Antitone Density Coupling (`antitone_density_joint`)**:
   Any continuous, nonnegative, antitone density `p` on `[0, 1]` with positive
   integral and mean `μ` admits an `n`-copy coupling with sum `n * μ` for every
   `n ≥ 2` satisfying `1 ≤ n * μ`.
2. **Unified Theorem A (`frustum_exact`)**:
   Every truncated cone / frustum `frustum a K` (`a ∈ [0, 1]`) over ANY
   `d`-dimensional `MixBody` `K` (no symmetry assumed) is completely mixable for
   every `n ≥ d + 2`. Explicit asymmetric corollaries: simplex frusta, product
   frusta, and cube frusta in every dimension `D ≥ 2`.
3. **Unified Theorem B (`ball_weighted_two`, `monotone_fiber_two`, `revolution_exact`)**:
   Every Euclidean unit ball `B_d` (`d ≥ 2`) and hypercube `[-1, 1]^d` (`d ≥ 1`)
   satisfies `Weighted (uniformOn B) 2 0`. Consequently, every monotone concave
   fiber body over a `Weighted _ 2 0` base is completely mixable for every
   `n ≥ max 4 (d + 2)` (which equals the exact Wang critical threshold `D + 1`
   whenever `D = d + 1 ≥ 3`). Explicit asymmetric corollaries in EVERY dimension
   `D ≥ 2`: closed unit hemispheres (`hemisphere_all_dim`), all spherical caps
   (`spherical_cap_all_dim`), and all curved boxes (`curved_box_all_dim`).
-/

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone Wang Wang.Strip
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability

namespace Wang.MonotoneFiber

/-! ## Section 1: General 1D Antitone Density Coupling -/

section AntitoneDensity

variable {p f : ℝ → ℝ} {n : ℕ}

lemma antitone_zero_pos (hp_cont : Continuous p) (hp_anti : AntitoneOn p (Icc (0:ℝ) 1))
    (hp_pos : 0 < area p) : 0 < p 0 := by
  by_contra h
  push Not at h
  have hle : ∀ x ∈ Icc (0:ℝ) 1, p x ≤ 0 := fun x hx =>
    (hp_anti (left_mem_Icc.mpr zero_le_one) hx hx.1).trans h
  have hint : area p ≤ 0 := by
    unfold Strip.area
    calc ∫ x in (0:ℝ)..1, p x ≤ ∫ _ in (0:ℝ)..1, (0 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one
            (hp_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hle
      _ = 0 := intervalIntegral.integral_zero
  linarith

lemma antitone_prob (hp_cont : Continuous p) (hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x)
    (hp_pos : 0 < area p) : IsProbabilityMeasure (law p) := by
  let q := fun t => (area p)⁻¹ * p t
  have hc : Continuous q := continuous_const.mul hp_cont
  have hi : IntegrableOn q (Icc (0:ℝ) 1) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] q :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
      mul_nonneg (inv_nonneg.mpr hp_pos.le) (hp_nn _ ht)
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  unfold q
  rw [intervalIntegral.integral_const_mul, show (∫ t in (0:ℝ)..1, p t) = area p from rfl,
    inv_mul_cancel₀ hp_pos.ne', ENNReal.ofReal_one]

lemma antitone_integral (hp_cont : Continuous p) (hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x)
    (hp_pos : 0 < area p) (f : ℝ → ℝ) :
    (∫ t, f t ∂law p) = (area p)⁻¹ * ∫ t in (0:ℝ)..1, p t * f t := by
  have hc : Continuous (fun t => (area p)⁻¹ * p t) := continuous_const.mul hp_cont
  rw [law, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hp_pos.le) (hp_nn t ht)),
    smul_eq_mul, mul_assoc]

lemma antitone_moment (hp_cont : Continuous p) (hp_pos : 0 < area p) :
    (∫ x in (0:ℝ)..1, (x - mean p) * p x) = 0 := by
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun x => x * p x) (g := fun x => mean p * p x)
    ((continuous_id.mul hp_cont).intervalIntegrable _ _)
    ((continuous_const.mul hp_cont).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp_pos.ne').symm

lemma antitone_moment_at (hp_cont : Continuous p) (hp_pos : 0 < area p) (m : ℝ) :
    (∫ x in (0:ℝ)..1, (x - m) * p x) = (mean p - m) * area p := by
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun x => x * p x) (g := fun x => m * p x)
    ((continuous_id.mul hp_cont).intervalIntegrable _ _)
    ((continuous_const.mul hp_cont).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, mean, div_mul_cancel₀ _ hp_pos.ne']
  rfl

lemma antitone_mean_pos (hp_cont : Continuous p) (hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x)
    (hp_anti : AntitoneOn p (Icc (0:ℝ) 1)) (hp_pos : 0 < area p) :
    0 < mean p := by
  have h0 : 0 < p 0 := antitone_zero_pos hp_cont hp_anti hp_pos
  have hnhds : ∀ᶠ x in 𝓝 (0:ℝ), 0 < p x := hp_cont.continuousAt.eventually (Ioi_mem_nhds h0)
  have h1 : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < p x := nhdsWithin_le_nhds hnhds
  have h2 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  have hnum : 0 < ∫ t in (0:ℝ)..1, t * p t := by
    apply intervalIntegral.integral_pos zero_lt_one (continuous_id.mul hp_cont).continuousOn
    · intro t ht
      exact mul_nonneg ht.1.le (hp_nn t (Ioc_subset_Icc_self ht))
    · exact ⟨x, Ioo_subset_Icc_self hx2, mul_pos hx2.1 hx1⟩
  exact div_pos hnum hp_pos

lemma antitone_constant_or_mean_lt_half (hp_cont : Continuous p)
    (hp_anti : AntitoneOn p (Icc (0:ℝ) 1)) (hp_pos : 0 < area p) :
    (∀ x ∈ Icc (0:ℝ) 1, p x = p 0) ∨ mean p < 1 / 2 := by
  by_cases h1 : p 1 = p 0
  · left
    intro x hx
    exact le_antisymm (hp_anti (left_mem_Icc.mpr zero_le_one) hx hx.1)
      (h1.symm.trans_le (hp_anti hx (right_mem_Icc.mpr zero_le_one) hx.2))
  right
  let t : ℝ := 1 / 2
  have ht : t ∈ Icc (0:ℝ) 1 := by unfold t; constructor <;> norm_num
  have hle (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      (x - t) * p x ≤ (x - t) * (p t - 0 * x) := by
    rw [zero_mul, sub_zero]
    rcases le_total x t with hxt | htx
    · exact mul_le_mul_of_nonpos_left (hp_anti (Ioc_subset_Icc_self hx) ht hxt) (sub_nonpos.mpr hxt)
    · exact mul_le_mul_of_nonneg_left (hp_anti ht (Ioc_subset_Icc_self hx) htx) (sub_nonneg.mpr htx)
  have hlt : ∃ x ∈ Icc (0:ℝ) 1, (x - t) * p x < (x - t) * (p t - 0 * x) := by
    have hupper := hp_anti (left_mem_Icc.mpr zero_le_one) ht ht.1
    rcases hupper.eq_or_lt with he | hp
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      have hu : p 1 < p 0 :=
        (hp_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one).lt_of_ne h1
      rw [he]
      unfold t
      linarith
    · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      unfold t at hp ⊢
      linarith
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one ((continuous_id.sub continuous_const).mul hp_cont).continuousOn
    (Continuous.continuousOn (by fun_prop)) hle hlt
  dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq] at hh
  rw [antitone_moment_at hp_cont hp_pos, affine_moment,
    show (((1:ℝ)^2 - 0^2) / 2 - t * (1 - 0)) = 0 by unfold t; ring,
    mul_zero, zero_mul, sub_zero] at hh
  exact sub_neg.mp (neg_of_mul_neg_left hh hp_pos.le)

lemma antitone_mean_le_half (hp_cont : Continuous p)
    (hp_anti : AntitoneOn p (Icc (0:ℝ) 1)) (hp_pos : 0 < area p) :
    mean p ≤ 1 / 2 := by
  rcases antitone_constant_or_mean_lt_half hp_cont hp_anti hp_pos with hconst | hlt
  · have hm : (∫ x in (0:ℝ)..1, (x - 1 / 2) * p x) = 0 := by
      have he : (∫ x in (0:ℝ)..1, (x - 1 / 2) * p x) =
          ∫ x in (0:ℝ)..1, (x - 1 / 2) * p 0 := by
        apply intervalIntegral.integral_congr
        intro x hx; rw [uIcc_of_le zero_le_one] at hx; dsimp only; rw [hconst x hx]
      rw [he, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [antitone_moment_at hp_cont hp_pos] at hm
    have := (mul_eq_zero.mp hm).resolve_right hp_pos.ne'
    linarith
  · exact hlt.le

/-- Any continuous, nonnegative, antitone density on `[0, 1]` passes every
continuous `n`-sum test whenever `2 ≤ n` and `1 ≤ n * mean p`. -/
theorem antitone_density_test (hp_cont : Continuous p) (hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x)
    (hp_anti : AntitoneOn p (Icc (0:ℝ) 1)) (hp_pos : 0 < area p)
    (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * mean p)
    (hf : Continuous f) (ht : Tested n ((n : ℝ) * mean p) f) :
    0 ≤ ∫ x in (0:ℝ)..1, p x * f x := by
  rcases antitone_constant_or_mean_lt_half hp_cont hp_anti hp_pos with hconst | hlt
  · have hmean : mean p = 1 / 2 := by
      have hm : (∫ x in (0:ℝ)..1, (x - 1 / 2) * p x) = 0 := by
        have he : (∫ x in (0:ℝ)..1, (x - 1 / 2) * p x) =
            ∫ x in (0:ℝ)..1, (x - 1 / 2) * p 0 := by
          apply intervalIntegral.integral_congr
          intro x hx; rw [uIcc_of_le zero_le_one] at hx; dsimp only; rw [hconst x hx]
        rw [he, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _),
          integral_id, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      rw [antitone_moment_at hp_cont hp_pos] at hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hp_pos.ne')
    rw [hmean] at ht
    have hi := symmetric_interval hn (u := 1 / 2) (by norm_num) hf ht (s := 0) ⟨le_rfl, by norm_num⟩
    rw [show (2:ℝ) * (1 / 2) - 0 = 1 by norm_num] at hi
    have h0 : 0 ≤ p 0 := hp_nn 0 (left_mem_Icc.mpr zero_le_one)
    have heq : (∫ x in (0:ℝ)..1, p x * f x) = p 0 * ∫ x in (0:ℝ)..1, f x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx; rw [uIcc_of_le zero_le_one] at hx; dsimp only; rw [hconst x hx]
    rw [heq]
    exact mul_nonneg h0 hi
  · have hm : 0 < mean p := antitone_mean_pos hp_cont hp_nn hp_anti hp_pos
    obtain ⟨a, hp, _⟩ := scalar_slope hn h1 ⟨by positivity, by linarith⟩ hf ht
    have hshift : (∫ t in (0:ℝ)..1, p t * shifted f (mean p) a t) = ∫ t in (0:ℝ)..1, p t * f t := by
      have he : (fun t => p t * shifted f (mean p) a t) =
          (fun t => p t * f t - 2 * a * ((t - mean p) * p t)) := by
        funext t; unfold shifted; ring
      have hi : Continuous (fun t => p t * f t) := hp_cont.mul hf
      have hj : Continuous (fun t => 2 * a * ((t - mean p) * p t)) :=
        continuous_const.mul ((continuous_id.sub continuous_const).mul hp_cont)
      rw [he, intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, antitone_moment hp_cont hp_pos, mul_zero, sub_zero]
    rw [← hshift]
    let G := shifted f (mean p) a
    have hmon := balance_mono hp_cont (shifted_cont hf _ _) hp_anti hp
    have hz : balance p G 0 = 0 := by simp [balance, frozen, primitive]
    have hbal : 0 ≤ balance p G 1 := hz.symm.trans_le
      (hmon (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
    exact hbal.trans (sub_le_self _ (mul_nonneg (hp_nn 1 (right_mem_Icc.mpr zero_le_one))
      (hp 1 (right_mem_Icc.mpr zero_le_one))))

/-- **General 1D Antitone Density Coupling Theorem**:
For any continuous, nonnegative, antitone `p : ℝ → ℝ` on `[0, 1]` with positive
integral and mean `μ`, and every `n ≥ 2` with `1 ≤ n * μ`, there exists an
`n`-copy coupling of `law p` supported on `{x ∈ [0, 1]^n | ∑ x_i = n * μ}`. -/
theorem antitone_density_joint (hp_cont : Continuous p) (hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x)
    (hp_anti : AntitoneOn p (Icc (0:ℝ) 1)) (hp_pos : 0 < area p)
    (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * mean p) :
    Joint {x : Fin n → ℝ | (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ ∑ i, x i = (n : ℝ) * mean p}
      (fun _ => law p) := by
  have := antitone_prob hp_cont hp_nn hp_pos
  have : NeZero n := ⟨by omega⟩
  let K : Set (Fin n → ℝ) :=
    {x | (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ ∑ i, x i = (n : ℝ) * mean p}
  have hK_compact : IsCompact K := by
    have he : K = {x : Fin n → ℝ | ∀ i, x i ∈ Icc (0:ℝ) 1} ∩
        {x | ∑ i, x i = (n : ℝ) * mean p} := by ext; rfl
    rw [he]
    exact (isCompact_pi_infinite fun _ : Fin n => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hK_nonempty : K.Nonempty := by
    have hm_pos := antitone_mean_pos hp_cont hp_nn hp_anti hp_pos
    have hm_le := antitone_mean_le_half hp_cont hp_anti hp_pos
    refine ⟨fun _ => mean p, fun _ => ⟨hm_pos.le, by linarith⟩, ?_⟩
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h_one : ∀ g : ℝ → ℝ, Continuous g →
      ∃ x ∈ K, ∑ i, g (x i) ≤ (n : ℝ) * ∫ t, g t ∂law p := by
    intro g hg
    have hg' : Continuous (fun x : Fin n → ℝ => ∑ i, g (x i)) :=
      continuous_finsetSum _ fun i _ => hg.comp (continuous_apply i)
    obtain ⟨x, hx, hmin⟩ := hK_compact.exists_isMinOn hK_nonempty hg'.continuousOn
    let b := (∑ i, g (x i)) / n
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb : (n : ℝ) * b = ∑ i, g (x i) := mul_div_cancel₀ _ hn'.ne'
    have ht : Tested n ((n : ℝ) * mean p) (fun t => g t - b) := by
      intro y hy hsum
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hb]
      exact sub_nonneg.mpr (hmin ⟨hy, hsum⟩)
    have hi := antitone_density_test hp_cont hp_nn hp_anti hp_pos hn h1
      (show Continuous (fun t => g t - b) from hg.sub continuous_const) ht
    have he : (∫ t in (0:ℝ)..1, p t * (g t - b)) =
        (∫ t in (0:ℝ)..1, p t * g t) - area p * b := by
      have hpg : Continuous (fun t => p t * g t) := hp_cont.mul hg
      have hpb : Continuous (fun t => p t * b) := hp_cont.mul continuous_const
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub (hpg.intervalIntegrable _ _)
        (hpb.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const]
      rfl
    rw [he, sub_nonneg] at hi
    refine ⟨x, hx, ?_⟩
    rw [← hb, antitone_integral hp_cont hp_nn hp_pos, ← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp_pos).mpr (by rwa [mul_comm])) hn'.le
  apply JointMoment.joint hK_compact
  intro f
  obtain ⟨x, hx, hl⟩ := h_one (fun t => ∑ i, f i t)
    (continuous_finsetSum _ fun i _ => (f i).continuous)
  let S (j : Fin n) := ∑ i, f i (x (i + j))
  let b := ∑ i, ∫ y, f i y ∂law p
  have he : (∑ j, S j) ≤ ∑ _ : Fin n, b := by
    unfold S b
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm, integral_finsetSum _ (fun i _ => (f i).integrable _)] at hl
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (x j)))) hl
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  exact ⟨fun i => x (i + j),
    ⟨fun i => hx.1 _, (Equiv.sum_comp (Equiv.addRight j) x).trans hx.2⟩, hj⟩

end AntitoneDensity

/-! ## Section 2: Shared Geometry, Moment Bounds, and Coordinate Helpers -/

section SharedGeometry

/-- Explicit splitting equivalence `(ℝ × V d) ≃L[ℝ] V (d + 1)` placing the scalar
coordinate in slot `0` and the vector in slots `1..d`. -/
def splitFirst (d : ℕ) : (ℝ × V d) ≃L[ℝ] V (d + 1) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
  invFun x := (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' a p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  left_inv p := by
    ext
    · simp
    · simp
  right_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  continuous_toFun := by
    have h1 : Continuous (fun p : ℝ × V d => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2.ofLp) := by
      refine continuous_pi fun i => Fin.cases ?_ ?_ i
      · simpa using continuous_fst
      · intro j
        exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_snd
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) => ℝ)).symm.continuous.comp h1
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_apply (0 : Fin (d + 1))).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) => ℝ)).continuous
    · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply i.succ).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) => ℝ)).continuous)

@[simp] lemma splitFirst_zero (d : ℕ) (t : ℝ) (y : V d) :
    splitFirst d (t, y) 0 = t := rfl

@[simp] lemma splitFirst_succ (d : ℕ) (t : ℝ) (y : V d) (i : Fin d) :
    splitFirst d (t, y) i.succ = y i := rfl

lemma splitFirst_norm_sq (d : ℕ) (t : ℝ) (y : V d) :
    ‖splitFirst d (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  simp

lemma mem_band_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {r : ℝ → ℝ} {t : ℝ} {y : E} :
    (t, y) ∈ band (Icc (0:ℝ) 1) K r (fun _ => 0) ↔
      t ∈ Icc (0:ℝ) 1 ∧ ∃ x ∈ K, r t • x = y := by
  constructor
  · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, h⟩
    change (s, (0 : E) + r s • x) = (t, y) at h
    rw [zero_add] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hs, x, hx, rfl⟩
  · rintro ⟨ht, x, hx, rfl⟩
    exact ⟨(t, x), ⟨ht, hx⟩, by simp [stretch]⟩

private lemma convex_combine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ z ∈ K, (a + b) • z = a • x + b • y := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hp
  · have he : a = 0 := by linarith
    have hf : b = 0 := by linarith
    exact ⟨x, hx, by simp [he, hf]⟩
  refine ⟨(a / (a + b)) • x + (b / (a + b)) • y, h hx hy (div_nonneg ha hp.le)
    (div_nonneg hb hp.le) (by rw [← add_div, div_self hp.ne']), ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']

/-- General asymmetry for tapered bands `band [0, 1] K r 0` whenever `K` is
compact and nontrivial, `r 0 = 1`, and `0 ≤ r 1 < 1`. -/
lemma band_asymmetric {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hcK : IsCompact K) (hnt : K.Nontrivial)
    {r : ℝ → ℝ} (hr0 : r 0 = 1) (hr1_nn : 0 ≤ r 1) (hr1_lt : r 1 < 1) :
    Asymmetric (band (Icc (0:ℝ) 1) K r (fun _ => 0)) := by
  rintro ⟨c₀, c₁⟩ hsym
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hnt
  have hmem0 (z : E) (hz : z ∈ K) : (0, z) ∈ band (Icc (0:ℝ) 1) K r (fun _ => 0) :=
    mem_band_zero.mpr ⟨left_mem_Icc.mpr zero_le_one, z, hz, by rw [hr0, one_smul]⟩
  have hmem1 : (1, r 1 • x₀) ∈ band (Icc (0:ℝ) 1) K r (fun _ => 0) :=
    mem_band_zero.mpr ⟨right_mem_Icc.mpr zero_le_one, x₀, hx₀, rfl⟩
  have hu : c₀ + c₀ - 0 ≤ 1 := (mem_band_zero.mp (hsym _ (hmem0 x₀ hx₀))).1.2
  have hl : 0 ≤ c₀ + c₀ - 1 := (mem_band_zero.mp (hsym _ hmem1)).1.1
  have hc₀ : c₀ + c₀ - 0 = 1 := by linarith
  have hcont : Continuous (fun p : E × E => ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hcK.prod hcK).exists_isMaxOn
    ⟨(x₀, y₀), hx₀, hy₀⟩ hcont.continuousOn
  have hd_pos : 0 < ‖x - y‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀))
      (show ‖x₀ - y₀‖ ≤ ‖x - y‖ from hmax (show (x₀, y₀) ∈ K ×ˢ K from ⟨hx₀, hy₀⟩))
  obtain ⟨u, huK, hu_eq⟩ := (mem_band_zero.mp (hsym _ (hmem0 x hx))).2
  obtain ⟨v, hvK, hv_eq⟩ := (mem_band_zero.mp (hsym _ (hmem0 y hy))).2
  change r (c₀ + c₀ - 0) • u = c₁ + c₁ - x at hu_eq
  change r (c₀ + c₀ - 0) • v = c₁ + c₁ - y at hv_eq
  rw [hc₀] at hu_eq hv_eq
  have hdiff : x - y = r 1 • (v - u) := by
    rw [smul_sub, hv_eq, hu_eq]
    abel
  have hnorm : ‖x - y‖ = r 1 * ‖v - u‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr1_nn]
  have hle : ‖v - u‖ ≤ ‖x - y‖ := hmax (show (v, u) ∈ K ×ˢ K from ⟨hvK, huK⟩)
  nlinarith

lemma body_nontrivial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : Body K) (hd : 1 ≤ Module.finrank ℝ E) :
    K.Nontrivial := by
  obtain ⟨x, hx⟩ := hK.2.2
  have hntE : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnhds : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let y := x + ((ε / (2 * ‖v‖)) • v)
  have hyK : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos hε (by positivity)), div_mul_eq_mul_div,
      mul_div_mul_right _ _ hvn.ne']
    linarith
  refine ⟨x, interior_subset hx, y, hyK, ?_⟩
  intro he
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h0 : (ε / (2 * ‖v‖)) • v = 0 := by
    have := congrArg (fun z => z - x) he.symm
    simpa [y] using this
  rcases smul_eq_zero.mp h0 with h1 | h2
  · exact (div_pos hε (by positivity)).ne' h1
  · exact hv h2

/-- Fundamental Theorem of Calculus identity:
`∫₀¹ ((d + 2) * (1 - a * z) - (d + 1)) * (1 - a * z)^d dz = (1 - a)^(d + 1)`. -/
lemma taper_integral_identity (d : ℕ) (a : ℝ) :
    (∫ z in (0:ℝ)..1, ((d + 2 : ℝ) * (1 - a * z) - (d + 1 : ℝ)) * (1 - a * z) ^ d) =
      (1 - a) ^ (d + 1) := by
  let F : ℝ → ℝ := fun z => z * (1 - a * z) ^ (d + 1)
  have hderiv : ∀ z ∈ uIcc (0:ℝ) 1,
      HasDerivAt F (((d + 2 : ℝ) * (1 - a * z) - (d + 1 : ℝ)) * (1 - a * z) ^ d) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ => 1 - a * t) (-a) z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ => (1 - a * t) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (1 - a * z) ^ d * (-a)) z := by
      have h2' := h1.pow (d + 1)
      rw [Nat.add_sub_cancel] at h2'
      exact h2'
    have h3 : HasDerivAt F (1 * (1 - a * z) ^ (d + 1) +
        z * (((d + 1 : ℕ) : ℝ) * (1 - a * z) ^ d * (-a))) z :=
      (hasDerivAt_id z).mul h2
    refine h3.congr_deriv ?_
    push_cast
    ring
  have hint : IntervalIntegrable
      (fun z : ℝ => ((d + 2 : ℝ) * (1 - a * z) - (d + 1 : ℝ)) * (1 - a * z) ^ d) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Moment zero of `(1 - z)^d` around `1 / (d + 2)`:
`∫₀¹ (z - 1 / (d + 2)) * (1 - z)^d dz = 0`. -/
lemma beta_moment_zero (d : ℕ) :
    (∫ z in (0:ℝ)..1, (z - 1 / ((d : ℝ) + 2)) * (1 - z) ^ d) = 0 := by
  have hd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h := taper_integral_identity d 1
  simp only [one_mul, sub_self, zero_pow (Nat.succ_ne_zero d)] at h
  have hrel : (fun z : ℝ => (z - 1 / ((d : ℝ) + 2)) * (1 - z) ^ d) =
      fun z => -((d : ℝ) + 2)⁻¹ * (((d + 2 : ℝ) * (1 - z) - (d + 1 : ℝ)) * (1 - z) ^ d) := by
    funext z
    field_simp [hd.ne']
    ring
  rw [hrel, intervalIntegral.integral_const_mul, h, mul_zero]

/-- Universal lower bound on the mean height for ANY normalized concave
nonincreasing profile `g` raised to any power `d : ℕ`:
`1 / (d + 2) ≤ mean (fun x => (g x) ^ d)`. -/
lemma width_pow_mean_lower {g : ℝ → ℝ} (hg : Width g) (d : ℕ) :
    1 / ((d : ℝ) + 2) ≤ mean (fun x => (g x) ^ d) := by
  let p : ℝ → ℝ := fun x => (g x) ^ d
  have hp_cont : Continuous p := hg.cont.pow d
  have hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x := fun x hx => pow_nonneg (hg.nn hx) d
  have hp_pos : 0 < area p := by
    apply intervalIntegral.integral_pos zero_lt_one hp_cont.continuousOn
      (fun x hx => hp_nn x (Ioc_subset_Icc_self hx))
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p, hg.start]⟩
  let t : ℝ := 1 / ((d : ℝ) + 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have ht_pos : 0 < t := one_div_pos.mpr hd_pos
  have ht_lt : t < 1 := by
    unfold t
    rw [div_lt_one hd_pos]
    linarith
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨ht_pos.le, ht_lt.le⟩
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  let c : ℝ := g t / (1 - t)
  have hc_nn : 0 ≤ c := div_nonneg (hg.nn ht) h1mt_pos.le
  have hpoint : ∀ x ∈ Icc (0:ℝ) 1,
      (x - t) * (c ^ d * (1 - x) ^ d) ≤ (x - t) * p x := by
    intro x hx
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rcases le_total x t with hxt | htx
    · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr hxt)
      have hchord := hg.chord hx (right_mem_Icc.mpr zero_le_one) hxt ht.2
      have hfin := mul_nonneg (sub_nonneg.mpr hxt) hg.finish
      have hlin : g x ≤ c * (1 - x) := by
        unfold c
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mt_pos]
        linarith
      simpa [p, mul_pow] using pow_le_pow_left₀ (hg.nn hx) hlin d
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr htx)
      have hchord := hg.chord ht (right_mem_Icc.mpr zero_le_one) htx hx.2
      have hfin := mul_nonneg (sub_nonneg.mpr htx) hg.finish
      have hlin : c * (1 - x) ≤ g x := by
        unfold c
        rw [div_mul_eq_mul_div, div_le_iff₀ h1mt_pos]
        linarith
      simpa [p, mul_pow] using pow_le_pow_left₀ (mul_nonneg hc_nn h1mx) hlin d
  have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (((continuous_id.sub continuous_const).mul hp_cont).intervalIntegrable 0 1) hpoint
  have hzero : (∫ x in (0:ℝ)..1, (x - t) * (c ^ d * (1 - x) ^ d)) = 0 := by
    have he : (fun x : ℝ => (x - t) * (c ^ d * (1 - x) ^ d)) =
        fun x => c ^ d * ((x - t) * (1 - x) ^ d) := by funext x; ring
    rw [he, intervalIntegral.integral_const_mul, beta_moment_zero d, mul_zero]
  dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq] at hint
  rw [hzero, antitone_moment_at hp_cont hp_pos] at hint
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hint hp_pos)

/-- Continuous linear scaling `x ↦ c • x` on any real normed space `E`. -/
def scaleE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (hc : 0 < c) :
    E ≃L[ℝ] E where
  toFun x := c • x
  invFun x := c⁻¹ • x
  map_add' x y := smul_add c x y
  map_smul' a x := smul_comm c a x
  left_inv x := inv_smul_smul₀ hc.ne' x
  right_inv x := smul_inv_smul₀ hc.ne' x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

end SharedGeometry

/-! ## Section 3: Unified Theorem A — Arbitrary Frusta over Any `MixBody` -/

section Frustum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    {M : Measure E} [M.IsAddHaarMeasure] {K : Set E}

/-- Truncated cone / frustum of taper `a ∈ [0, 1]` over a base `K ⊆ E`.
For `a = 0` this is the cylinder `[0, 1] × K`; for `a = 1` this is `pyramid K`. -/
def frustum (a : ℝ) (K : Set E) : Set (ℝ × E) :=
  band (Icc (0:ℝ) 1) K (fun z : ℝ => 1 - a * z) (fun _ => 0)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E] in
lemma mem_frustum {a : ℝ} {t : ℝ} {y : E} :
    (t, y) ∈ frustum a K ↔ t ∈ Icc (0:ℝ) 1 ∧ ∃ x ∈ K, (1 - a * t) • x = y :=
  mem_band_zero

lemma taper_width {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : Width (fun z : ℝ => 1 - a * z) := by
  refine ⟨by fun_prop, ?_, ?_, by ring, by linarith [ha.2]⟩
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ u v _ _ huv
    simp only [smul_eq_mul]
    linarith
  · intro x _ y _ hxy
    nlinarith [ha.1]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E] in
lemma Body.frustum_body (hK : Body K) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    Body (frustum a K) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isCompact_Icc.prod hK.1).image
      (stretch_cont (by fun_prop) continuous_const)
  · rintro ⟨s, x⟩ hx ⟨t, y⟩ hy u v hu hv huv
    obtain ⟨hs, x', hx', rfl⟩ := mem_frustum.mp hx
    obtain ⟨ht, y', hy', rfl⟩ := mem_frustum.mp hy
    have h1s : 0 ≤ 1 - a * s := by nlinarith [ha.1, ha.2, hs.1, hs.2]
    have h1t : 0 ≤ 1 - a * t := by nlinarith [ha.1, ha.2, ht.1, ht.2]
    obtain ⟨z, hz, he⟩ := convex_combine hK.2.1 (mul_nonneg hu h1s) (mul_nonneg hv h1t) hx' hy'
    refine mem_frustum.mpr ⟨convex_Icc (0:ℝ) 1 hs ht hu hv huv, z, hz, ?_⟩
    change (1 - a * (u * s + v * t)) • z = u • (1 - a * s) • x' + v • (1 - a * t) • y'
    rw [smul_smul, smul_smul,
      show 1 - a * (u * s + v * t) = u * (1 - a * s) + v * (1 - a * t) by linarith]
    exact he
  · obtain ⟨x, hx⟩ := hK.2.2
    let t0 : ℝ := 1 / 2
    let p : ℝ × E := (t0, (1 - a * t0) • x)
    let f : ℝ × E → E := fun q => (1 - a * q.1)⁻¹ • q.2
    have hpos : 0 < 1 - a * t0 := by unfold t0; nlinarith [ha.1, ha.2]
    have hf : ContinuousAt f p :=
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_fst)).inv₀ hpos.ne').smul
        continuousAt_snd
    have hfp : f p = x := inv_smul_smul₀ hpos.ne' x
    have h1 : ∀ᶠ q : ℝ × E in 𝓝 p, q.1 ∈ Ioo (0:ℝ) 1 :=
      continuousAt_fst.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change t0 ∈ Ioo (0:ℝ) 1; unfold t0; constructor <;> norm_num))
    have h2 : ∀ᶠ q : ℝ × E in 𝓝 p, 0 < 1 - a * q.1 :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst)).eventually
        (Ioi_mem_nhds hpos)
    have h3 : ∀ᶠ q in 𝓝 p, f q ∈ K :=
      hf.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hfp.symm ▸ hx : f p ∈ interior K))
    refine ⟨p, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply mem_of_superset (h1.and (h2.and h3))
    rintro ⟨s, y⟩ ⟨hs, hsp, hy⟩
    exact mem_frustum.mpr ⟨Ioo_subset_Icc_self hs, _, hy, smul_inv_smul₀ hsp.ne' y⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E] in
lemma frustum_asymmetric (hcK : IsCompact K) (hnt : K.Nontrivial) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    Asymmetric (frustum a K) :=
  band_asymmetric hcK hnt (by ring) (by linarith [ha.2]) (by linarith [ha.1])

lemma taper_ratio_bound (d : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    ((d : ℝ) + 1) ≤ ((d : ℝ) + 2) * (1 - a * mean (fun z : ℝ => (1 - a * z) ^ d)) := by
  let p : ℝ → ℝ := fun z => (1 - a * z) ^ d
  have hp_cont : Continuous p := by unfold p; fun_prop
  have hp_pos : 0 < area p := by
    apply intervalIntegral.integral_pos zero_lt_one hp_cont.continuousOn
      (fun z hz => pow_nonneg (by nlinarith [ha.1, ha.2, hz.1, hz.2]) d)
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p]⟩
  have h1 := taper_integral_identity d a
  have h2 : (∫ z in (0:ℝ)..1, ((d + 2 : ℝ) * (1 - a * z) - (d + 1 : ℝ)) * p z) =
      (((d : ℝ) + 2) * (1 - a * mean p) - ((d : ℝ) + 1)) * area p := by
    have he : (fun z : ℝ => ((d + 2 : ℝ) * (1 - a * z) - (d + 1 : ℝ)) * p z) =
        fun z => p z - ((d : ℝ) + 2) * a * (z * p z) := by funext z; ring
    have hsub_cont : Continuous (fun z : ℝ => ((d : ℝ) + 2) * a * (z * p z)) := by fun_prop
    rw [he, intervalIntegral.integral_sub (hp_cont.intervalIntegrable _ _)
      (hsub_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have hmean : (∫ z in (0:ℝ)..1, z * p z) = mean p * area p :=
      (div_mul_cancel₀ _ hp_pos.ne').symm
    rw [hmean]
    change area p - ((d : ℝ) + 2) * a * (mean p * area p) = _
    ring
  have hnn : 0 ≤ (((d : ℝ) + 2) * (1 - a * mean p) - ((d : ℝ) + 1)) * area p := by
    rw [← h2, h1]
    exact pow_nonneg (sub_nonneg.mpr ha.2) (d + 1)
  linarith [nonneg_of_mul_nonneg_left hnn hp_pos]

/-- **Unified Theorem A (Coupling Form)**:
For ANY `MixBody M K` of dimension `d = finrank ℝ E` (no symmetry assumed),
ANY taper `a ∈ [0, 1]`, and EVERY `n ≥ d + 2`, the uniform distribution on
`frustum a K` admits a constant-sum `n`-copy coupling. -/
theorem frustum_coupling (hK : MixBody M K) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {n : ℕ}
    (hn : Module.finrank ℝ E + 2 ≤ n) :
    ∃ s : ℝ × E, Joint (level (fun _ : Fin n => (1 : ℝ)) s)
      (fun _ => uniform (volume.prod M) (frustum a K)) := by
  obtain ⟨hbody, c, hc⟩ := hK
  have := hbody.prob M
  let d := Module.finrank ℝ E
  let r : ℝ → ℝ := fun z => 1 - a * z
  let p : ℝ → ℝ := fun z => (r z) ^ d
  have hr_w : Width r := taper_width ha
  have hp_cont : Continuous p := hr_w.cont.pow d
  have hp_nn : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ p z := fun z hz => pow_nonneg (hr_w.nn hz) d
  have hp_anti : AntitoneOn p (Icc (0:ℝ) 1) := fun x hx y hy hxy =>
    pow_le_pow_left₀ (hr_w.nn hy) (hr_w.anti hx hy hxy) d
  have hp_pos : 0 < area p := by
    apply intervalIntegral.integral_pos zero_lt_one hp_cont.continuousOn
      (fun z hz => hp_nn z (Ioc_subset_Icc_self hz))
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p, r]⟩
  have := antitone_prob hp_cont hp_nn hp_pos
  have hmean_lo : 1 / ((d : ℝ) + 2) ≤ mean p := width_pow_mean_lower hr_w d
  have h1 : 1 ≤ (n : ℝ) * mean p := by
    have hn' : (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right hn' (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) + 2))
    rw [mul_one_div_cancel (by positivity : (d : ℝ) + 2 ≠ 0)] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hmean_lo (Nat.cast_nonneg n))
  have hratio : ((d : ℝ) + 1) ≤ ((d : ℝ) + 2) * (1 - a * mean p) := taper_ratio_bound d ha
  have hband : ((law p).prod (uniform M K)).map (stretch r (fun _ => 0)) =
      uniform (volume.prod M) (frustum a K) := by
    apply band_uniform volume M isCompact_Icc hbody.1 hr_w.cont continuous_const
      (fun z hz => hr_w.nn hz) (inv_nonneg.mpr hp_pos.le)
    rfl
  obtain ⟨ρ, hρ, hz, hm⟩ := antitone_density_joint hp_cont hp_nn hp_anti hp_pos (by omega) h1
  refine ⟨((n : ℝ) * mean p, ((n : ℝ) * (1 - a * mean p)) • c), ?_⟩
  rw [← hband]
  apply section_joint isCompact_Icc hbody.1
    ((law_inside p).mono fun _ ht => Ioo_subset_Icc_self ht)
    (hbody.support M) hc hr_w.cont continuous_const
  refine ⟨ρ, hρ, ?_, hm⟩
  filter_upwards [hz] with z hz
  have hsum_z : ∑ i, z i = (n : ℝ) * mean p := hz.2
  have hsum_r : ∑ i, r (z i) = (n : ℝ) * (1 - a * mean p) := by
    simp only [r, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_z]
    ring
  let T : ℝ := ((n : ℝ) * (1 - a * mean p)) / ((d : ℝ) + 1)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1m_pos : 0 < 1 - a * mean p := by
    have : 0 < ((d : ℝ) + 2) * (1 - a * mean p) := lt_of_lt_of_le hd1_pos hratio
    exact pos_of_mul_pos_right this (by positivity)
  have hT_ge_one : 1 ≤ T := by
    unfold T
    rw [one_le_div hd1_pos]
    have hn' : (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    exact hratio.trans (mul_le_mul_of_nonneg_right hn' h1m_pos.le)
  refine ⟨by simpa only [one_smul] using hsum_z, ?_, T, lt_of_lt_of_le zero_lt_one hT_ge_one, ?_, ?_⟩
  · simp only [one_smul, zero_add, ← Finset.sum_smul, hsum_r]
  · intro i
    rw [one_mul]
    exact ⟨hr_w.nn (hz.1 i), (hr_w.upper (hz.1 i)).trans hT_ge_one⟩
  · simp only [one_mul, hsum_r, T, Nat.cast_add, Nat.cast_one]
    exact (mul_div_cancel₀ _ hd1_pos.ne').symm

/-- **Unified Theorem A (Euclidean Exact Form)**:
For ANY `MixBody M K` (`K ⊆ E`, `d = finrank ℝ E`), ANY taper `a ∈ [0, 1]`,
ANY linear equivalence `e : (ℝ × E) ≃L[ℝ] V (d + 1)`, and EVERY `n ≥ d + 2`,
the frustum `e '' frustum a K` is `n`-completely mixable (with exact centroid sum). -/
theorem frustum_exact {D : ℕ} (hK : MixBody M K) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (e : (ℝ × E) ≃L[ℝ] V D) {n : ℕ}
    (hn : Module.finrank ℝ E + 2 ≤ n) :
    Exact n (e '' frustum a K) := by
  have hbody : Body (frustum a K) := Body.frustum_body hK.1 ha
  have hbody_e : IsConvexBody (e '' frustum a K) := hbody.image e
  apply (exact_iff _ hbody_e n).mpr
  obtain ⟨s, hs⟩ := frustum_coupling hK ha hn
  have himg : (uniform (volume.prod M) (frustum a K)).map e = uniformOn (e '' frustum a K) := by
    have : (volume.prod M).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) M
    exact uniform_image hbody (volume.prod M) (volume : Measure (V D)) e
  let L : Set (Fin n → V D) := {x | ∑ i, x i = e s}
  have hL : MeasurableSet L := (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).measurableSet
  have hj : Joint L (fun _ => uniformOn (e '' frustum a K)) := by
    rw [← himg]
    apply hs.push (fun _ => e) (fun _ => e.continuous.measurable) hL
    intro x hx
    change ∑ i, (1 : ℝ) • x i = s at hx
    simp only [one_smul] at hx
    change ∑ i, e (x i) = e s
    rw [← map_sum, hx]
  obtain ⟨π, hπ, hπs, hπm⟩ := hj
  exact ⟨π, hπ, hπm, e s, hπs⟩

/-- Explicit Asymmetric Corollary A1: Truncated `(d + 1)`-simplex (simplex frustum)
in EVERY dimension `D = d + 1 ≥ 2`. -/
theorem simplex_frustum {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (b : AffineBasis (Fin (d + 1)) ℝ (V d)) (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) :
    let K := e '' frustum a (convexHull ℝ (range b))
    IsConvexBody K ∧ Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K) ∧
      ∀ n : ℕ, d + 2 ≤ n → Exact n K := by
  have hm : MixBody volume (convexHull ℝ (range b)) := simplex_mix hd b
  have hbody : IsConvexBody (e '' frustum a (convexHull ℝ (range b))) :=
    (Body.frustum_body hm.1 ⟨ha.1.le, ha.2⟩).image e
  have hnt : (convexHull ℝ (range b)).Nontrivial :=
    body_nontrivial hm.1 (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hasym : Asymmetric (e '' frustum a (convexHull ℝ (range b))) :=
    (frustum_asymmetric hm.1.1 hnt ha).image e
  refine ⟨hbody, hasym, not_two hbody hasym, fun n hn => ?_⟩
  exact frustum_exact hm ⟨ha.1.le, ha.2⟩ e (by rw [finrank_euclideanSpace_fin]; exact hn)

/-- Explicit Asymmetric Corollary A2: Truncated product pyramid (frustum over a
product of two full-dimensional simplices) in EVERY dimension `D = p + q + 1 ≥ 3`. -/
theorem product_frustum {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (a₁ : AffineBasis (Fin (p + 1)) ℝ (V p)) (b₁ : AffineBasis (Fin (q + 1)) ℝ (V q))
    (e : (ℝ × V p × V q) ≃L[ℝ] V (p + q + 1)) :
    let K := e '' frustum a (convexHull ℝ (range a₁) ×ˢ convexHull ℝ (range b₁))
    IsConvexBody K ∧ Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K) ∧
      ∀ n : ℕ, p + q + 2 ≤ n → Exact n K := by
  have hm := MixBody.prod (simplex_mix hp a₁) (simplex_mix hq b₁)
  have hbody : IsConvexBody (e '' frustum a (convexHull ℝ (range a₁) ×ˢ convexHull ℝ (range b₁))) :=
    (Body.frustum_body hm.1 ⟨ha.1.le, ha.2⟩).image e
  have hfr : Module.finrank ℝ (V p × V q) = p + q := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hnt : (convexHull ℝ (range a₁) ×ˢ convexHull ℝ (range b₁)).Nontrivial :=
    body_nontrivial hm.1 (by omega)
  have hasym : Asymmetric (e '' frustum a (convexHull ℝ (range a₁) ×ˢ convexHull ℝ (range b₁))) :=
    (frustum_asymmetric hm.1.1 hnt ha).image e
  refine ⟨hbody, hasym, not_two hbody hasym, fun n hn => ?_⟩
  exact frustum_exact hm ⟨ha.1.le, ha.2⟩ e (by omega)

end Frustum

/-! ## Section 4: `Weighted _ 2 0` for Unit Balls (`d ≥ 2`) and Hypercubes (`d ≥ 1`) -/

section BaseWeightedTwo

/-! ### 4.1 Polygon Lemma in `V d` (`d ≥ 2`) -/

private def planeVec {d : ℕ} (a b : ℝ) : V d :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then a else if i.val = 1 then b else 0)

private lemma planeVec_norm_sq {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    ‖planeVec (d := d) a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hsub : ({i0, i1} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair h01]
    simp [planeVec, i0, i1]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
    simp [planeVec, h0, h1]

private lemma planeVec_norm_one {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖planeVec (d := d) a b‖ = 1 := by
  have hsq : ‖planeVec (d := d) a b‖ ^ 2 = 1 ^ 2 := by
    rw [planeVec_norm_sq hd, hab, one_pow]
  nlinarith [norm_nonneg (planeVec (d := d) a b)]

private lemma planeVec_smul_add {d : ℕ} (c₁ c₂ c₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    c₁ • planeVec (d := d) a₁ b₁ + c₂ • planeVec (d := d) a₂ b₂ + c₃ • planeVec (d := d) a₃ b₃ =
      planeVec (d := d) (c₁ * a₁ + c₂ * a₂ + c₃ * a₃) (c₁ * b₁ + c₂ * b₂ + c₃ * b₃) := by
  ext i
  simp only [planeVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split_ifs <;> ring

private lemma planeVec_zero {d : ℕ} : planeVec (d := d) 0 0 = 0 := by
  ext i
  simp [planeVec]

private lemma triangle_unit_vectors {d : ℕ} (hd : 2 ≤ d) {a b c T : ℝ}
    (_hT : 0 < T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hc : c ∈ Icc 0 T)
    (hsum : a + b + c = 2 * T) :
    ∃ uA uB uC : V d, ‖uA‖ = 1 ∧ ‖uB‖ = 1 ∧ ‖uC‖ = 1 ∧
      a • uA + b • uB + c • uC = 0 := by
  by_cases ha0 : a = 0
  · refine ⟨planeVec 1 0, planeVec 1 0, planeVec (-1) 0,
      planeVec_norm_one hd (by norm_num), planeVec_norm_one hd (by norm_num),
      planeVec_norm_one hd (by norm_num), ?_⟩
    rw [planeVec_smul_add]
    have hbc : b = c := by linarith [hb.2, hc.2]
    rw [show a * 1 + b * 1 + c * (-1) = 0 by linarith,
      show a * 0 + b * 0 + c * 0 = 0 by ring, planeVec_zero]
  by_cases hb0 : b = 0
  · refine ⟨planeVec 1 0, planeVec 1 0, planeVec (-1) 0,
      planeVec_norm_one hd (by norm_num), planeVec_norm_one hd (by norm_num),
      planeVec_norm_one hd (by norm_num), ?_⟩
    rw [planeVec_smul_add]
    rw [show a * 1 + b * 1 + c * (-1) = 0 by linarith [ha.2, hc.2],
      show a * 0 + b * 0 + c * 0 = 0 by ring, planeVec_zero]
  by_cases hc0 : c = 0
  · refine ⟨planeVec 1 0, planeVec (-1) 0, planeVec 1 0,
      planeVec_norm_one hd (by norm_num), planeVec_norm_one hd (by norm_num),
      planeVec_norm_one hd (by norm_num), ?_⟩
    rw [planeVec_smul_add]
    rw [show a * 1 + b * (-1) + c * 1 = 0 by linarith [ha.2, hb.2],
      show a * 0 + b * 0 + c * 0 = 0 by ring, planeVec_zero]
  have hap : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
  have hcp : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
  let x : ℝ := (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by
    have hnum : (2 * a * b) ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 =
        (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b) := by ring
    have hfac : 0 ≤ (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b) := by
      have h1 : 0 ≤ a + b + c := by linarith
      have h2 : 0 ≤ a + b - c := by linarith [hc.2]
      have h3 : 0 ≤ b + c - a := by linarith [ha.2]
      have h4 : 0 ≤ c + a - b := by linarith [hb.2]
      positivity
    have heq : 1 - x ^ 2 =
        ((2 * a * b) ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2) / (2 * a * b) ^ 2 := by
      unfold x
      field_simp [hap.ne', hbp.ne']
    rw [heq, hnum]
    exact div_nonneg hfac (sq_nonneg _)
  let y : ℝ := Real.sqrt (1 - x ^ 2)
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    unfold y
    rw [Real.sq_sqrt h1mx2]
    ring
  let xC : ℝ := -(a + b * x) / c
  let yC : ℝ := -(b * y) / c
  have hC : xC ^ 2 + yC ^ 2 = 1 := by
    have habx : 2 * a * b * x = c ^ 2 - a ^ 2 - b ^ 2 := by
      unfold x
      field_simp [hap.ne', hbp.ne']
    have hnum : (a + b * x) ^ 2 + (b * y) ^ 2 = c ^ 2 := by
      calc (a + b * x) ^ 2 + (b * y) ^ 2
          = a ^ 2 + 2 * a * b * x + b ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = a ^ 2 + (c ^ 2 - a ^ 2 - b ^ 2) + b ^ 2 * 1 := by rw [habx, hxy]
        _ = c ^ 2 := by ring
    unfold xC yC
    field_simp [hcp.ne']
    linarith
  refine ⟨planeVec 1 0, planeVec x y, planeVec xC yC,
    planeVec_norm_one hd (by norm_num), planeVec_norm_one hd hxy,
    planeVec_norm_one hd hC, ?_⟩
  rw [planeVec_smul_add]
  have hx0 : a * 1 + b * x + c * xC = 0 := by unfold xC; field_simp [hcp.ne']; ring
  have hy0 : a * 0 + b * y + c * yC = 0 := by unfold yC; field_simp [hcp.ne']; ring
  rw [hx0, hy0, planeVec_zero]

/-- **Polygon Lemma in `V d` (`d ≥ 2`)**:
Whenever nonnegative weights `w i ∈ [0, T]` sum to `2 * T` (`T > 0`), there exist
unit vectors `u : Fin n → V d` with `∑ i, w i • u i = 0`. -/
lemma polygon_unit_vectors {d n : ℕ} (hd : 2 ≤ d) (w : Fin n → ℝ) (T : ℝ)
    (hT : 0 < T) (hw : ∀ i, w i ∈ Icc (0:ℝ) T) (hsum : ∑ i, w i = 2 * T) :
    ∃ u : Fin n → V d, (∀ i, ‖u i‖ = 1) ∧ ∑ i, w i • u i = 0 := by
  classical
  let pref : ℕ → ℝ := fun m => ∑ i : Fin n, if i.val < m then w i else 0
  have hpref_zero : pref 0 = 0 := by simp [pref]
  have hpref_n : pref n = 2 * T := by
    simp only [pref, Fin.is_lt, ↓reduceIte, hsum]
  have hex : ∃ m : ℕ, T ≤ pref m := ⟨n, by linarith⟩
  let m := Nat.find hex
  have hm_ge : T ≤ pref m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, hpref_zero] at hm_ge
    linarith
  have hm_le : m ≤ n := Nat.find_min' hex (by linarith)
  let k := m - 1
  have hk_lt : k < n := by omega
  have hkm : k + 1 = m := by omega
  have hpref_k_lt : pref k < T := by
    have hlt : k < m := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)
  let a : ℝ := ∑ i : Fin n, if i.val < k then w i else 0
  let b : ℝ := w ⟨k, hk_lt⟩
  let c : ℝ := ∑ i : Fin n, if k < i.val then w i else 0
  have hab : a + b = pref m := by
    rw [← hkm]
    have hsplit : ∀ i : Fin n,
        (if i.val < k + 1 then w i else 0) =
          (if i.val < k then w i else 0) + (if i = ⟨k, hk_lt⟩ then w i else 0) := by
      intro i
      by_cases hi : i.val < k
      · have hne : i ≠ ⟨k, hk_lt⟩ := by intro h; rw [h] at hi; exact lt_irrefl k hi
        have hlt : i.val < k + 1 := by omega
        simp [hi, hne, hlt]
      · by_cases heq : i = ⟨k, hk_lt⟩
        · subst heq; simp
        · have hne : i.val ≠ k := fun h => heq (Fin.ext h)
          have hnot : ¬ i.val < k + 1 := by omega
          simp [hi, heq, hnot]
    simp only [pref, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, a, b]
  have habc : a + b + c = 2 * T := by
    have hpart : ∀ i : Fin n,
        w i = (if i.val < k then w i else 0) +
          (if i = ⟨k, hk_lt⟩ then w i else 0) + (if k < i.val then w i else 0) := by
      intro i
      rcases lt_trichotomy i.val k with h1 | h2 | h3
      · have hne : i ≠ ⟨k, hk_lt⟩ := by intro h; rw [h] at h1; exact lt_irrefl k h1
        have hng : ¬ k < i.val := by omega
        simp [h1, hne, hng]
      · have heq : i = ⟨k, hk_lt⟩ := Fin.ext h2
        subst heq; simp
      · have hne : i ≠ ⟨k, hk_lt⟩ := by intro h; rw [h] at h3; exact lt_irrefl k h3
        have hnl : ¬ i.val < k := by omega
        simp [h3, hne, hnl]
    calc a + b + c
        = (∑ i : Fin n, if i.val < k then w i else 0) +
          (∑ i : Fin n, if i = ⟨k, hk_lt⟩ then w i else 0) +
          (∑ i : Fin n, if k < i.val then w i else 0) := by simp [a, b, c]
      _ = ∑ i : Fin n, ((if i.val < k then w i else 0) +
          (if i = ⟨k, hk_lt⟩ then w i else 0) + (if k < i.val then w i else 0)) := by
          simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin n, w i := Finset.sum_congr rfl fun i _ => (hpart i).symm
      _ = 2 * T := hsum
  have ha_mem : a ∈ Icc 0 T :=
    ⟨Finset.sum_nonneg fun i _ => by split_ifs; exact (hw i).1; exact le_rfl, hpref_k_lt.le⟩
  have hb_mem : b ∈ Icc 0 T := hw ⟨k, hk_lt⟩
  have hc_mem : c ∈ Icc 0 T :=
    ⟨Finset.sum_nonneg fun i _ => by split_ifs; exact (hw i).1; exact le_rfl, by linarith⟩
  obtain ⟨uA, uB, uC, huA, huB, huC, htri⟩ :=
    triangle_unit_vectors hd hT ha_mem hb_mem hc_mem habc
  let u : Fin n → V d := fun i =>
    if i.val < k then uA else if i = ⟨k, hk_lt⟩ then uB else uC
  refine ⟨u, fun i => by unfold u; split_ifs <;> assumption, ?_⟩
  have hterm : ∀ i : Fin n,
      w i • u i =
        (if i.val < k then w i else 0) • uA +
        (if i = ⟨k, hk_lt⟩ then w i else 0) • uB +
        (if k < i.val then w i else 0) • uC := by
    intro i
    rcases lt_trichotomy i.val k with h1 | h2 | h3
    · have hne : i ≠ ⟨k, hk_lt⟩ := by intro h; rw [h] at h1; exact lt_irrefl k h1
      have hng : ¬ k < i.val := by omega
      simp [u, h1, hne, hng]
    · have heq : i = ⟨k, hk_lt⟩ := Fin.ext h2
      subst heq; simp [u]
    · have hne : i ≠ ⟨k, hk_lt⟩ := by intro h; rw [h] at h3; exact lt_irrefl k h3
      have hnl : ¬ i.val < k := by omega
      simp [u, h3, hne, hnl]
  calc ∑ i : Fin n, w i • u i
      = ∑ i : Fin n, ((if i.val < k then w i else 0) • uA +
          (if i = ⟨k, hk_lt⟩ then w i else 0) • uB +
          (if k < i.val then w i else 0) • uC) := Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin n, if i.val < k then w i else 0) • uA +
        (∑ i : Fin n, if i = ⟨k, hk_lt⟩ then w i else 0) • uB +
        (∑ i : Fin n, if k < i.val then w i else 0) • uC := by
        simp [Finset.sum_add_distrib, Finset.sum_smul]
    _ = a • uA + b • uB + c • uC := by simp [a, b, c]
    _ = 0 := htri

/-! ### 4.2 Orthogonal Group Haar Averaging and `ball_weighted_two` -/

abbrev Orth (d : ℕ) := ↥(unitary (V d →L[ℝ] V d))

private instance orthStarContinuous (d : ℕ) : ContinuousStar (V d →L[ℝ] V d) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

private instance orthCompact (d : ℕ) : CompactSpace (Orth d) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : V d →L[ℝ] V d) 1).of_isClosed_subset isClosed_unitary ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  let U : V d ≃ₗᵢ[ℝ] V d := Unitary.linearIsometryEquiv ⟨x, hx⟩
  have hle : ‖x‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    have hval : x v = U v := rfl
    rw [hval, U.norm_map, one_mul]
  exact hle

private def actO {d : ℕ} (Q : Orth d) : V d ≃ₗᵢ[ℝ] V d :=
  Unitary.linearIsometryEquiv Q⁻¹

private lemma actO_cont (d : ℕ) : Continuous (fun p : Orth d × V d => actO p.1 p.2) :=
  (continuous_fst.inv.subtype_val).clm_apply continuous_snd

private lemma actO_right {d : ℕ} (Q R : Orth d) (y : V d) :
    actO (R * Q) (Unitary.linearIsometryEquiv R y) = actO Q y := by
  change (Unitary.linearIsometryEquiv ((R * Q)⁻¹) * Unitary.linearIsometryEquiv R) y = _
  rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rfl

private lemma orth_basis_at {d : ℕ} [NeZero d] {v : V d} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (V d), b 0 = v := by
  let t : Set (Fin d) := {0}
  have ho : Orthonormal ℝ (t.domRestrict (fun _ => v)) := by
    refine ⟨fun _ => hv, ?_⟩
    intro i j hij
    exact (hij (Subtype.ext (i.property.trans j.property.symm))).elim
  have hc : Module.finrank ℝ (V d) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc ho
  exact ⟨b, hb 0 (mem_singleton 0)⟩

private lemma orth_transitive {d : ℕ} [NeZero d] {v w : V d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : Orth d, Unitary.linearIsometryEquiv R v = w := by
  obtain ⟨b, hb⟩ := orth_basis_at hv
  obtain ⟨c, hc⟩ := orth_basis_at hw
  refine ⟨Unitary.linearIsometryEquiv.symm (b.equiv c (Equiv.refl _)), ?_⟩
  rw [MulEquiv.apply_symm_apply, ← hb, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hc]

private def orthHaar (d : ℕ) : Measure (Orth d) :=
  Measure.haarMeasure
    (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts (Orth d))

private instance orthHaar_prob (d : ℕ) : IsProbabilityMeasure (orthHaar d) := by
  constructor
  exact Measure.haarMeasure_self
    (K₀ := (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts (Orth d)))

private instance orthHaar_left (d : ℕ) : (orthHaar d).IsMulLeftInvariant := by
  unfold orthHaar
  infer_instance

lemma ball_body (d : ℕ) : Body (Metric.closedBall (0 : V d) 1) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  refine ⟨0, ?_⟩
  have hsub : Metric.ball (0 : V d) 1 ⊆ Metric.closedBall 0 1 := Metric.ball_subset_closedBall
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)

private lemma ball_orth_invariant {d : ℕ} (L : V d ≃ₗᵢ[ℝ] V d) :
    (uniformOn (Metric.closedBall (0 : V d) 1)).map L =
      uniformOn (Metric.closedBall (0 : V d) 1) := by
  have himg : L.toContinuousLinearEquiv '' Metric.closedBall (0 : V d) 1 =
      Metric.closedBall (0 : V d) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, L.norm_map] using hx
    · intro hy
      refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      simpa [Metric.mem_closedBall, dist_zero_right, L.symm.norm_map] using hy
  have h := uniform_image (ball_body d) volume volume L.toContinuousLinearEquiv
  simpa [uniformOn, uniform, himg] using h

private lemma ball_ae_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂uniformOn (Metric.closedBall (0 : V d) 1), x ≠ 0 := by
  have hnt : Nontrivial (V d) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), ?_⟩⟩
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩
    norm_num at h0
  have hzero : volume ({(0 : V d)} : Set (V d)) = 0 := measure_singleton 0
  rw [ae_iff, uniformOn, Measure.smul_apply, smul_eq_mul]
  have hsub : {x : V d | ¬ x ≠ 0} = {(0 : V d)} := by ext x; simp
  rw [hsub, Measure.restrict_apply (measurableSet_singleton 0)]
  have hle : volume ({(0 : V d)} ∩ Metric.closedBall (0 : V d) 1) = 0 :=
    measure_mono_null inter_subset_left hzero
  rw [hle, mul_zero]

private lemma actO_apply_cont {d : ℕ} (u : V d) : Continuous (fun Q : Orth d => actO Q u) :=
  (continuous_id.inv.subtype_val).clm_apply continuous_const

private lemma orth_orbit_avg {d : ℕ} [NeZero d] {u : V d} (hu : ‖u‖ = 1)
    (f : BoundedContinuousFunction (V d) ℝ) {x : V d} (hx : x ≠ 0) :
    (∫ Q, f (‖x‖ • actO Q u) ∂orthHaar d) = ∫ Q, f (actO Q x) ∂orthHaar d := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : V d := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hxn.ne']
  obtain ⟨R, hR⟩ := orth_transitive hv hu
  rw [← integral_mul_left_eq_self (μ := orthHaar d) (fun Q => f (‖x‖ • actO Q u)) R]
  congr 1; funext Q
  rw [← hR, actO_right, ← map_smul, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]

private lemma orth_ball_marginal {d : ℕ} (hd : 1 ≤ d) [NeZero d] {u : V d} (hu : ‖u‖ = 1) :
    ((uniformOn (Metric.closedBall (0 : V d) 1)).prod (orthHaar d)).map
        (fun p : V d × Orth d => ‖p.1‖ • actO p.2 u) =
      uniformOn (Metric.closedBall (0 : V d) 1) := by
  have : IsProbabilityMeasure (uniformOn (Metric.closedBall (0 : V d) 1)) :=
    uniformOn_probability (ball_body d)
  have hF_cont : Continuous (fun p : V d × Orth d => ‖p.1‖ • actO p.2 u) :=
    continuous_fst.norm.smul ((actO_apply_cont u).comp continuous_snd)
  have : IsProbabilityMeasure (((uniformOn (Metric.closedBall (0 : V d) 1)).prod (orthHaar d)).map
      (fun p : V d × Orth d => ‖p.1‖ • actO p.2 u)) :=
    Measure.isProbabilityMeasure_map hF_cont.measurable.aemeasurable
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hF_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hint1 : Integrable (fun p : V d × Orth d => f (‖p.1‖ • actO p.2 u))
      ((uniformOn (Metric.closedBall (0 : V d) 1)).prod (orthHaar d)) :=
    (integrable_const ‖f‖).mono' (f.continuous.comp hF_cont).aestronglyMeasurable
      (Eventually.of_forall fun p => f.norm_coe_le_norm _)
  have hG_cont : Continuous (fun p : V d × Orth d => f (actO p.2 p.1)) :=
    f.continuous.comp ((continuous_snd.inv.subtype_val).clm_apply continuous_fst)
  have hint2 : Integrable (fun p : V d × Orth d => f (actO p.2 p.1))
      ((uniformOn (Metric.closedBall (0 : V d) 1)).prod (orthHaar d)) :=
    (integrable_const ‖f‖).mono' hG_cont.aestronglyMeasurable
      (Eventually.of_forall fun p => f.norm_coe_le_norm _)
  calc ∫ p, f (‖p.1‖ • actO p.2 u) ∂((uniformOn (Metric.closedBall (0 : V d) 1)).prod (orthHaar d))
      = ∫ x, (∫ Q, f (‖x‖ • actO Q u) ∂orthHaar d) ∂uniformOn (Metric.closedBall (0 : V d) 1) :=
        integral_prod _ hint1
    _ = ∫ x, (∫ Q, f (actO Q x) ∂orthHaar d) ∂uniformOn (Metric.closedBall (0 : V d) 1) := by
        apply integral_congr_ae
        filter_upwards [ball_ae_ne_zero hd] with x hx
        exact orth_orbit_avg hu f hx
    _ = ∫ Q, (∫ x, f (actO Q x) ∂uniformOn (Metric.closedBall (0 : V d) 1)) ∂orthHaar d :=
        integral_integral_swap hint2
    _ = ∫ Q, (∫ x, f x ∂uniformOn (Metric.closedBall (0 : V d) 1)) ∂orthHaar d := by
        congr 1; funext Q
        conv_rhs => rw [← ball_orth_invariant (actO Q)]
        exact (integral_map (actO Q).continuous.measurable.aemeasurable
          f.continuous.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂uniformOn (Metric.closedBall (0 : V d) 1) := by
        rw [integral_const, probReal_univ, one_smul]

/-- **Euclidean Unit Ball `Weighted _ 2 0` Theorem**:
For EVERY dimension `d ≥ 2`, the uniform distribution on the closed unit ball
`B_d = Metric.closedBall (0 : V d) 1` satisfies `Weighted (uniformOn B_d) 2 0`. -/
theorem ball_weighted_two {d : ℕ} (hd : 2 ≤ d) :
    Weighted (uniformOn (Metric.closedBall (0 : V d) 1)) 2 0 := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure (uniformOn (Metric.closedBall (0 : V d) 1)) :=
    uniformOn_probability (ball_body d)
  intro n w T hT hw hsum
  obtain ⟨u, hu_norm, hu_sum⟩ := polygon_unit_vectors hd w T hT hw hsum
  let ρ : Measure (V d × Orth d) := (uniformOn (Metric.closedBall (0 : V d) 1)).prod (orthHaar d)
  let F : Fin n → V d × Orth d → V d := fun i p => ‖p.1‖ • actO p.2 (u i)
  have hF_cont (i : Fin n) : Continuous (F i) :=
    continuous_fst.norm.smul ((actO_apply_cont (u i)).comp continuous_snd)
  have hfun : (fun _ : Fin n => uniformOn (Metric.closedBall (0 : V d) 1)) = fun i => ρ.map (F i) :=
    funext fun i => (orth_ball_marginal (by omega) (hu_norm i)).symm
  rw [hfun]
  apply push_joint F (fun i => (hF_cont i).measurable) (level_closed _ _).measurableSet
  refine Eventually.of_forall fun p => ?_
  change ∑ i, w i • (‖p.1‖ • actO p.2 (u i)) = (∑ i, w i) • (0 : V d)
  rw [smul_zero]
  calc ∑ i, w i • (‖p.1‖ • actO p.2 (u i))
      = ∑ i, ‖p.1‖ • actO p.2 (w i • u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_comm]
    _ = ‖p.1‖ • actO p.2 (∑ i, w i • u i) := by rw [← Finset.smul_sum, ← map_sum]
    _ = 0 := by rw [hu_sum, map_zero, smul_zero]

/-! ### 4.3 Centered Hypercube `[-1, 1]^d` (`d ≥ 1`) -/

/-- The centered closed hypercube `[-1, 1]^d` in `V d`. -/
def cube (d : ℕ) : Set (V d) := {x : V d | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

lemma cube_body (d : ℕ) : Body (cube d) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have heq : cube d = e '' Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, fun i _ => hx i, by simp [e]⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
  rw [heq]
  have hpi : Body (Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)) := by
    refine ⟨isCompact_univ_pi fun _ => isCompact_Icc, convex_pi fun _ _ => convex_Icc _ _, ?_⟩
    refine ⟨0, ?_⟩
    have hsub : Set.univ.pi (fun _ : Fin d => Ioo (-1 : ℝ) 1) ⊆
        Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) :=
      pi_mono fun _ _ => Ioo_subset_Icc_self
    exact interior_maximal hsub (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
      (fun _ _ => by constructor <;> norm_num)
  exact hpi.image e

lemma cube_zero_mem (d : ℕ) : (0 : V d) ∈ cube d := fun _ => by constructor <;> norm_num

/-- For EVERY dimension `d ≥ 1`, the uniform distribution on the centered
hypercube `[-1, 1]^d` satisfies `Weighted (uniformOn (cube d)) 2 0`. -/
theorem cube_weighted_two : ∀ {d : ℕ}, 1 ≤ d → Weighted (uniformOn (cube d)) 2 0
  | 0, hd => absurd hd (by omega)
  | 1, _ => by
    let e : ℝ ≃L[ℝ] V 1 :=
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm
    have himg : e '' unitSegment = cube 1 := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩ i
        simpa [e] using ht
      · intro hx
        refine ⟨x 0, hx 0, ?_⟩
        ext i
        fin_cases i
        simp [e]
    have hlaw : segmentLaw.map e = uniformOn (cube 1) := by
      rw [← himg]
      exact uniform_image segment_body volume volume e
    rw [← hlaw, show (0 : V 1) = e 0 by simp]
    exact segment_weighted.linear e.toContinuousLinearMap
  | d + 2, _ => by
    have ih : Weighted (uniformOn (cube (d + 1))) 2 0 := cube_weighted_two (d := d + 1) (by omega)
    have : IsProbabilityMeasure segmentLaw := segment_body.prob volume
    have : IsProbabilityMeasure (uniformOn (cube (d + 1))) := uniformOn_probability (cube_body (d + 1))
    have hprod : Weighted (segmentLaw.prod (uniformOn (cube (d + 1)))) 2 (0, 0) :=
      segment_weighted.prod ih
    have himg : splitFirst (d + 1) '' (unitSegment ×ˢ cube (d + 1)) = cube (d + 2) := by
      ext x
      constructor
      · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa using ht
        · intro j; simpa using hy j
      · intro hx
        refine ⟨(x 0, WithLp.toLp 2 (fun i : Fin (d + 1) => x i.succ)),
          ⟨hx 0, fun i => hx i.succ⟩, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
    have hlaw : (segmentLaw.prod (uniformOn (cube (d + 1)))).map (splitFirst (d + 1)) =
        uniformOn (cube (d + 2)) := by
      have hu : segmentLaw.prod (uniformOn (cube (d + 1))) =
          uniform (volume.prod volume) (unitSegment ×ˢ cube (d + 1)) :=
        uniform_prod segment_body (cube_body (d + 1)) volume volume
      rw [hu, ← himg]
      have : ((volume : Measure ℝ).prod (volume : Measure (V (d + 1)))).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V (d + 1)))
      exact uniform_image (segment_body.prod (cube_body (d + 1)))
        ((volume : Measure ℝ).prod (volume : Measure (V (d + 1))))
        (volume : Measure (V (d + 2))) (splitFirst (d + 1))
    rw [← hlaw, show (0 : V (d + 2)) = splitFirst (d + 1) (0, 0) from (map_zero (splitFirst (d + 1))).symm]
    exact hprod.linear (splitFirst (d + 1)).toContinuousLinearMap

/-- Explicit Asymmetric Corollary A3: Truncated hypercube pyramid (cube frustum)
in EVERY dimension `D = d + 1 ≥ 2`. -/
theorem cube_frustum {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) :
    let K := e '' frustum a (cube d)
    IsConvexBody K ∧ Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K) ∧
      ∀ n : ℕ, d + 2 ≤ n → Exact n K := by
  have hcw : Weighted (uniformOn (cube d)) (Module.finrank ℝ (V d) + 1) 0 := by
    rw [finrank_euclideanSpace_fin]
    exact Weighted.weaken (cube_weighted_two hd) (by omega) (by omega)
  have hm : MixBody volume (cube d) := ⟨cube_body d, 0, hcw⟩
  have hbody : IsConvexBody (e '' frustum a (cube d)) :=
    (Body.frustum_body hm.1 ⟨ha.1.le, ha.2⟩).image e
  have hnt : (cube d).Nontrivial :=
    body_nontrivial hm.1 (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hasym : Asymmetric (e '' frustum a (cube d)) :=
    (frustum_asymmetric hm.1.1 hnt ha).image e
  refine ⟨hbody, hasym, not_two hbody hasym, fun n hn => ?_⟩
  exact frustum_exact hm ⟨ha.1.le, ha.2⟩ e (by rw [finrank_euclideanSpace_fin]; exact hn)

end BaseWeightedTwo

/-! ## Section 5: Unified Theorem B — Monotone Concave Fibers over `Weighted _ 2 0` Bases -/

section MonotoneFiberTwo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    {M : Measure E} [M.IsAddHaarMeasure] {B : Set E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E] in
lemma Body.fiber_body (hB : Body B) (h0B : (0 : E) ∈ B) {r : ℝ → ℝ} (hr : Width r) :
    Body (band (Icc (0:ℝ) 1) B r (fun _ => 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isCompact_Icc.prod hB.1).image (stretch_cont hr.cont continuous_const)
  · rintro ⟨s, x⟩ hx ⟨t, y⟩ hy u v hu hv huv
    obtain ⟨hs, x', hx', rfl⟩ := mem_band_zero.mp hx
    obtain ⟨ht, y', hy', rfl⟩ := mem_band_zero.mp hy
    have hst : u * s + v * t ∈ Icc (0:ℝ) 1 := convex_Icc (0:ℝ) 1 hs ht hu hv huv
    obtain ⟨z, hz, he⟩ := convex_combine hB.2.1 (mul_nonneg hu (hr.nn hs))
      (mul_nonneg hv (hr.nn ht)) hx' hy'
    have hconc : u * r s + v * r t ≤ r (u * s + v * t) := by
      simpa [smul_eq_mul] using hr.conc.2 hs ht hu hv huv
    have hS_nn : 0 ≤ u * r s + v * r t :=
      add_nonneg (mul_nonneg hu (hr.nn hs)) (mul_nonneg hv (hr.nn ht))
    refine mem_band_zero.mpr ⟨hst, ?_⟩
    rcases (hr.nn hst).eq_or_lt with hr0 | hr_pos
    · have hS0 : u * r s + v * r t = 0 := le_antisymm (hconc.trans_eq hr0.symm) hS_nn
      refine ⟨0, h0B, ?_⟩
      change r (u * s + v * t) • (0 : E) = u • r s • x' + v • r t • y'
      rw [smul_zero, smul_smul, smul_smul, ← he, hS0, zero_smul]
    · let lam : ℝ := (u * r s + v * r t) / r (u * s + v * t)
      have hlam0 : 0 ≤ lam := div_nonneg hS_nn hr_pos.le
      have hlam1 : lam ≤ 1 := (div_le_one hr_pos).mpr hconc
      have hwB : lam • z ∈ B := by
        simpa [smul_zero, add_zero] using hB.2.1 hz h0B hlam0 (sub_nonneg.mpr hlam1) (by ring)
      refine ⟨lam • z, hwB, ?_⟩
      change r (u * s + v * t) • (lam • z) = u • r s • x' + v • r t • y'
      rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne', he, smul_smul, smul_smul]
  · obtain ⟨x, hx⟩ := hB.2.2
    let t0 : ℝ := 1 / 2
    let p : ℝ × E := (t0, r t0 • x)
    let f : ℝ × E → E := fun q => (r q.1)⁻¹ • q.2
    have hpos : 0 < r t0 := hr.pos (by unfold t0; constructor <;> norm_num)
    have hf : ContinuousAt f p :=
      ((hr.cont.continuousAt.comp continuousAt_fst).inv₀
        (show (r ∘ Prod.fst) p ≠ 0 from hpos.ne')).smul continuousAt_snd
    have hfp : f p = x := inv_smul_smul₀ hpos.ne' x
    have h1 : ∀ᶠ q : ℝ × E in 𝓝 p, q.1 ∈ Ioo (0:ℝ) 1 :=
      continuousAt_fst.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change t0 ∈ Ioo (0:ℝ) 1; unfold t0; constructor <;> norm_num))
    have h2 : ∀ᶠ q : ℝ × E in 𝓝 p, 0 < r q.1 :=
      (hr.cont.continuousAt.comp continuousAt_fst).eventually (Ioi_mem_nhds hpos)
    have h3 : ∀ᶠ q in 𝓝 p, f q ∈ B :=
      hf.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hfp.symm ▸ hx : f p ∈ interior B))
    refine ⟨p, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply mem_of_superset (h1.and (h2.and h3))
    rintro ⟨s, y⟩ ⟨hs, hsp, hy⟩
    exact mem_band_zero.mpr ⟨Ioo_subset_Icc_self hs, _, hy, smul_inv_smul₀ hsp.ne' y⟩

lemma fiber_two_coupling (hB : Body B) (hW : Weighted (uniform M B) 2 0)
    {r : ℝ → ℝ} (hr : Width r) {n : ℕ} (hn4 : 4 ≤ n) (hnd : Module.finrank ℝ E + 2 ≤ n) :
    Joint (level (fun _ : Fin n => (1 : ℝ)) ((n : ℝ) * mean (fun x => (r x) ^ Module.finrank ℝ E), (0 : E)))
      (fun _ => uniform (volume.prod M) (band (Icc (0:ℝ) 1) B r (fun _ => 0))) := by
  have := hB.prob M
  let d := Module.finrank ℝ E
  let p : ℝ → ℝ := fun x => (r x) ^ d
  have hp_cont : Continuous p := hr.cont.pow d
  have hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x := fun x hx => pow_nonneg (hr.nn hx) d
  have hp_anti : AntitoneOn p (Icc (0:ℝ) 1) := fun x hx y hy hxy =>
    pow_le_pow_left₀ (hr.nn hy) (hr.anti hx hy hxy) d
  have hp_pos : 0 < area p := by
    apply intervalIntegral.integral_pos zero_lt_one hp_cont.continuousOn
      (fun x hx => hp_nn x (Ioc_subset_Icc_self hx))
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p, hr.start]⟩
  have := antitone_prob hp_cont hp_nn hp_pos
  have hmean_lo : 1 / ((d : ℝ) + 2) ≤ mean p := width_pow_mean_lower hr d
  have hmean_hi : mean p ≤ 1 / 2 := antitone_mean_le_half hp_cont hp_anti hp_pos
  have h1 : 1 ≤ (n : ℝ) * mean p := by
    have hn' : (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnd
    have hmul := mul_le_mul_of_nonneg_right hn' (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) + 2))
    rw [mul_one_div_cancel (by positivity : (d : ℝ) + 2 ≠ 0)] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hmean_lo (Nat.cast_nonneg n))
  have hband : ((law p).prod (uniform M B)).map (stretch r (fun _ => 0)) =
      uniform (volume.prod M) (band (Icc (0:ℝ) 1) B r (fun _ => 0)) := by
    apply band_uniform volume M isCompact_Icc hB.1 hr.cont continuous_const
      (fun x hx => hr.nn hx) (inv_nonneg.mpr hp_pos.le)
    rfl
  rw [← hband]
  obtain ⟨ρ, hρ, hz, hm⟩ := antitone_density_joint hp_cont hp_nn hp_anti hp_pos (by omega) h1
  apply section_joint isCompact_Icc hB.1
    ((law_inside p).mono fun _ ht => Ioo_subset_Icc_self ht)
    (hB.support M) hW hr.cont continuous_const
  refine ⟨ρ, hρ, ?_, hm⟩
  filter_upwards [hz] with x hx
  have hlow : (n : ℝ) * (1 - mean p) ≤ ∑ j, r (x j) := by
    have hsum_low := Finset.sum_le_sum (s := Finset.univ) fun j _ => hr.lower (hx.1 j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hx.2] at hsum_low
    linarith
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hsum_ge_two : (2 : ℝ) ≤ ∑ j, r (x j) := by nlinarith
  let T : ℝ := (∑ j, r (x j)) / 2
  have hT : 1 ≤ T := by dsimp only [T]; linarith
  refine ⟨by simpa only [one_smul] using hx.2, by simp, T, by linarith, ?_, ?_⟩
  · intro i
    rw [one_mul]
    exact ⟨hr.nn (hx.1 i), by linarith [hr.upper (hx.1 i)]⟩
  · simp only [one_mul, T, Nat.cast_ofNat]
    ring

/-- **Unified Theorem B (`monotone_fiber_two`)**:
For ANY `d`-dimensional convex body `B ⊆ E` with `0 ∈ B` and `Weighted (uniform M B) 2 0`,
ANY continuous, concave, antitone profile `g : [0, 1] → ℝ≥0` with `g 0 > 0`,
ANY invertible linear map `e : (ℝ × E) ≃L[ℝ] V (d + 1)`, and ANY shift `z : V (d + 1)`:
the monotone fiber body `K = (z + e ·) '' band [0, 1] B g 0` is a convex body,
completely mixable for EVERY `n ≥ max 4 (d + 2)` (which equals the exact Wang
critical threshold `D + 1` in every dimension `D = d + 1 ≥ 3`), and strictly
asymmetric (hence not `2`-mixable) whenever `B` is nontrivial and `g 1 < g 0`. -/
theorem monotone_fiber_two {D : ℕ} (hB : Body B) (h0B : (0 : E) ∈ B)
    (hW : Weighted (uniform M B) 2 0)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hv : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (hd : AntitoneOn g (Icc (0:ℝ) 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1)
    (e : (ℝ × E) ≃L[ℝ] V D) (z : V D) :
    let K := (fun p => z + e p) '' band (Icc (0:ℝ) 1) B g (fun _ => 0)
    IsConvexBody K ∧
      (∀ n : ℕ, max 4 (Module.finrank ℝ E + 2) ≤ n → Exact n K) ∧
      ((B.Nontrivial ∧ g 1 < g 0) → Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K)) := by
  obtain ⟨r, hr, hre⟩ := normalize_width hc hv hd h0 h1
  let Escale : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (scaleE (g 0) h0)
  have hR : band (Icc (0:ℝ) 1) B g (fun _ => 0) =
      Escale '' band (Icc (0:ℝ) 1) B r (fun _ => 0) := by
    ext ⟨t, y⟩
    rw [mem_band_zero]
    constructor
    · rintro ⟨ht, x, hx, rfl⟩
      refine ⟨(t, r t • x), mem_band_zero.mpr ⟨ht, x, hx, rfl⟩, ?_⟩
      change (t, g 0 • (r t • x)) = (t, g t • x)
      rw [hre t ht, smul_smul, mul_div_cancel₀ _ h0.ne']
    · rintro ⟨⟨s, v⟩, hvB, heq⟩
      obtain ⟨hs, x, hx, rfl⟩ := mem_band_zero.mp hvB
      change (s, g 0 • (r s • x)) = (t, y) at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨hs, x, hx, ?_⟩
      rw [hre s hs, smul_smul, mul_div_cancel₀ _ h0.ne']
  let T := Escale.trans e
  let S := band (Icc (0:ℝ) 1) B r (fun _ => 0)
  let A := (fun p => z + T p) '' S
  have hS_body : Body S := Body.fiber_body hB h0B hr
  have hA_body : IsConvexBody A := by
    have h := (hS_body.image T).translate z
    rw [image_image] at h
    exact h
  have hKA : (fun p => z + e p) '' band (Icc (0:ℝ) 1) B g (fun _ => 0) = A := by
    rw [hR, image_image]
    rfl
  have hexact : ∀ n : ℕ, max 4 (Module.finrank ℝ E + 2) ≤ n → Exact n A := by
    intro n hn
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
    have hnd : Module.finrank ℝ E + 2 ≤ n := le_trans (le_max_right _ _) hn
    apply (exact_iff A hA_body n).mpr
    let F : ℝ × E → V D := fun p => z + T p
    have hlaw : (uniform (volume.prod M) S).map F = uniformOn A := by
      have hA_eq : A = (fun x => z + x) '' (T '' S) := by rw [image_image]
      have : ((volume : Measure ℝ).prod M).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) M
      rw [hA_eq, ← translate_law (hS_body.image T) z,
        show F = (fun x => z + x) ∘ T from rfl,
        ← Measure.map_map (show Measurable (fun x => z + x) by fun_prop) T.continuous.measurable,
        uniform_image hS_body ((volume : Measure ℝ).prod M) (volume : Measure (V D)) T]
      rfl
    let s := n • z + T ((n : ℝ) * mean (fun x => (r x) ^ Module.finrank ℝ E), (0 : E))
    let L : Set (Fin n → V D) := {x | ∑ i, x i = s}
    have hL : MeasurableSet L := (isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).measurableSet
    have hj : Joint L (fun _ => uniformOn A) := by
      rw [← hlaw]
      apply (fiber_two_coupling hB hW hr hn4 hnd).push (fun _ => F)
        (fun _ => (continuous_const.add T.continuous).measurable) hL
      intro x hx
      change ∑ i, (1 : ℝ) • x i = ((n : ℝ) * mean (fun t => (r t) ^ Module.finrank ℝ E), 0) at hx
      simp only [one_smul] at hx
      change ∑ i, (z + T (x i)) = s
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← map_sum, hx]
    obtain ⟨π, hπ, hπs, hπm⟩ := hj
    exact ⟨π, hπ, hπm, s, hπs⟩
  have hasym : (B.Nontrivial ∧ g 1 < g 0) → Asymmetric A ∧ ¬ CompletelyMixable 2 (uniformOn A) := by
    rintro ⟨hnt, hlt⟩
    have hr1 : r 1 < 1 := by
      rw [hre 1 (right_mem_Icc.mpr zero_le_one)]
      exact (div_lt_one h0).mpr hlt
    have ha : Asymmetric A := by
      have := ((band_asymmetric hB.1 hnt hr.start hr.finish hr1).image T).translate z
      rwa [image_image] at this
    exact ⟨ha, not_two hA_body ha⟩
  change IsConvexBody ((fun p => z + e p) '' band (Icc (0:ℝ) 1) B g (fun _ => 0)) ∧ _
  rw [hKA]
  exact ⟨hA_body, hexact, hasym⟩

/-- **High-Dimensional Bodies of Revolution (`revolution_exact`)**:
For EVERY `d ≥ 2` (`D = d + 1 ≥ 3`) and ANY continuous, concave, antitone radius
function `g : [0, 1] → ℝ≥0` with `g 0 > 0`, the body of revolution
`{(t, y) ∈ [0, 1] × V d | ‖y‖ ≤ g t}` (under any invertible linear equivalence
and shift in `V (d + 1)`) is a convex body, completely mixable for EVERY
`n ≥ d + 2 = D + 1`, and asymmetric (not `2`-mixable) whenever `g 1 < g 0`. -/
theorem revolution_exact {d : ℕ} (hd : 2 ≤ d)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hv : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (hanti : AntitoneOn g (Icc (0:ℝ) 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun p => z + e p) '' {p : ℝ × V d | p.1 ∈ Icc (0:ℝ) 1 ∧ ‖p.2‖ ≤ g p.1}
    IsConvexBody K ∧
      (∀ n : ℕ, d + 2 ≤ n → Exact n K) ∧
      (g 1 < g 0 → Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K)) := by
  have hband_eq : band (Icc (0:ℝ) 1) (Metric.closedBall (0 : V d) 1) g (fun _ => 0) =
      {p : ℝ × V d | p.1 ∈ Icc (0:ℝ) 1 ∧ ‖p.2‖ ≤ g p.1} := by
    ext ⟨t, y⟩
    rw [mem_band_zero]
    constructor
    · rintro ⟨ht, x, hx, rfl⟩
      have hgt : 0 ≤ g t := h1.trans (hanti ht (right_mem_Icc.mpr zero_le_one) ht.2)
      refine ⟨ht, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgt]
      have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact mul_le_of_le_one_right hgt hx1
    · rintro ⟨ht, hy⟩
      have hgt : 0 ≤ g t := h1.trans (hanti ht (right_mem_Icc.mpr zero_le_one) ht.2)
      rcases hgt.eq_or_lt with hgt0 | hgtp
      · rw [← hgt0] at hy
        have hy0 : y = 0 := norm_le_zero_iff.mp hy
        refine ⟨ht, 0, Metric.mem_closedBall_self zero_le_one, by simp [hy0]⟩
      · refine ⟨ht, (g t)⁻¹ • y, ?_, smul_inv_smul₀ hgtp.ne' y⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hgtp), inv_mul_le_iff₀ hgtp, mul_one]
        exact hy
  have hfr : Module.finrank ℝ (V d) = d := finrank_euclideanSpace_fin
  have h0B : (0 : V d) ∈ Metric.closedBall (0 : V d) 1 := Metric.mem_closedBall_self zero_le_one
  have hntB : (Metric.closedBall (0 : V d) 1).Nontrivial :=
    body_nontrivial (ball_body d) (by omega)
  have hm := monotone_fiber_two (ball_body d) h0B (ball_weighted_two hd) hc hv hanti h0 h1 e z
  dsimp only at hm ⊢
  rw [hfr] at hm
  rw [← hband_eq]
  exact ⟨hm.1, fun n hn => hm.2.1 n (by omega), fun hlt => hm.2.2 ⟨hntB, hlt⟩⟩

end MonotoneFiberTwo

/-! ## Section 6: Explicit Asymmetric Corollaries in EVERY Dimension `D ≥ 2` -/

section AllDimCorollaries

/-- The `D`-dimensional closed unit hemisphere `{x : V D | 0 ≤ x 0 ∧ ‖x‖ ≤ 1}`. -/
def hemisphere (D : ℕ) [NeZero D] : Set (V D) := {x : V D | 0 ≤ x 0 ∧ ‖x‖ ≤ 1}

/-- The `D`-dimensional closed spherical cap `{x : V D | h ≤ x 0 ∧ ‖x‖ ≤ 1}`. -/
def sphericalCap (D : ℕ) [NeZero D] (h : ℝ) : Set (V D) := {x : V D | h ≤ x 0 ∧ ‖x‖ ≤ 1}

/-- The `(d + 1)`-dimensional curved box `{(t, y) ∈ [0, 1] × V d | ∀ i, |y_i| ≤ g t}`. -/
def curvedBox (d : ℕ) (g : ℝ → ℝ) : Set (V (d + 1)) :=
  {x : V (d + 1) | x 0 ∈ Icc (0:ℝ) 1 ∧ ∀ i : Fin d, |x i.succ| ≤ g (x 0)}

/-- Cap radius profile on `[0, 1]` corresponding to `x₀ = h + (1 - h) * t`. -/
def capWidth (h t : ℝ) : ℝ := Real.sqrt (1 - (h + (1 - h) * t) ^ 2)

lemma capWidth_concave {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (capWidth h) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hfx : h + (1 - h) * x ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [hh.1, hh.2, hx.1], by nlinarith [hh.1, hh.2, hx.2]⟩
  have hfy : h + (1 - h) * y ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [hh.1, hh.2, hy.1], by nlinarith [hh.1, hh.2, hy.2]⟩
  have haff : h + (1 - h) * (a * x + b * y) = a * (h + (1 - h) * x) + b * (h + (1 - h) * y) := by
    calc h + (1 - h) * (a * x + b * y)
        = (a + b) * h + (1 - h) * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (h + (1 - h) * x) + b * (h + (1 - h) * y) := by ring
  simpa only [capWidth, arcWidth, smul_eq_mul, haff] using arc_concave.2 hfx hfy ha hb hab

lemma capWidth_anti {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) :
    AntitoneOn (capWidth h) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hfx : h + (1 - h) * x ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [hh.1, hh.2, hx.1], by nlinarith [hh.1, hh.2, hx.2]⟩
  have hfy : h + (1 - h) * y ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [hh.1, hh.2, hy.1], by nlinarith [hh.1, hh.2, hy.2]⟩
  exact arc_width.anti hfx hfy (by nlinarith [hh.2])

/-- **Corollary B1 (`spherical_cap_all_dim`)**:
For EVERY dimension `D ≥ 2` and EVERY height `h ∈ [0, 1)`, the closed spherical
cap `{x : V D | h ≤ x 0 ∧ ‖x‖ ≤ 1}` is a convex body, strictly asymmetric, NOT
`2`-completely mixable, and **`n`-completely mixable for EVERY `n ≥ D + 1`**! -/
theorem spherical_cap_all_dim {D : ℕ} (hD : 2 ≤ D) [NeZero D] {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) :
    IsConvexBody (sphericalCap D h) ∧ Asymmetric (sphericalCap D h) ∧
      ¬ CompletelyMixable 2 (uniformOn (sphericalCap D h)) ∧
      ∀ n : ℕ, D + 1 ≤ n → Exact n (sphericalCap D h) := by
  have h1mh : 0 < 1 - h := sub_pos.mpr hh.2
  have hcap_cont : ContinuousOn (capWidth h) (Icc (0:ℝ) 1) :=
    (show Continuous (capWidth h) by unfold capWidth; fun_prop).continuousOn
  have hcap0 : 0 < capWidth h 0 := by
    unfold capWidth
    rw [mul_zero, add_zero]
    exact Real.sqrt_pos.mpr (by nlinarith [hh.1, hh.2])
  have hcap1 : capWidth h 1 = 0 := by
    unfold capWidth
    have : 1 - (h + (1 - h) * 1) ^ 2 = 0 := by ring
    rw [this, Real.sqrt_zero]
  cases D with
  | zero => omega
  | succ d =>
    rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
    · -- D = 2: via `monotone_plane`
      let e : (ℝ × ℝ) ≃L[ℝ] V 2 :=
        ((rescale (1 - h) h1mh).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans axes.symm
      let z : V 2 := axes.symm (h, 0)
      have heq : (fun p => z + e p) '' {p : ℝ × ℝ | p.1 ∈ Icc (0:ℝ) 1 ∧ |p.2| ≤ capWidth h p.1} =
          sphericalCap 2 h := by
        ext x
        constructor
        · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
          have hx0 : (z + e (t, y)) 0 = h + (1 - h) * t := by
            simp [z, e, rescale, axes]; ring
          have hx1 : (z + e (t, y)) 1 = y := by
            simp [z, e, rescale, axes]
          have hnorm : ‖z + e (t, y)‖ ^ 2 = (h + (1 - h) * t) ^ 2 + y ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx0, hx1]
          have h1m : 0 ≤ 1 - (h + (1 - h) * t) ^ 2 := by
            have hlt : h + (1 - h) * t ≤ 1 := by nlinarith [hh.1, hh.2, ht.2]
            have hge : 0 ≤ h + (1 - h) * t := by nlinarith [hh.1, hh.2, ht.1]
            nlinarith
          have hy2 : y ^ 2 ≤ 1 - (h + (1 - h) * t) ^ 2 := by
            have := (Real.le_sqrt (abs_nonneg y) h1m).mp hy
            rwa [sq_abs] at this
          refine ⟨by rw [hx0]; nlinarith [ht.1, h1mh], ?_⟩
          nlinarith [norm_nonneg (z + e (t, y))]
        · rintro ⟨hx0, hxn⟩
          have hnorm : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
            have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            nlinarith [norm_nonneg x]
          have hx0_le : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
          let t : ℝ := (x 0 - h) / (1 - h)
          have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx0) h1mh.le,
            (div_le_one h1mh).mpr (by linarith)⟩
          have haff : h + (1 - h) * t = x 0 := by
            unfold t; rw [mul_div_cancel₀ _ h1mh.ne']; ring
          refine ⟨(t, x 1), ⟨ht, ?_⟩, ?_⟩
          · change |x 1| ≤ Real.sqrt (1 - (h + (1 - h) * t) ^ 2)
            rw [haff]
            apply (Real.le_sqrt (abs_nonneg _) (by nlinarith [sq_nonneg (x 1)])).mpr
            rw [sq_abs]; linarith
          · ext i
            fin_cases i
            · simp [z, e, rescale, axes, mul_comm (t), haff]
            · simp [z, e, rescale, axes]
      have hm := monotone_plane hcap_cont (capWidth_concave hh) (capWidth_anti hh)
        hcap0 (by rw [hcap1]) e z
      dsimp only at hm
      rw [heq] at hm
      have ha := hm.2.2 (by rw [hcap1]; exact hcap0)
      exact ⟨hm.1, ha.1, ha.2, fun n hn => hm.2.1 n (by omega)⟩
    · -- D = d + 1 ≥ 3: via `revolution_exact`
      let e : (ℝ × V d) ≃L[ℝ] V (d + 1) :=
        ((rescale (1 - h) h1mh).prodCongr (ContinuousLinearEquiv.refl ℝ (V d))).trans (splitFirst d)
      let z : V (d + 1) := splitFirst d (h, 0)
      have heq : (fun p => z + e p) '' {p : ℝ × V d | p.1 ∈ Icc (0:ℝ) 1 ∧ ‖p.2‖ ≤ capWidth h p.1} =
          sphericalCap (d + 1) h := by
        ext x
        constructor
        · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
          have hpt : z + e (t, y) = splitFirst d (h + (1 - h) * t, y) := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [z, e, rescale]; ring
            · intro j; simp [z, e, rescale]
          dsimp only
          rw [hpt]
          have h1m : 0 ≤ 1 - (h + (1 - h) * t) ^ 2 := by
            have hlt : h + (1 - h) * t ≤ 1 := by nlinarith [hh.1, hh.2, ht.2]
            have hge : 0 ≤ h + (1 - h) * t := by nlinarith [hh.1, hh.2, ht.1]
            nlinarith
          have hy2 : ‖y‖ ^ 2 ≤ 1 - (h + (1 - h) * t) ^ 2 :=
            (Real.le_sqrt (norm_nonneg y) h1m).mp hy
          refine ⟨by simp; nlinarith [ht.1, h1mh], ?_⟩
          have hns := splitFirst_norm_sq d (h + (1 - h) * t) y
          nlinarith [norm_nonneg (splitFirst d (h + (1 - h) * t, y))]
        · rintro ⟨hx0, hxn⟩
          let y : V d := WithLp.toLp 2 (fun i : Fin d => x i.succ)
          have hx_split : x = splitFirst d (x 0, y) := by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp [y]
          have hnorm : (x 0) ^ 2 + ‖y‖ ^ 2 ≤ 1 := by
            have hns := splitFirst_norm_sq d (x 0) y
            rw [← hx_split] at hns
            nlinarith [norm_nonneg x]
          have hx0_le : x 0 ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
          let t : ℝ := (x 0 - h) / (1 - h)
          have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx0) h1mh.le,
            (div_le_one h1mh).mpr (by linarith)⟩
          have haff : h + (1 - h) * t = x 0 := by
            unfold t; rw [mul_div_cancel₀ _ h1mh.ne']; ring
          refine ⟨(t, y), ⟨ht, ?_⟩, ?_⟩
          · change ‖y‖ ≤ Real.sqrt (1 - (h + (1 - h) * t) ^ 2)
            rw [haff]
            exact (Real.le_sqrt (norm_nonneg y) (by nlinarith [sq_nonneg ‖y‖])).mpr (by linarith)
          · ext i
            refine Fin.cases ?_ ?_ i
            · simp [z, e, rescale, mul_comm t, haff]
            · intro j; simp [z, e, rescale, y]
      have hrev := revolution_exact hd2 hcap_cont (capWidth_concave hh) (capWidth_anti hh)
        hcap0 (by rw [hcap1]) e z
      dsimp only at hrev
      rw [heq] at hrev
      have ha := hrev.2.2 (by rw [hcap1]; exact hcap0)
      exact ⟨hrev.1, ha.1, ha.2, fun n hn => hrev.2.1 n (by omega)⟩

/-- **Corollary B2 (`hemisphere_all_dim`)**:
For EVERY dimension `D ≥ 2`, the `D`-dimensional closed unit hemisphere
`{x : V D | 0 ≤ x 0 ∧ ‖x‖ ≤ 1}` is a convex body, strictly asymmetric, NOT
`2`-completely mixable, and **`n`-completely mixable for EVERY `n ≥ D + 1`**! -/
theorem hemisphere_all_dim {D : ℕ} (hD : 2 ≤ D) [NeZero D] :
    IsConvexBody (hemisphere D) ∧ Asymmetric (hemisphere D) ∧
      ¬ CompletelyMixable 2 (uniformOn (hemisphere D)) ∧
      ∀ n : ℕ, D + 1 ≤ n → Exact n (hemisphere D) :=
  spherical_cap_all_dim hD ⟨le_rfl, zero_lt_one⟩

/-- **Corollary B3 (`curved_box_all_dim`)**:
For EVERY `d ≥ 1` (i.e. EVERY dimension `D = d + 1 ≥ 2`) and ANY continuous,
concave, antitone `g : [0, 1] → ℝ≥0` with `g 0 > 0`, the curved box
`{x : V (d + 1) | x 0 ∈ [0, 1] ∧ ∀ i, |x (i.succ)| ≤ g (x 0)}` is a convex body,
**`n`-completely mixable for EVERY `n ≥ d + 2 = D + 1`**, and asymmetric (not
`2`-mixable) whenever `g 1 < g 0`. -/
theorem curved_box_all_dim {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hv : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (hanti : AntitoneOn g (Icc (0:ℝ) 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1) :
    IsConvexBody (curvedBox d g) ∧
      (∀ n : ℕ, d + 2 ≤ n → Exact n (curvedBox d g)) ∧
      (g 1 < g 0 → Asymmetric (curvedBox d g) ∧ ¬ CompletelyMixable 2 (uniformOn (curvedBox d g))) := by
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
  · -- d = 1 (D = 2): via `monotone_plane`
    have heq : (fun p => (0 : V 2) + axes.symm p) ''
        {p : ℝ × ℝ | p.1 ∈ Icc (0:ℝ) 1 ∧ |p.2| ≤ g p.1} = curvedBox 1 g := by
      ext x
      constructor
      · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
        refine ⟨by simpa [axes] using ht, fun i => ?_⟩
        fin_cases i
        simpa [axes] using hy
      · rintro ⟨hx0, hx1⟩
        refine ⟨(x 0, x 1), ⟨hx0, hx1 0⟩, ?_⟩
        ext i; fin_cases i <;> simp [axes]
    have hm := monotone_plane hc hv hanti h0 h1 axes.symm 0
    dsimp only at hm
    rw [heq] at hm
    exact ⟨hm.1, fun n hn => hm.2.1 n (by omega), hm.2.2⟩
  · -- d ≥ 2 (D = d + 1 ≥ 3): via `monotone_fiber_two` + `cube_weighted_two`
    have heq : (fun p => (0 : V (d + 1)) + splitFirst d p) ''
        band (Icc (0:ℝ) 1) (cube d) g (fun _ => 0) = curvedBox d g := by
      ext x
      constructor
      · rintro ⟨⟨t, y⟩, hmem, rfl⟩
        obtain ⟨ht, u, hu, rfl⟩ := mem_band_zero.mp hmem
        have hgt : 0 ≤ g t := h1.trans (hanti ht (right_mem_Icc.mpr zero_le_one) ht.2)
        refine ⟨by simpa using ht, fun i => ?_⟩
        simp only [zero_add, splitFirst_succ, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg hgt]
        exact mul_le_of_le_one_right hgt (abs_le.mpr (hu i))
      · rintro ⟨hx0, hxsucc⟩
        let y : V d := WithLp.toLp 2 (fun i : Fin d => x i.succ)
        have hsplit : (0 : V (d + 1)) + splitFirst d (x 0, y) = x := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [y]
        refine ⟨(x 0, y), mem_band_zero.mpr ⟨hx0, ?_⟩, hsplit⟩
        have hgt : 0 ≤ g (x 0) := h1.trans (hanti hx0 (right_mem_Icc.mpr zero_le_one) hx0.2)
        rcases hgt.eq_or_lt with hgt0 | hgtp
        · refine ⟨0, cube_zero_mem d, ?_⟩
          ext i
          have hi : |x i.succ| ≤ 0 := by simpa [hgt0] using hxsucc i
          simp [y, abs_nonpos_iff.mp hi]
        · refine ⟨(g (x 0))⁻¹ • y, ?_, smul_inv_smul₀ hgtp.ne' y⟩
          intro i
          apply abs_le.mp
          simp only [y, PiLp.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hgtp)]
          rw [inv_mul_le_iff₀ hgtp, mul_one]
          exact hxsucc i
    have hfr : Module.finrank ℝ (V d) = d := finrank_euclideanSpace_fin
    have hntC : (cube d).Nontrivial := body_nontrivial (cube_body d) (by omega)
    have hm := monotone_fiber_two (cube_body d) (cube_zero_mem d)
      (cube_weighted_two (by omega)) hc hv hanti h0 h1 (splitFirst d) 0
    dsimp only at hm ⊢
    rw [hfr, heq] at hm
    exact ⟨hm.1, fun n hn => hm.2.1 n (by omega), fun hlt => hm.2.2 ⟨hntC, hlt⟩⟩

end AllDimCorollaries

end Wang.MonotoneFiber
