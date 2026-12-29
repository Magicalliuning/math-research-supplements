import WidthTest
import Rectangles

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Strip

variable {g f : ℝ → ℝ} {n : ℕ}

def law (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0:ℝ) 1)).withDensity (fun t => ENNReal.ofReal ((area g)⁻¹ * g t))

lemma Width.prob (h : Width g) : IsProbabilityMeasure (law g) := by
  let p := fun t => (area g)⁻¹ * g t
  have hc : Continuous p := continuous_const.mul h.cont
  have hi : IntegrableOn p (Icc 0 1) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 1)] p :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
      mul_nonneg (inv_nonneg.mpr h.area_pos.le) (h.nn ht)
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  unfold p
  rw [intervalIntegral.integral_const_mul,show (∫ t in (0:ℝ)..1, g t) = area g from rfl,
    inv_mul_cancel₀ h.area_pos.ne',ENNReal.ofReal_one]

lemma law_inside (g : ℝ → ℝ) : ∀ᵐ t ∂law g, t ∈ Ioo (0:ℝ) 1 := by
  rw [law,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

lemma Width.integral (h : Width g) (f : ℝ → ℝ) :
    (∫ t, f t ∂law g) = (area g)⁻¹ * ∫ t in (0:ℝ)..1, g t * f t := by
  have hc : Continuous (fun t => (area g)⁻¹ * g t) := continuous_const.mul h.cont
  rw [law,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr h.area_pos.le) (h.nn ht)),
    smul_eq_mul,mul_assoc]

lemma Width.compact (h : Width g) (m : ℝ) (n : ℕ) : IsCompact (Legal g m n) := by
  have he : Legal g m n = {x : Vec n | ∀ i, x i ∈ Icc (0:ℝ) 1} ∩
      ({x | ∑ i, x i = (n:ℝ)*m} ∩ {x | ∀ i, 2*g (x i) ≤ ∑ j, g (x j)}) := by
    ext; rfl
  rw [he]
  apply (isCompact_pi_infinite fun _ : Fin n => isCompact_Icc).inter_right
  refine (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const).inter ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.mul (h.cont.comp (continuous_apply i)))
    (continuous_finsetSum _ fun j _ => h.cont.comp (continuous_apply j))

lemma Width.nonempty (h : Width g) (hn : 3 ≤ n) : (Legal g (mean g) n).Nonempty := by
  by_contra hempty
  have ht : Pass g (mean g) n (fun _ => -1) := by
    intro x hx
    exact (hempty ⟨x,hx⟩).elim
  have htest := width_test h hn continuous_const ht
  simp only [mul_neg,mul_one,intervalIntegral.integral_neg] at htest
  exact (neg_lt_zero.mpr h.area_pos).not_ge htest

lemma one_height_test (hg : Width g) (hn : 3 ≤ n) (hf : Continuous f) :
    ∃ x ∈ Legal g (mean g) n, ∑ i, f (x i) ≤ (n:ℝ) * ∫ t, f t ∂law g := by
  have hf' : Continuous (fun x : Vec n => ∑ i, f (x i)) :=
    continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)
  obtain ⟨x,hx,hmin⟩ := (hg.compact _ _).exists_isMinOn (hg.nonempty hn) hf'.continuousOn
  let b := (∑ i, f (x i)) / n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : n * b = ∑ i, f (x i) := mul_div_cancel₀ _ hn'.ne'
  have ht : Pass g (mean g) n (fun t => f t - b) := by
    intro y hy
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,hb]
    exact sub_nonneg.mpr (hmin hy)
  have hi := width_test (f := fun t => f t - b) hg hn (hf.sub continuous_const) ht
  have he : (∫ t in (0:ℝ)..1, g t * (f t - b)) =
      (∫ t in (0:ℝ)..1, g t * f t) - area g * b := by
    simp only [mul_sub]
    have h1 : Continuous (fun t => g t * f t) := hg.cont.mul hf
    have h2 : Continuous (fun t => g t * b) := hg.cont.mul continuous_const
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const]; rfl
  rw [he,sub_nonneg] at hi
  refine ⟨x,hx,?_⟩
  rw [← hb,hg.integral,← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hg.area_pos).mpr (by rwa [mul_comm])) hn'.le

theorem coupled_heights (hg : Width g) (hn : 3 ≤ n) :
    Joint (Legal g (mean g) n) (fun _ => law g) := by
  have := hg.prob
  have : NeZero n := ⟨by omega⟩
  apply JointMoment.joint (hg.compact _ _)
  intro f
  obtain ⟨x,hx,hl⟩ := one_height_test hg hn (f := fun t => ∑ i, f i t)
    (continuous_finsetSum _ fun i _ => (f i).continuous)
  let S (j : Fin n) := ∑ i, f i (x (i+j))
  let b := ∑ i, ∫ y, f i y ∂law g
  have he : (∑ j, S j) ≤ ∑ _ : Fin n, b := by
    unfold S b
    rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_comm,integral_finsetSum _ (fun i _ => (f i).integrable _)] at hl
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (x j)))) hl
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  refine ⟨fun i => x (i+j),⟨fun i => hx.1 _,
    (Equiv.sum_comp (Equiv.addRight j) x).trans hx.2.1,?_⟩,hj⟩
  intro i
  exact (hx.2.2 (i+j)).trans_eq
    (Equiv.sum_comp (Equiv.addRight j) (fun l => g (x l))).symm

theorem strip_coupling (hg : Width g) (hn : 3 ≤ n) :
    Joint (level (fun _ : Fin n => (1:ℝ)) ((n:ℝ)*mean g,(0:ℝ)))
      (fun _ => uniform (volume.prod volume) (strip g)) := by
  have := hg.prob
  have := segment_body.prob volume
  have he : ((law g).prod segmentLaw).map (stretch g (fun _ => (0:ℝ))) =
      uniform (volume.prod volume) (strip g) := by
    apply band_uniform volume volume isCompact_Icc isCompact_Icc hg.cont continuous_const
      (fun x hx => hg.nn hx) (inv_nonneg.mpr hg.area_pos.le)
    simp only [law,Module.finrank_self,pow_one]
  rw [← he]
  obtain ⟨π,hπ,hz,hm⟩ := coupled_heights hg hn
  have hx : ∀ᵐ x ∂π, ∀ i, x i ∈ Ioo (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hm]
    exact law_inside g
  apply section_joint isCompact_Icc isCompact_Icc
    ((law_inside g).mono fun t ht => Ioo_subset_Icc_self ht)
    (segment_body.support volume) segment_weighted hg.cont continuous_const
  refine ⟨π,hπ,?_,hm⟩
  filter_upwards [hz,hx] with x hl hin
  have hpos : 0 < ∑ i, g (x i) := by
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    exact Finset.sum_pos (fun i _ => hg.pos (Ioo_subset_Ico_self (hin i))) Finset.univ_nonempty
  refine ⟨by simpa only [one_smul] using hl.2.1,by simp,
    (∑ i, g (x i))/2,by positivity,?_,?_⟩
  · intro i
    rw [one_mul]
    exact ⟨hg.nn (hl.1 i),by linarith [hl.2.2 i]⟩
  · simp only [one_mul,Nat.cast_ofNat]
    ring

end Wang.Strip
