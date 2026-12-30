import TurnVolume
import Mathlib.Analysis.Convex.Measure

noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter.Fan

variable (F : Fan)

lemma region_convex : Convex ℝ F.region := by
  intro x hx y hy a b ha hb he
  change F.width x ≤ 2 at hx
  change F.width y ≤ 2 at hy
  change F.width _ ≤ 2
  have h : F.width (a • x + b • y) ≤ F.width (a • x) + F.width (b • y) := by
    simp only [width,neg_add]
    linarith [F.add_le (a • x) (b • y),F.add_le (-(a • x)) (-(b • y))]
  rw [F.width_scale ha,F.width_scale hb] at h
  nlinarith

lemma region_closed : IsClosed F.region := isClosed_le F.width_cont continuous_const

lemma origin : (0:Plane) ∈ interior F.region := by
  have hn : F.width 0 < 2 := by simp [width,F.p_zero]
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset ((isOpen_lt F.width_cont continuous_const).mem_nhds hn)
      (fun x hx => (show F.width x < 2 from hx).le))

lemma inside {x : Plane} (hx : x ∈ interior F.region) : F.width x < 2 := by
  have ht : ∀ᶠ t in 𝓝 (1:ℝ), t • x ∈ F.region :=
    (show Continuous (fun t : ℝ => t • x) by fun_prop).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (by simpa using hx))
  have ht' : ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht1,hu⟩ := (ht'.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  change F.width (t • x) ≤ 2 at hu
  rw [F.width_scale (by linarith)] at hu
  nlinarith

def tiesRemoved : Set Plane := ⋂ a ∈ F.forms, ⋂ b ∈ F.forms, {x | a ≠ b → a x ≠ b x}

lemma ties_meas : MeasurableSet F.tiesRemoved := by
  apply F.forms.measurableSet_biInter
  intro a _
  apply F.forms.measurableSet_biInter
  intro b _
  by_cases he : a = b
  · simp [he]
  · have ht : {x | a ≠ b → a x ≠ b x} = {x | a x ≠ b x} := by
      ext x; exact imp_iff_right he
    rw [ht]
    exact (isOpen_ne_fun a.continuous b.continuous).measurableSet

lemma ties_ae : ∀ᵐ x ∂volume, x ∈ F.tiesRemoved := by
  simp only [tiesRemoved,mem_iInter]
  apply (eventually_all_finite F.forms.finite_toSet).mpr
  intro a _
  apply (eventually_all_finite F.forms.finite_toSet).mpr
  intro b _
  by_cases he : a = b
  · simp [he]
  let L := (a-b).toLinearMap
  have hne : L.ker ≠ ⊤ := by
    intro h
    exact he (sub_eq_zero.mp (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp h)))
  have hh : ∀ᵐ x ∂volume, x ∉ L.ker := by
    simp only [ae_iff,not_not]
    exact Measure.addHaar_submodule volume L.ker hne
  exact hh.mono fun x hx _ e => hx (LinearMap.mem_ker.mpr (sub_eq_zero.mpr e))

def domain := F.region ×ˢ Icc (0:ℝ) 2
def good := ((interior F.region ∩ {x | x ≠ 0}) ∩ F.tiesRemoved) ×ˢ Ioo (0:ℝ) 2

lemma domain_meas : MeasurableSet F.domain :=
  F.region_closed.measurableSet.prod measurableSet_Icc

lemma good_meas : MeasurableSet F.good :=
  ((isOpen_interior.measurableSet.inter
    (isOpen_ne_fun continuous_id continuous_const).measurableSet).inter
      F.ties_meas).prod measurableSet_Ioo

lemma good_sub : F.good ⊆ F.domain := fun _ hx =>
  ⟨interior_subset hx.1.1.1,Ioo_subset_Icc_self hx.2⟩

lemma good_ae : ∀ᵐ p ∂volume.restrict F.domain, p ∈ F.good := by
  have hf : ∀ᵐ x ∂volume, x ∉ frontier F.region := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using F.region_convex.addHaar_frontier volume
  have h0 : ∀ᵐ x : Plane ∂volume, x ≠ 0 := by
    simp only [ae_iff,not_not]
    exact measure_singleton (μ := volume) (0:Plane)
  have ha : ∀ᵐ x ∂volume.restrict F.region,
      x ∈ (interior F.region ∩ {x | x ≠ 0}) ∩ F.tiesRemoved := by
    filter_upwards [ae_restrict_mem F.region_closed.measurableSet,ae_restrict_of_ae hf,
      ae_restrict_of_ae h0,ae_restrict_of_ae F.ties_ae] with x hx hy hz ht
    exact ⟨⟨by by_contra hn; exact hy ⟨subset_closure hx,hn⟩,hz⟩,ht⟩
  have hb : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) 2), u ∈ Ioo (0:ℝ) 2 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [domain,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae hb)

lemma regular {p : State} (h : p ∈ F.good) : F.Regular p.1 p.2 := by
  refine ⟨h.1.1.2,?_,F.inside h.1.1.1,h.2.1,h.2.2⟩
  intro a b ha hb
  by_contra hn
  have he := h.1.2
  simp only [tiesRemoved,mem_iInter] at he
  exact he a ha.1 b hb.1 hn (ha.2.symm.trans hb.2)

lemma domain_compact (hK : IsCompact F.region) : IsCompact F.domain := hK.prod isCompact_Icc

end Wang.Perimeter.Fan
