import RectangleGeometry

noncomputable section
open MeasureTheory Set
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

lemma support_subset {d : ℕ} {K C : Set (V d)} (hk : IsConvexBody K) (hc : IsClosed C)
    (h : ∀ᵐ x ∂uniformOn K, x ∈ C) : K ⊆ C := by
  rw [ae_iff,uniformOn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hk.1.measurableSet]
    at h
  have hv := (mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr hk.1.measure_lt_top.ne)
  have hi : interior K ⊆ C := by
    intro x hx
    by_contra hn
    have hp := (isOpen_interior.inter hc.isOpen_compl).measure_pos volume
      (show (interior K ∩ Cᶜ).Nonempty from ⟨x,hx,hn⟩)
    exact (hp.trans_le (measure_mono (show interior K ∩ Cᶜ ⊆ {x | x ∉ C} ∩ K from
      fun _ hz => ⟨hz.2,interior_subset hz.1⟩))).ne hv.symm
  have he := closure_minimal hi hc
  rwa [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2,
    hk.1.isClosed.closure_eq] at he

theorem not_two {d : ℕ} {K : Set (V d)} (hk : IsConvexBody K) (hn : Asymmetric K) :
    ¬ CompletelyMixable 2 (uniformOn K) := by
  rintro ⟨π,hπ,hm,s,hs⟩
  have ha : ∀ᵐ x ∂π, x 1 ∈ K := by
    apply ae_of_ae_map (measurable_pi_apply (1 : Fin 2)).aemeasurable
    rw [hm]
    exact uniformOn_ae hk.1
  let C := (fun x => s - x) ⁻¹' K
  have hc : IsClosed C := hk.1.isClosed.preimage (continuous_const.sub continuous_id)
  have hC : ∀ᵐ x ∂uniformOn K, x ∈ C := by
    rw [← hm 0,ae_map_iff (μ := π) (f := fun x => x 0) (p := fun x => x ∈ C) (measurable_pi_apply (0 : Fin 2)).aemeasurable hc.measurableSet]
    filter_upwards [ha,hs] with x hx he
    change s-x 0 ∈ K
    rw [Fin.sum_univ_two] at he
    rwa [← he,add_sub_cancel_left]
  refine hn ((2:ℝ)⁻¹ • s) fun x hx => ?_
  rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  exact support_subset hk hc hC hx

lemma exact_of_weighted {k n d : ℕ} {K : Set (V d)} (hk : IsConvexBody K)
    {c : V d} (h : Weighted (uniformOn K) k c) (hp : 0 < k) (hn : k ≤ n) :
    Exact n K := by
  apply (exact_iff K hk n).mpr
  obtain ⟨π,hπ,hs,hm⟩ := h.weaken hp hn (fun _ : Fin n => 1) 1 one_pos
    (fun _ => ⟨zero_le_one,le_rfl⟩) (by simp)
  refine ⟨π,hπ,hm, (∑ _i : Fin n, (1:ℝ)) • c,?_⟩
  filter_upwards [hs] with x hx
  simpa only [level,mem_ofPred_eq,one_smul] using hx

def rectCoordinates : RectSpace ≃L[ℝ] V 3 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [RectSpace,Module.finrank_prod,Module.finrank_self,V,finrank_euclideanSpace_fin])

/-- The exact threshold is three, even though the ambient dimension is three. -/
theorem Widths.sharp {r s : ℝ → ℝ} (h : Widths r s) (e : RectSpace ≃L[ℝ] V 3) :
    let K := e '' rectangles r s
    IsConvexBody K ∧ Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K) ∧
      ∀ n : ℕ, 3 ≤ n → Exact n K := by
  have hk := h.body.image e
  have hn := h.asymmetric.image e
  refine ⟨hk,hn,not_two hk hn,?_⟩
  have hv : rectVolume.IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume.prod volume) volume
  have hw : Weighted (uniformOn (e '' rectangles r s)) 3 (e ((1/3,0),0)) := by
    change Weighted (uniform volume _) _ _
    rw [← uniform_image h.body rectVolume volume e]
    exact Weighted.linear (rectangles_weighted h.cr h.cs h.br h.bs h.area)
      e.toContinuousLinearMap
  exact fun _ hn => exact_of_weighted hk hw (by decide) hn

end Wang
