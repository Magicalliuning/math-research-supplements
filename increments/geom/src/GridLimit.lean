import GridPrices
import CylinderCriterion

/-! Joint realization from the arithmetic tests. Only the winning
words, not any cellwise density functions, need to converge. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal
namespace Wang.Grid

variable {d n : ℕ} {K : Set (Vec d)} {g : Vec d → ℝ}

lemma low_limit (hk : Body K) (hg : Continuous g)
    {z : ℕ → Fin n → Vec d} {x : Fin n → Vec d} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hz : Tendsto (z ∘ φ) atTop (𝓝 x))
    (hl : ∀ m, low hk m (z m) g) :
    ∑ i, g (x i) ≤ (n:ℝ) * ∫ y, g y ∂uniform volume K := by
  have hc : Continuous (fun y : Fin n → Vec d => ∑ i, g (y i)) :=
    continuous_finsetSum _ fun i _ => hg.comp (continuous_apply i)
  have hr := (((quadrature hk hg).const_mul (n:ℝ)).add (slack_zero hk n)).comp hφ
  rw [add_zero] at hr
  have hh : volume.real K * ∑ i, g (x i) ≤ (n:ℝ) * ∫ y in K, g y :=
    le_of_tendsto_of_tendsto (((hc.tendsto x).comp hz).const_mul (volume.real K)) hr
      (Eventually.of_forall fun m => hl (φ m))
  have hv : 0 < volume.real K := ENNReal.toReal_pos (Pointwise.body_positive hk).ne'
    hk.1.measure_lt_top.ne
  rw [uniform,integral_smul_measure,ENNReal.toReal_inv,← measureReal_def,smul_eq_mul,
    mul_left_comm (n:ℝ),le_inv_mul_iff₀ hv]
  exact hh

lemma affine_integral (hk : Body K) (R : ℤ) (j : Fin d) (s : ℤ) :
    (∫ x, affine R j s x ∂uniform volume K) =
      (R:ℝ) + (s:ℝ) * Pointwise.centroid K j := by
  have := hk.prob volume
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hi := L.integrable_comp (Pointwise.integral_id hk)
  change (∫ x, (R:ℝ) + (s:ℝ) * L x ∂uniform volume K) =
    (R:ℝ) + (s:ℝ) * L (Pointwise.centroid K)
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,probReal_univ,
    one_smul,integral_const_mul,Pointwise.centroid_integral hk,
    L.integral_comp_comm (Pointwise.integral_id hk)]

theorem test_tuple (hk : Body K) (h : Check d n) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    ∃ x : Fin n → Vec d, (∀ i, x i ∈ K) ∧ (∑ i, x i) = (n:ℝ) • Pointwise.centroid K ∧
      ∑ i, g (x i) ≤ (n:ℝ) * ∫ y, g y ∂uniform volume K := by
  obtain ⟨R,hs⟩ := low_word hk h hg0
  choose z hz hl he using hs
  have hb : IsCompact (patch K) := hk.1.cthickening
  have hm (m : ℕ) (i : Fin n) : z m i ∈ patch K := by
    obtain ⟨a,ha,hy⟩ := hz m i
    rw [hy]
    exact outer_patch hk m ha
  obtain ⟨x,_,φ,hφ,ht⟩ :=
    (isCompact_pi_infinite (fun _ : Fin n => hb)).isSeqCompact (x := z) hm
  refine ⟨x,fun i => ?_,?_,low_limit hk hg hφ.tendsto_atTop ht hl⟩
  · exact outer_limit hk (fun m => hz (φ m) i) hφ.tendsto_atTop
      (((continuous_apply i).tendsto x).comp ht)
  funext j
  have hs (s : ℤ) (hs : s = 1 ∨ s = -1) :
      (n:ℝ)*R + (s:ℝ)*(∑ i, x i j) ≤
        (n:ℝ)*((R:ℝ) + (s:ℝ)*Pointwise.centroid K j) := by
    have ha := low_limit hk (g := affine R j s) (by unfold affine; fun_prop)
      hφ.tendsto_atTop ht (fun m => he m j s hs)
    rw [affine_integral hk] at ha
    simpa only [affine,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] using ha
  have h₁ := hs 1 (Or.inl rfl)
  have h₂ := hs (-1) (Or.inr rfl)
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  push_cast at h₁ h₂
  linarith only [h₁,h₂]

theorem exact_of_check (h : Check d n) (hn : 2 ≤ n)
    {C : Set (V d)} (hc : IsConvexBody C) : Exact n C := by
  let e : V d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hk := (show Body C from hc).image e
  apply (Layer.cylinder_iff hc hn).mp
  apply (Layer.free_top_iff hc isClosed_empty hn).mp
  apply (Layer.free_iff hc isClosed_empty (by omega)).mpr
  intro f hf hf0 _
  obtain ⟨x,hx,hs,hl⟩ := test_tuple hk h (hf.comp e.symm.continuous) (fun y => hf0 (e.symm y))
  refine ⟨fun i => e.symm (x i),⟨fun i => ?_,?_⟩,?_⟩
  · obtain ⟨y,hy,he⟩ := hx i
    dsimp only
    rw [← he,e.symm_apply_apply]
    exact hy
  · rw [← map_sum,hs,Pointwise.centroid_image hc e,map_smul,e.symm_apply_apply,
      Nat.cast_smul_eq_nsmul]
  rw [← uniform_image (show Body C from hc) volume volume e,
    integral_map e.continuous.measurable.aemeasurable
      (hf.comp e.symm.continuous).aestronglyMeasurable] at hl
  simpa only [Function.comp_apply,e.symm_apply_apply,uniform,uniformOn] using hl

theorem check_iff (d n : ℕ) (hn : 2 ≤ n) :
    Check d n ↔ ∀ C : Set (V d), IsConvexBody C → CompletelyMixable n (uniformOn C) := by
  refine ⟨fun h C hc => (exact_iff C hc n).mp (exact_of_check h hn hc),fun h => ?_⟩
  exact check_of_pointwise ((Pointwise.endpoint_iff d n).mpr h)

theorem integer_reduction : WangProblem ↔ ∀ d ≥ 2, Check d (d+1) := by
  rw [reduction]
  constructor
  · intro h d hd
    apply (check_iff _ _ (by omega)).mpr
    intro K hk
    have he := (residual_iff hk).mp (h d K hd hk)
    rwa [show d-1+2=d+1 by omega] at he
  intro h d K hd hk
  apply (residual_iff hk).mpr
  rw [show d-1+2=d+1 by omega]
  exact (check_iff d (d+1) (by omega)).mp (h d hd) K hk

end Wang.Grid
