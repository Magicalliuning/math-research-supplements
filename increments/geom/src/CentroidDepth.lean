import Reflection
import SectionVolume

/- A scaling argument for the centred inclusion -(K-c)/d ⊆ K-c.
No regularity of the boundary and no divergence theorem are needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d : ℕ} {K : Set (V d)}

lemma homothetic_law (hk : IsCompact K) {r : ℝ} (hr : 0 ≤ r) (b : V d) :
    ENNReal.ofReal (r^d) • (volume.restrict K).map (fun x => b + r • x) =
      volume.restrict ((fun x => b + r • x) '' K) := by
  let T := fun x : V d => b + r • x
  have ht : Continuous T := by unfold T; fun_prop
  ext S hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply ht.measurable hs,
    Measure.restrict_apply' hk.measurableSet,Measure.restrict_apply' (hk.image ht).measurableSet,
    inter_comm S,← image_inter_preimage,inter_comm K,SimplexCone.scaled_volume _ _ hr]

lemma scaling_lower (hk : IsConvexBody K) {z : V d} (hz : z ∈ K)
    (L : V d →L[ℝ] ℝ) (a : ℝ) (ha : ∀ y ∈ K, a ≤ L y) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    r^d * ((1-r) * L z + r * L (center K) - a) ≤ L (center K) - a := by
  let T (x : V d) := (1-r) • z + r • x
  have hT : Continuous T := by unfold T; fun_prop
  have hsub : T '' K ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact hk.2.1 hz hx (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  let f := fun x => L x - a
  have hf : Continuous f := L.continuous.sub continuous_const
  have hi : IntegrableOn f K := hf.continuousOn.integrableOn_compact hk.1
  have hle := setIntegral_mono_set hi ((ae_restrict_mem hk.1.measurableSet).mono
    (fun x hx => sub_nonneg.mpr (ha x hx))) (Eventually.of_forall fun _ hx => hsub hx)
  have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (body_real_pos hk).le)
  have hnorm : (ENNReal.ofReal (r^d)) • ((uniformOn K).map T) =
      (volume K)⁻¹ • volume.restrict (T '' K) := by
    rw [uniformOn,Measure.map_smul,smul_comm]
    exact congrArg ((volume K)⁻¹ • ·) (homothetic_law hk.1 hr.1 ((1-r) • z))
  have htest : (∫ y, f y ∂(ENNReal.ofReal (r^d) • ((uniformOn K).map T))) ≤
      ∫ y, f y ∂uniformOn K := by
    rw [hnorm,uniformOn,integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul]
    exact hm
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.1 _),smul_eq_mul,
    integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable] at htest
  have := uniformOn_probability hk
  have hL := L.integrable_comp (id_int hk)
  have h1 : (∫ y, f y ∂uniformOn K) = L (center K) - a := by
    unfold f
    rw [integral_sub hL (integrable_const _),L.integral_comp_comm (id_int hk),integral_const,
      probReal_univ,one_smul]
    rfl
  have h2 : (∫ x, f (T x) ∂uniformOn K) = (1-r)*L z + r*L (center K) - a := by
    have hj : Integrable (fun x => (1-r)*L z + r*L x) (uniformOn K) :=
      (integrable_const _).add (hL.const_mul _)
    simp only [T,f,map_add,map_smul,smul_eq_mul]
    rw [integral_sub hj (integrable_const _),integral_add (integrable_const _) (hL.const_mul r),
      integral_const_mul r,L.integral_comp_comm (id_int hk),integral_const,integral_const,
      probReal_univ,one_smul,one_smul]
    rfl
  rwa [h1,h2] at htest

lemma affine_depth (hk : IsConvexBody K) {z : V d} (hz : z ∈ K)
    (L : V d →L[ℝ] ℝ) (a : ℝ) (ha : ∀ y ∈ K, a ≤ L y) :
    L z - L (center K) ≤ (d:ℝ)*(L (center K)-a) := by
  let F := fun r : ℝ => r^d * (L z - L (center K))
  let G := fun r : ℝ => (∑ j ∈ Finset.range d, r^j) * (L (center K) - a)
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hl : ∀ᶠ r in 𝓝[<] (1:ℝ), F r ≤ G r := by
    have h1 : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
    have h0 : ∀ᶠ r in 𝓝 (1:ℝ), 0 < r := isOpen_Ioi.mem_nhds (by simp : (1:ℝ) ∈ Ioi 0)
    filter_upwards [h1,h0.filter_mono nhdsWithin_le_nhds] with r hr hr'
    have ht := scaling_lower hk hz L a ha (r := r) ⟨hr'.le,hr.le⟩
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hr)).mp
    unfold F G
    rw [← mul_assoc (1-r) (∑ j ∈ Finset.range d, r^j),mul_neg_geom_sum]
    linarith
  have he : F 1 ≤ G 1 := le_of_tendsto_of_tendsto
    (hF.continuousWithinAt.tendsto) (hG.continuousWithinAt.tendsto) hl
  simpa [F,G] using he

theorem centroid_reflection (hk : IsConvexBody K) (hd : 0 < d) {z : V d} (hz : z ∈ K) :
    center K + (d:ℝ)⁻¹ • (center K - z) ∈ K := by
  by_contra hout
  obtain ⟨L,a,hl,hu⟩ := geometric_hahn_banach_point_closed hk.2.1 hk.1.isClosed hout
  have h := affine_depth hk hz L a (fun y hy => (hu y hy).le)
  rw [map_add,map_smul,map_sub,smul_eq_mul,← div_eq_inv_mul] at hl
  have hh := (div_lt_iff₀ (show (0:ℝ) < d by positivity)).mp (lt_sub_iff_add_lt'.mpr hl)
  linarith

end Wang
