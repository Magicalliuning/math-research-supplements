import SpareRows
import Closure

/-! First moments of bounded convex sets. This form uses unnormalized
integrals and permits relatively open caps. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Radial

variable {d : ℕ} {A K : Set (Vec d)}

lemma volume_scale (A : Set (Vec d)) (z : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (r^d) • (volume.restrict A).map (fun x => z + r • x) =
      volume.restrict ((fun x => z + r • x) '' A) := by
  have hc : Continuous (fun x : Vec d => z + r • x) := by fun_prop
  ext S hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hc.measurable hs,
    Measure.restrict_apply (hc.measurable hs),Measure.restrict_apply hs,inter_comm S,
    ← image_inter_preimage,inter_comm A,slice_volume volume _ _ hr,
    Module.finrank_pi,Fintype.card_fin]

lemma affine_cap_moment (hk : IsCompact K) (hA : A ⊆ K)
    (hv : Convex ℝ A) (ha : MeasurableSet A) {z : Vec d} (hz : z ∈ A)
    {f : Vec d → ℝ} (hf : Continuous f) (hn : ∀ x ∈ A, 0 ≤ f x)
    (hl : ∀ (r : ℝ) (x : Vec d), f ((1-r) • z + r • x) = (1-r)*f z + r*f x) :
    f z * volume.real A ≤ ((d:ℝ)+1) * ∫ x in A, f x := by
  have hi : IntegrableOn f A :=
    (hf.continuousOn.integrableOn_compact hk).mono_set hA
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hA) hk.measure_lt_top⟩
  let F (r : ℝ) := r^d * (f z * volume.real A)
  let G (r : ℝ) := (∑ j ∈ Finset.range (d+1), r^j) * (∫ x in A, f x)
  have hs : ∀ᶠ r in 𝓝[<] (1:ℝ), F r ≤ G r := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    let T (x : Vec d) := (1-r) • z + r • x
    have ht : Continuous T := by unfold T; fun_prop
    have hsub : T '' A ⊆ A := by
      rintro _ ⟨x,hx,rfl⟩
      exact hv hz hx (sub_nonneg.mpr hr.2.le) hr.1.le (sub_add_cancel _ _)
    have hle : (∫ x in T '' A, f x) ≤ ∫ x in A, f x :=
      setIntegral_mono_set hi ((ae_restrict_mem ha).mono fun _ hx => hn _ hx)
        (Eventually.of_forall fun _ hx => hsub hx)
    unfold T at hle
    rw [← volume_scale _ _ hr.1.le,integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg hr.1.le _),smul_eq_mul,
      integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable] at hle
    simp only [T,hl] at hle
    rw [integral_add (integrable_const _) (Integrable.const_mul hi r),
      setIntegral_const,smul_eq_mul,integral_const_mul] at hle
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hr.2)).mp
    unfold F G
    rw [← mul_assoc (1-r) (∑ j ∈ Finset.range (d+1), r^j),mul_neg_geom_sum,pow_succ]
    linarith
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have he : F 1 ≤ G 1 := le_of_tendsto_of_tendsto
    hF.continuousWithinAt.tendsto hG.continuousWithinAt.tendsto hs
  simpa [F,G] using he

lemma base_moment (d : ℕ) :
    (d:ℝ)*volume.real (base d) ≤ ((d:ℝ)+1) * ∫ x in base d, total d x := by
  have h (j : Fin d) : volume.real (base d) ≤
      ((d:ℝ)+1) * ∫ x in base d, x j := by
    have he := affine_cap_moment (base_compact d) Subset.rfl (base_convex d)
      (base_compact d).measurableSet (base_unit j) (continuous_apply j)
      (fun _ hx => hx.1 j) (fun _ _ => rfl)
    simpa using he
  simp only [total_apply]
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_apply i).continuousOn.integrableOn_compact (base_compact d)),Finset.mul_sum]
  simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

lemma cap_identity (h : Orthant K) :
    K \ base d = K ∩ {x | 1 < total d x} := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    refine ⟨hx,?_⟩
    change 1 < total d x
    exact lt_of_not_ge fun hh => hx' ⟨h.positive x hx,by rwa [total_apply] at hh⟩
  · rintro ⟨hx,hx'⟩
    exact ⟨hx,fun he => (show 1 < total d x from hx').not_ge (by rw [total_apply]; exact he.2)⟩

lemma cap_moment (h : Orthant K) {v : Vec d} (hv : v ∈ K) (ht : 1 < total d v) :
    (total d v - 1) * volume.real (K \ base d) ≤
      ((d:ℝ)+1) * ((∫ x in K \ base d, total d x) - volume.real (K \ base d)) := by
  have hc := (total d).continuous_of_finiteDimensional
  have hm := h.compact.measurableSet.diff (base_compact d).measurableSet
  have hsub : K \ base d ⊆ K := sdiff_subset
  have hcv : Convex ℝ (K \ base d) := by
    rw [cap_identity h]
    apply h.convex.inter
    intro x hx y hy a b ha hb hab
    change 1 < total d x at hx
    change 1 < total d y at hy
    change 1 < total d _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rcases ha.eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_add,show b = 1 by linarith,one_mul]
      exact hy
    · nlinarith
  have hv' : v ∈ K \ base d := by rw [cap_identity h]; exact ⟨hv,ht⟩
  have hn (x) (hx : x ∈ K \ base d) : 0 ≤ total d x - 1 := by
    rw [cap_identity h] at hx
    exact sub_nonneg.mpr (show 1 < total d x from hx.2).le
  have hh := affine_cap_moment (f := fun x => total d x - 1) h.compact hsub hcv hm hv'
    (hc.sub (continuous_const (y := (1:ℝ)))) hn (fun r x => by
      simp only [map_add,map_smul,smul_eq_mul]; ring)
  have hi : IntegrableOn (total d) (K \ base d) :=
    (hc.continuousOn.integrableOn_compact h.compact).mono_set hsub
  have : IsFiniteMeasure (volume.restrict (K \ base d)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) h.compact.measure_lt_top⟩
  rwa [integral_sub hi (integrable_const _),setIntegral_const,smul_eq_mul,mul_one] at hh

end Wang.Radial
