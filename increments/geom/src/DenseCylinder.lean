import CylinderCriterion
import CentroidDepth

/-! The additive test as a Lebesgue volume inequality. It also yields
a quantitative cylinder of sums above a homothetic copy of K. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Layer

variable {d n k : ℕ} {K A : Set (V d)} {B : Set (V d × ℝ)}

lemma mass_volume (hk : IsCompact K) (hs : B ⊆ K ×ˢ interval) :
    mass K B = volume.real B / volume.real K := by
  rw [mass,uniformOn,unitLaw,Measure.prod_smul_left,Measure.prod_restrict,
    measureReal_def,Measure.smul_apply,smul_eq_mul,← Measure.volume_eq_prod,
    Measure.restrict_apply' (hk.measurableSet.prod (show MeasurableSet interval from measurableSet_Icc)),inter_eq_self_of_subset_left hs,
    ENNReal.toReal_mul,ENNReal.toReal_inv,← measureReal_def,← measureReal_def,div_eq_inv_mul]

lemma threshold_volume (hk : IsConvexBody K) (hn : 0 < n) (hs : B ⊆ K ×ˢ interval) :
    1-1/(n:ℝ) < mass K B ↔ ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mass_volume hk.1 hs,lt_div_iff₀ (body_real_pos hk)]
  have he : (1 - 1/(n:ℝ))*volume.real K = ((n:ℝ)-1)*volume.real K / n := by
    field_simp
  rw [he,div_lt_iff₀ hp,mul_comm (volume.real B)]

/-- One prescribed point in a sumset in dimension d+1. -/
def Hit (n : ℕ) (K A : Set (V d)) :=
  ∀ B : Set (V d × ℝ), IsCompact B →
    ((K ∩ A) ×ˢ interval) ⊆ B → B ⊆ (K ×ˢ interval) →
    ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B →
    ∃ p : Fin n → V d × ℝ, (∀ i, p i ∈ B) ∧
      ∑ i, p i = (n • (∫ x, x ∂uniformOn K),(n:ℝ)-1)

lemma hit_top (hk : IsConvexBody K) (hn : 0 < n) : Hit n K A ↔ TopPoint n K A := by
  exact ⟨fun h B hb hf hm => h B hb hf.1 hf.2 ((threshold_volume hk hn hf.2).mp hm),
    fun h B hb ha hs hm => h B hb ⟨ha,hs⟩ ((threshold_volume hk hn hs).mpr hm)⟩

theorem hit_free (hk : IsConvexBody K) (ha : IsClosed A) (hn : 2 ≤ n) :
    Hit n K A ↔ Free n K A := (hit_top hk (by omega)).trans (free_top_iff hk ha hn).symm

theorem hit_exact (hk : IsConvexBody K) (hn : 2 ≤ n) :
    Hit n K ∅ ↔ Exact n K := (hit_top hk (by omega)).trans (cylinder_iff hk hn)

theorem additive_reduction : WangProblem ↔
    ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → Hit (d+1) K ∅ := by
  rw [cylinder_reduction]
  exact ⟨fun h d K hd hk => (hit_top hk (by omega)).mpr (h d K hd hk),
    fun h d K hd hk => (hit_top hk (by omega)).mp (h d K hd hk)⟩

theorem additive_contacts : WangProblem ↔
    ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K →
      ∀ A, InteriorSimplex K A → SmallCover (d-1) K A → Hit (d+1) K A := by
  rw [cover_reduction]
  constructor
  · intro h d K hd hk A ha hc
    rw [hit_free hk A.finite_toSet.isClosed (by omega),show d+1 = d-1+2 by omega]
    exact h d K hd hk A ha hc
  intro h d K hd hk A ha hc
  have he := (hit_free hk A.finite_toSet.isClosed (by omega : 2 ≤ d+1)).mp (h d K hd hk A ha hc)
  rw [show d+1 = d-1+2 by omega] at he
  exact he

variable {r : ℝ} {y : V d}

def shrink (y : V d) (r : ℝ) (x : V d) := (1-r) • y + r • x

lemma shrink_cont (y : V d) (r : ℝ) : Continuous (shrink y r) := by unfold shrink; fun_prop

lemma shift_bound (hk : IsConvexBody K) (hy : y ∈ K) (hr : r ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (r^d) • (uniformOn K).map (shrink y r) ≤ uniformOn K := by
  have hsub : shrink y r '' K ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact hk.2.1 hy hx (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  have he : ENNReal.ofReal (r^d) • (volume.restrict K).map (shrink y r) =
      volume.restrict (shrink y r '' K) := homothetic_law hk.1 hr.1 _
  rw [uniformOn,Measure.map_smul,smul_comm,he]
  intro S
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right ((Measure.restrict_mono (μ := volume) hsub le_rfl) S) _

lemma shifted_average (hk : IsConvexBody K) (hy : y ∈ K)
    (hr : r ∈ Ioc (0:ℝ) 1) (hb : MeasurableSet B) :
    (∫ x, deficit B (shrink y r x) ∂uniformOn K) ≤ (1 - mass K B) / r^d := by
  have := uniformOn_probability hk
  have hh := integral_mono_measure (shift_bound hk hy (Ioc_subset_Icc_self hr))
    (Eventually.of_forall (fun x => (deficit_bounds B x).1)) (deficit_int hb)
  have hp := pow_pos hr.1 d
  rw [integral_smul_measure,ENNReal.toReal_ofReal hp.le,smul_eq_mul,integral_map
    (shrink_cont y r).measurable.aemeasurable (deficit_meas hb).aestronglyMeasurable,
    deficit_avg hk hb,mul_comm] at hh
  exact (le_div_iff₀ hp).mpr hh

theorem tube (hk : IsConvexBody K) (h : Exact (k+2) K)
    (hy : y ∈ K) (hr : r ∈ Ioc (0:ℝ) 1) (hb : MeasurableSet B)
    (hh : ((k+2:ℕ):ℝ)*(1-mass K B) < r^d) (t : ℝ)
    (ht : ((k+2:ℕ):ℝ)*((1-mass K B)/r^d) < t)
    (hu : t < ((k+2:ℕ):ℝ)-((k+2:ℕ):ℝ)*((1-mass K B)/r^d)) :
    HasSum (k+2) B ((k+2) • shrink y r (center K)) t := by
  obtain ⟨π,hπ,hm,hs⟩ := h
  have := uniformOn_probability hk
  have hi : Integrable (fun x => deficit B (shrink y r x)) (uniformOn K) := by
    have := Measure.isProbabilityMeasure_map (μ := uniformOn K)
      (shrink_cont y r).measurable.aemeasurable
    exact (deficit_int (μ := (uniformOn K).map (shrink y r)) hb).comp_measurable
      (shrink_cont y r).measurable
  have hx : ∀ᵐ x ∂π, x ∈ {p | ∑ i, p i = (k+2) • center K} := hs
  obtain ⟨x,hx',hl⟩ := observe hx hm hi
  have he := hl.trans (mul_le_mul_of_nonneg_left (shifted_average hk hy hr hb)
    (Nat.cast_nonneg _))
  have ht' : ((k+2:ℕ):ℝ) * ((1-mass K B)/r^d) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (pow_pos hr.1 d),one_mul]
    exact hh
  have hs' : ∑ i, shrink y r (x i) = (k+2) • shrink y r (center K) := by
    change ∑ i, x i = (k+2) • center K at hx'
    unfold shrink
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ← Finset.smul_sum,hx',smul_add,smul_comm r]
  exact sums_over (x := fun i => shrink y r (x i)) hb hs' (he.trans_lt ht') t
    (he.trans_lt ht) (hu.trans_le (sub_le_sub_left he _))

end Wang.Layer
