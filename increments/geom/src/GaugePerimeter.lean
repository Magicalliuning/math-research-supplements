import PerimeterLimit
import RadialBoundary
import Mathlib.Analysis.Convex.Gauge

/-! Removing the polygon hypothesis. The body defining the gauge
need not be symmetric. In the symmetric case the marginal body is
the original body and the fixed radial budget is attained. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter

variable {K : Set Plane}

lemma gauge_boundary (hk : Body K) (h0 : K ∈ 𝓝 (0:Plane)) {x : Plane} (hx : x ≠ 0) :
    (gauge K x)⁻¹ • x ∈ frontier K := by
  have hp := (gauge_pos (absorbent_nhds_zero h0)
    (hk.1.isVonNBounded ℝ)).mpr hx
  rw [← gauge_eq_one_iff_mem_frontier hk.2.1 h0,gauge_smul_of_nonneg (inv_pos.mpr hp).le,
    smul_eq_mul,inv_mul_cancel₀ hp.ne']

lemma support_gauge (hk : Body K) (h0 : K ∈ 𝓝 (0:Plane)) :
    Support (gauge K) := by
  have hp {x : Plane} (hx : x ≠ 0) : 0 < gauge K x :=
    (gauge_pos (absorbent_nhds_zero h0) (hk.1.isVonNBounded ℝ)).mpr hx
  refine ⟨continuous_gauge hk.2.1 h0,fun ht x => gauge_smul_of_nonneg ht x,?_,
    fun _ hx => add_pos_of_pos_of_nonneg (hp hx) (gauge_nonneg _)⟩
  intro x
  by_cases hx : x = 0
  · exact ⟨0,fun _ => gauge_nonneg _,by rw [hx,gauge_zero]; rfl⟩
  let z := (gauge K x)⁻¹ • x
  have hz := gauge_boundary hk h0 hx
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hk.2.1.interior isOpen_interior hz.2
  have hl : 0 < L z := by simpa only [map_zero] using hL 0 (mem_interior_iff_mem_nhds.mpr h0)
  have hle : closure K ⊆ {y | L y ≤ L z} := by
    rw [← hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2]
    exact closure_minimal (fun _ hy => (hL _ hy).le)
      (isClosed_le L.continuous continuous_const)
  refine ⟨(L z)⁻¹ • L,fun y => ?_,?_⟩
  · by_cases hy : y = 0
    · rw [hy,gauge_zero,map_zero]
    have he : L ((gauge K y)⁻¹ • y) ≤ L z := hle (gauge_boundary hk h0 hy).1
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,div_le_iff₀ (hp hy)] at he
    rw [smul_apply,smul_eq_mul,← div_eq_inv_mul,div_le_iff₀ hl,mul_comm]
    exact he
  · have he : (L z) * gauge K x = L x := by
      unfold z
      rw [map_smul,smul_eq_mul,mul_comm,← mul_assoc,mul_inv_cancel₀ (hp hx).ne',one_mul]
    rw [smul_apply,smul_eq_mul,← div_eq_inv_mul,eq_div_iff hl.ne',mul_comm]
    exact he

/-- Three uniform points on the symmetrized gauge body, with zero
vector sum and simultaneous gauge perimeter two. -/
theorem gauge_perimeter (hk : Body K) (h0 : K ∈ 𝓝 (0:Plane)) :
    Body (unit (gauge K)) ∧
    Joint (Balanced (gauge K)) (fun _ => uniform volume (unit (gauge K))) :=
  ⟨(support_gauge hk h0).body,(support_gauge hk h0).perimeter⟩

lemma centered (hk : Body K) (hs : ∀ x ∈ K, -x ∈ K) : K ∈ 𝓝 (0:Plane) := by
  obtain ⟨x,hx⟩ := hk.2.2
  have h := hk.2.1.combo_interior_self_mem_interior hx (hs x (interior_subset hx))
    (a := (1:ℝ)/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_neg,add_neg_cancel] at h
  exact mem_interior_iff_mem_nhds.mp h

lemma centered_eq (hk : Body K) (hs : ∀ x ∈ K, -x ∈ K) :
    unit (gauge K) = K := by
  ext x
  change gauge K x + gauge K (-x) ≤ 2 ↔ x ∈ K
  have he := gauge_le_one_iff_mem_closure (x := x) hk.2.1 (centered hk hs)
  rw [hk.1.isClosed.closure_eq] at he
  rw [gauge_neg hs,← he]
  constructor <;> intro h <;> linarith

theorem constant_perimeter (hk : Body K) (hs : ∀ x ∈ K, -x ∈ K) :
    Joint (Balanced (gauge K)) (fun _ => uniform volume K) := by
  have h := (gauge_perimeter hk (centered hk hs)).2
  rwa [centered_eq hk hs] at h

theorem symmetric_fits (hk : Body K) (hs : ∀ x ∈ K, -x ∈ K) : Radial.RadialTriple K 0 := by
  obtain ⟨π,hπ,hb,hm⟩ := constant_perimeter hk hs
  refine ⟨π,hπ,hm,?_⟩
  have ha (i : Fin 3) : ∀ᵐ x ∂π, x i ∈ K := by
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hm]
    exact hk.support volume
  have h0 := centered hk hs
  filter_upwards [hb,ae_all_iff.mpr ha] with x hx hy
  refine ⟨hx.1,fun i => gauge K (x i),fun i => ?_,hx.2.le⟩
  refine ⟨⟨gauge_nonneg _,gauge_le_one_of_mem (hy i)⟩,?_⟩
  by_cases he : x i = 0
  · exact ⟨0,mem_of_mem_nhds h0,by rw [he,smul_zero]⟩
  have he' := (gauge_boundary hk h0 he).1
  rw [hk.1.isClosed.closure_eq] at he'
  have hp := (gauge_pos (absorbent_nhds_zero h0) (hk.1.isVonNBounded ℝ)).mpr he
  exact ⟨_,he',(smul_inv_smul₀ hp.ne' _).symm⟩

/-- The radial constraint in a constant-sum triple is now completely
classified, including the symmetric branch. -/
theorem radial_classification (hk : Body K) (h0 : (0:Plane) ∈ K) (b : Plane) :
    Radial.RadialTriple K b ↔
      (b = 0 ∧ ∀ x ∈ K, -x ∈ K) ∨
      ∃ e : Plane ≃L[ℝ] Plane, e '' K = Radial.base 2 ∧ e b = 1 := by
  refine ⟨fun h => h.alternatives hk h0,?_⟩
  rintro (⟨rfl,hs⟩|⟨e,he,hb⟩)
  · exact symmetric_fits hk hs
  · have hm : Radial.RadialTriple (e '' K) (e b) := by
      rw [he,hb]; exact Radial.base_triple
    have ht := hm.image (hk.image e) e.symm
    simpa only [image_image,e.symm_apply_apply,image_id'] using ht

end Wang.Perimeter
