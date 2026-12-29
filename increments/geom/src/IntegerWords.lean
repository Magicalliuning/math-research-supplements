import GridCells

/-! The finite test uses only midpoint witnesses, integer coordinates,
integer prices and sums. Its winning word must pass every coordinate
bound simultaneously. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Grid

variable {d n : ℕ} {A : Finset (Site d)} {r : ℤ}

/-- The price table is only read on the finite set near A. -/
def Check (d n : ℕ) : Prop :=
  ∀ A : Finset (Site d), A.Nonempty → Rounded A →
  ∀ r : ℤ, (∀ a ∈ near A, ∀ j, |a j| ≤ r) →
  ∀ f : Site d → ℤ, (∀ a ∈ near A, 0 ≤ f a) →
    ∃ b : Fin n → Site d, (∀ i, b i ∈ near A) ∧
      (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
        (A.card:ℤ) * ∑ i, (r + s * b i j) ≤
          n * ∑ a ∈ near A, (r + s * a j + 1)) ∧
      (A.card:ℤ) * ∑ i, f (b i) ≤ n * ∑ a ∈ near A, f a

lemma cells_int (A : Finset (Site d)) (f : Site d → ℝ) :
    IntegrableOn (fun x => f (index x)) (unionCells A) := by
  have hb : ∀ᵐ x ∂volume.restrict (unionCells A),
      ‖f (index x)‖ ≤ ∑ a ∈ A, ‖f a‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (cells_meas A)] with x hx
    exact Finset.single_le_sum (f := fun a => ‖f a‖) (fun a _ => norm_nonneg _) (cell_mem.mp hx)
  have : IsFiniteMeasure (volume.restrict (unionCells A)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (cells_finite _)⟩
  exact Integrable.of_bound ((measurable_of_countable f).comp index_meas).aestronglyMeasurable _ hb

lemma uniform_cells (ha : A.Nonempty) (h : Rounded A) (f : Site d → ℝ) :
    Integrable (fun x => f (index x)) (uniform volume (hull A)) :=
  ((cells_int _ f).mono_set (hull_near ha h)).smul_measure
    (ENNReal.inv_ne_top.mpr (Pointwise.body_positive (hull_body ha)).ne')

lemma upper_sum (ha : A.Nonempty) (h : Rounded A) (f : Site d → ℝ)
    (hf : ∀ a ∈ near A, 0 ≤ f a) :
    A.card * (∫ x, f (index x) ∂uniform volume (hull A)) ≤ ∑ a ∈ near A, f a := by
  have he : 0 ≤ᵐ[volume.restrict (unionCells (near A))] fun x => f (index x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (cells_meas (near A))] with x hx
    exact hf _ (cell_mem.mp hx)
  have hl := setIntegral_mono_set (cells_int _ f) he (Eventually.of_forall (hull_near ha h))
  rw [cell_sum] at hl
  have hh : 0 ≤ ∫ x in hull A, f (index x) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (hull_compact A).measurableSet] with x hx
    exact hf _ (cell_mem.mp (hull_near ha h hx))
  have hv : 0 < volume.real (hull A) :=
    (show 0 < (A.card:ℝ) by exact_mod_cast Finset.card_pos.mpr ha).trans_le (hull_volumes ha h).1
  rw [uniform,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← measureReal_def,← mul_assoc]
  apply le_trans _ hl
  exact mul_le_of_le_one_left hh (by
    rw [← div_eq_mul_inv,div_le_one hv]; exact (hull_volumes ha h).1)

lemma coord_floor (x : Vec d) (j : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (s:ℝ) * (index x j:ℝ) ≤ (s:ℝ) * x j + (1-s)/2 ∧
    (s:ℝ) * x j ≤ (s:ℝ) * (index x j:ℝ) + (1+s)/2 := by
  unfold index
  rcases hs with rfl|rfl <;> push_cast <;> constructor <;>
    linarith [Int.floor_le (x j),Int.lt_floor_add_one (x j)]

lemma coordinate_bound (ha : A.Nonempty) (h : Rounded A)
    (hr : ∀ a ∈ near A, ∀ j, |a j| ≤ r) {X : Fin n → Vec d}
    (hx : ∑ i, X i = (n:ℝ) • Pointwise.centroid (hull A))
    (j : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (A.card:ℤ) * ∑ i, (r + s * index (X i) j) ≤ n * ∑ a ∈ near A, (r + s * a j + 1) := by
  let μ := uniform volume (hull A)
  have : IsProbabilityMeasure μ := (hull_body ha).prob volume
  let f : Site d → ℝ := fun a => (r:ℝ) + s * (a j:ℝ) + 1
  have hf : ∀ a ∈ near A, 0 ≤ f a := by
    intro a ha'
    have hb : |(a j:ℝ)| ≤ (r:ℝ) := by exact_mod_cast hr a ha' j
    unfold f
    rcases hs with rfl|rfl <;> push_cast <;> linarith [abs_le.mp hb]
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hi : Integrable (fun x => L x) μ :=
    L.integrable_comp (Pointwise.integral_id (hull_body ha))
  have hg : (∫ x, (r:ℝ) + s * L x + (1-(s:ℝ))/2 ∂μ) ≤ ∫ x, f (index x) ∂μ := by
    apply integral_mono ((integrable_const _ |>.add (hi.const_mul _)).add (integrable_const _))
      (uniform_cells ha h f)
    intro x
    change (r:ℝ) + s * x j + (1-(s:ℝ))/2 ≤ (r:ℝ) + s * (index x j:ℝ) + 1
    linarith [(coord_floor x j s hs).2]
  rw [integral_add (f := fun x => (r:ℝ) + s * L x)
      ((integrable_const _).add (hi.const_mul _)) (integrable_const _),
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const,
    integral_const,probReal_univ,one_smul,one_smul] at hg
  have he : (∑ i, X i j) = (n:ℝ) * ∫ x, L x ∂μ := by
    change (∑ i, L (X i)) = _
    rw [← map_sum,hx,Pointwise.centroid_integral (hull_body ha),map_smul,smul_eq_mul]
    rw [L.integral_comp_comm (Pointwise.integral_id (hull_body ha))]
  have hp : (∑ i, ((r:ℝ) + (s:ℝ) * (index (X i) j:ℝ))) ≤
      (n:ℝ) * ∫ x, f (index x) ∂μ := by
    calc
      _ ≤ ∑ i, ((r:ℝ) + s * X i j + (1-(s:ℝ))/2) := Finset.sum_le_sum fun i _ => by
        linarith [(coord_floor (X i) j s hs).1]
      _ = (n:ℝ) * ((r:ℝ) + s * (∫ x, L x ∂μ) + (1-(s:ℝ))/2) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,he]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)
  have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) A.card)
  rw [mul_left_comm (A.card:ℝ) (n:ℝ)] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (upper_sum ha h f hf) (Nat.cast_nonneg n))
  unfold f at hu
  exact_mod_cast hu

theorem check_of_pointwise (hall : Pointwise.AllPointwise d n) : Check d n := by
  intro A ha h r hr f hf
  have hk := hull_body ha
  obtain ⟨Ω,m,P,X,hP,hx,hs⟩ := hall _ hk.1 hk.2.1 (Pointwise.body_positive hk)
  let g : Site d → ℝ := fun a => (f a:ℝ)
  let G : Vec d → ℝ := fun x => g (index x)
  have hm : Measurable G := (measurable_of_countable g).comp index_meas
  have hi (i : Fin n) : Integrable (fun w => G (X i w)) P := by
    have ht : Integrable G (P.map (X i)) := by
      rw [(hx i).2.2]
      exact uniform_cells ha h g
    exact ht.comp_measurable (hx i).1
  have he (i : Fin n) : (∫ w, G (X i w) ∂P) = ∫ x, G x ∂uniform volume (hull A) := by
    rw [← integral_map (hx i).1.aemeasurable hm.aestronglyMeasurable,(hx i).2.2]
    rfl
  obtain ⟨w,_,hl⟩ := sample_le (μ := P) (Eventually.of_forall fun _ => trivial)
    (integrable_finsetSum (s := Finset.univ) (f := fun i w => G (X i w)) (fun i _ => hi i))
  rw [integral_finsetSum _ (fun i _ => hi i)] at hl
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  refine ⟨fun i => index (X i w),fun i =>
    cell_mem.mp (hull_near ha h ((hx i).2.1 w)),coordinate_bound ha h hr (hs w),?_⟩
  have hu := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A.card)
  rw [mul_left_comm (A.card:ℝ) (n:ℝ)] at hu
  have hn : ∀ a ∈ near A, 0 ≤ g a := fun a h => by
    change 0 ≤ (f a:ℝ)
    exact_mod_cast hf a h
  have hb := hu.trans (mul_le_mul_of_nonneg_left (upper_sum ha h g hn) (Nat.cast_nonneg n))
  unfold G g at hb
  exact_mod_cast hb

end Wang.Grid
