import IntegerWords
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Finite midpoint sets from dilates. The sets of outer cells shrink
to the given compact set without any assumption on its boundary. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open scoped ENNReal Pointwise
namespace Wang.Grid

variable {d : ℕ} {K : Set (Vec d)} {A : Finset (Site d)}

def scale (m : ℕ) : ℝ := (m:ℝ)+1

lemma scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity
lemma scale_one (m : ℕ) : 1 ≤ scale m := by unfold scale; simp
lemma inv_zero : Tendsto (fun m => (scale m)⁻¹) atTop (𝓝 0) := by
  have hh : Tendsto (fun m : ℕ => (1:ℝ) / ((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [scale,one_div] using hh

def pos (m : ℕ) (a : Site d) := (scale m)⁻¹ • cast a
def cell (m : ℕ) (x : Vec d) : Site d := index (scale m • x)
def region (m : ℕ) (A : Finset (Site d)) := {x : Vec d | cell m x ∈ A}
def weight (d m : ℕ) := ((scale m) ^ d)⁻¹

lemma weight_pos (d m : ℕ) : 0 < weight d m := inv_pos.mpr (pow_pos (scale_pos m) d)

lemma cell_meas (m : ℕ) : Measurable (cell (d := d) m) :=
  index_meas.comp (f := fun x : Vec d => scale m • x) (by fun_prop)

lemma region_meas (m : ℕ) (A : Finset (Site d)) : MeasurableSet (region m A) :=
  (cell_meas m) (A.finite_toSet.measurableSet)

lemma scale_region (m : ℕ) (A : Finset (Site d)) :
    scale m • region m A = unionCells A := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ (scale_pos m).ne',cell_mem]
  change index (scale m • ((scale m)⁻¹ • x)) ∈ A ↔ _
  rw [smul_inv_smul₀ (scale_pos m).ne']

lemma region_sum (m : ℕ) (A : Finset (Site d)) (f : Site d → ℝ) :
    (∫ x in region m A, f (cell m x)) = weight d m * ∑ a ∈ A, f a := by
  have he := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (index x))
    (region m A) (scale_pos m)
  rw [scale_region,cell_sum,Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at he
  exact he

lemma region_real (m : ℕ) (A : Finset (Site d)) :
    volume.real (region m A) = weight d m * A.card := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Finset.sum_const, nsmul_eq_mul]
    using region_sum m A (fun _ => 1)

lemma pos_cell (m : ℕ) (x : Vec d) : dist (pos m (cell m x)) x ≤ (scale m)⁻¹ := by
  have h := mul_le_mul_of_nonneg_left (index_error (scale m • x)) (inv_pos.mpr (scale_pos m)).le
  rw [mul_one,← Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le,
    ← dist_smul₀,inv_smul_smul₀ (scale_pos m).ne',Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le] at h
  exact h

lemma pos_limit (x : Vec d) : Tendsto (fun m => pos m (cell m x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => pos_cell m x) inv_zero

lemma finite_indices {C : Set (Vec d)} (hc : IsCompact C) : (index '' C).Finite := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall 0
  apply (Set.Finite.pi (fun _ : Fin d => finite_Icc ⌊-r⌋ ⌊r⌋)).subset
  rintro _ ⟨x,hx,rfl⟩ i _
  have hh := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp (hr hx))
  rw [Real.norm_eq_abs,abs_le] at hh
  exact ⟨Int.floor_mono hh.1,Int.floor_mono hh.2⟩

def sites (hk : Body K) (m : ℕ) : Finset (Site d) :=
  (finite_indices (hk.1.image (f := fun x : Vec d => scale m • x) (by fun_prop))).toFinset

lemma sites_eq (hk : Body K) (m : ℕ) :
    (sites hk m : Set (Site d)) = index '' (scale m • K) := by
  unfold sites
  rw [Set.Finite.coe_toFinset]
  rfl

lemma sites_mem (hk : Body K) (m : ℕ) {a : Site d} :
    a ∈ sites hk m ↔ ∃ x ∈ K, cell m x = a := by
  change a ∈ (sites hk m : Set (Site d)) ↔ _
  rw [sites_eq]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hy
    exact ⟨x,hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact mem_image_of_mem _ (mem_smul_set.mpr ⟨x,hx,rfl⟩)

lemma sites_nonempty (hk : Body K) (m : ℕ) : (sites hk m).Nonempty := by
  obtain ⟨x,hx⟩ := hk.2.2.mono interior_subset
  exact ⟨cell m x,(sites_mem hk m).mpr ⟨x,hx,rfl⟩⟩

lemma sites_round (hk : Body K) (m : ℕ) : Rounded (sites hk m) :=
  rounded_indices (hk.2.1.smul _) _ (sites_eq hk m)

lemma contains (hk : Body K) (m : ℕ) : K ⊆ region m (sites hk m) :=
  fun x hx => (sites_mem hk m).mpr ⟨x,hx,rfl⟩

def outer (hk : Body K) (m : ℕ) := near (sites hk m)

lemma outer_close (hk : Body K) (m : ℕ) {a : Site d} (ha : a ∈ outer hk m) :
    ∃ y ∈ K, dist (pos m a) y ≤ (scale m)⁻¹ * (d+3:ℝ) := by
  obtain ⟨z,hz,he⟩ := near_dist ha
  obtain ⟨y,hy,rfl⟩ := (sites_mem hk m).mp hz
  have ht : dist (pos m a) (pos m (cell m y)) ≤ (scale m)⁻¹ * (d+2:ℝ) := by
    rw [pos,pos,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le]
    exact mul_le_mul_of_nonneg_left he (inv_pos.mpr (scale_pos m)).le
  exact ⟨y,hy,(dist_triangle _ (pos m (cell m y)) _).trans
    ((add_le_add ht (pos_cell m y)).trans (by linarith))⟩

lemma region_close (hk : Body K) (m : ℕ) {x : Vec d} (hx : x ∈ region m (outer hk m)) :
    ∃ y ∈ K, dist x y ≤ (scale m)⁻¹ * (d+4:ℝ) := by
  obtain ⟨y,hy,he⟩ := outer_close hk m (a := cell m x) hx
  have hu := pos_cell m x
  rw [dist_comm] at hu
  exact ⟨y,hy,(dist_triangle _ (pos m (cell m x)) _).trans
    ((add_le_add hu he).trans (by linarith))⟩

def patch (K : Set (Vec d)) := cthickening (d+4:ℝ) K

lemma inv_le_one (m : ℕ) : (scale m)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (scale_one m)

lemma outer_patch (hk : Body K) (m : ℕ) {a : Site d} (ha : a ∈ outer hk m) :
    pos m a ∈ patch K := by
  obtain ⟨y,hy,he⟩ := outer_close hk m ha
  exact mem_cthickening_of_dist_le _ _ _ _ hy (he.trans
    ((mul_le_of_le_one_left (by positivity) (inv_le_one m)).trans (by linarith)))

lemma region_patch (hk : Body K) (m : ℕ) : region m (outer hk m) ⊆ patch K := by
  intro x hx
  obtain ⟨y,hy,he⟩ := region_close hk m hx
  exact mem_cthickening_of_dist_le _ _ _ _ hy
    (he.trans (mul_le_of_le_one_left (by positivity) (inv_le_one m)))

lemma inner_mass (hk : Body K) (m : ℕ) :
    volume.real K ≤ weight d m * (sites hk m).card := by
  rw [← region_real]
  refine measureReal_mono (contains hk m) ?_
  exact (measure_mono (show region m (sites hk m) ⊆ patch K from
    fun x hx => region_patch hk m (show cell m x ∈ near (sites hk m) from subset_near _ hx))).trans_lt
      (show IsCompact (patch K) from hk.1.cthickening).measure_lt_top |>.ne

lemma region_stable (hk : Body K) (x : Vec d) :
    ∀ᶠ m in atTop, x ∈ region m (outer hk m) ↔ x ∈ K := by
  by_cases hx : x ∈ K
  · exact Eventually.of_forall fun m => iff_of_true (subset_near _ (show cell m x ∈ sites hk m
      from contains hk m hx)) hx
  have hp : 0 < infDist x K :=
    (infDist_pos_iff_notMem_closure (hk.2.2.mono interior_subset)).mp
      (by rwa [hk.1.isClosed.closure_eq])
  have ht := inv_zero.mul_const (d+4:ℝ)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const hp] with m hm
  refine iff_of_false (fun hh => ?_) hx
  obtain ⟨y,hy,he⟩ := region_close hk m hh
  exact hm.not_ge ((infDist_le_dist_of_mem hy).trans he)

end Wang.Grid
