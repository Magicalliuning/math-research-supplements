import RoundedHull
import PointwiseEndpoint
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Pi

/-! Half-open cells have exactly their counting volume. Midpoint
rounding supplies the extra layer of sites needed for a convex
interpolation of their union. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open scoped ENNReal Pointwise
namespace Wang.Grid

variable {d : ℕ} {A : Finset (Site d)}

def near (A : Finset (Site d)) : Finset (Site d) :=
  A.biUnion fun a => Fintype.piFinset fun i => Finset.Icc (a i - ((d:ℤ)+2)) (a i + ((d:ℤ)+2))

lemma near_iff {z : Site d} : z ∈ near A ↔
    ∃ a ∈ A, ∀ i, |z i-a i| ≤ (d:ℤ)+2 := by
  rw [near,Finset.mem_biUnion]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc,abs_le]
  omega

lemma subset_near (A : Finset (Site d)) : A ⊆ near A :=
  fun a ha => near_iff.mpr ⟨a,ha,fun i => by simp; omega⟩

def tile (a : Site d) := {x : Vec d | index x = a}

lemma tile_eq (a : Site d) :
    tile a = univ.pi fun i => Ico (a i : ℝ) (a i + 1) := by
  ext x
  simp only [tile,mem_ofPred_eq,funext_iff,index,Int.floor_eq_iff,Set.mem_pi,
    mem_univ,true_implies,mem_Ico]

lemma index_meas : Measurable (index (d := d)) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).floor

lemma tile_meas (a : Site d) : MeasurableSet (tile a) :=
  index_meas (measurableSet_singleton a)

lemma tile_volume (a : Site d) : volume (tile a) = 1 := by
  rw [tile_eq,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

lemma tile_finite (a : Site d) : volume (tile a) ≠ ⊤ := by
  rw [tile_volume]; exact ENNReal.one_ne_top

lemma tile_disjoint (A : Finset (Site d)) : (A : Set (Site d)).PairwiseDisjoint tile := by
  intro a _ b _ h
  exact disjoint_left.mpr fun x ha hb => h ((show index x = a from ha).symm.trans hb)

def unionCells (A : Finset (Site d)) := ⋃ a ∈ A, tile a

lemma cell_mem {x : Vec d} : x ∈ unionCells A ↔ index x ∈ A := by
  constructor
  · intro hx
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hx
    rwa [show index x = a from h]
  intro hx
  exact mem_iUnion₂.mpr ⟨index x,hx,rfl⟩

lemma union_mono {A' : Finset (Site d)} (h : A ⊆ A') : unionCells A ⊆ unionCells A' :=
  fun _ hx => cell_mem.mpr (h (cell_mem.mp hx))

lemma cells_meas (A : Finset (Site d)) : MeasurableSet (unionCells A) :=
  A.measurableSet_biUnion fun a _ => tile_meas a

lemma cells_volume (A : Finset (Site d)) : volume (unionCells A) = (A.card : ℝ≥0∞) := by
  rw [unionCells,measure_biUnion_finset (tile_disjoint A) (fun a _ => tile_meas a)]
  simp [tile_volume]

lemma cells_real (A : Finset (Site d)) : volume.real (unionCells A) = (A.card : ℝ) := by
  rw [measureReal_def,cells_volume,ENNReal.toReal_natCast]

lemma cells_finite (A : Finset (Site d)) : volume (unionCells A) ≠ ⊤ := by
  rw [cells_volume]; exact ENNReal.natCast_ne_top _

lemma tile_error {x : Vec d} {a : Site d} (hx : x ∈ tile a) (i : Fin d) :
    (a i : ℝ) ≤ x i ∧ x i < a i + 1 :=
  Int.floor_eq_iff.mp (congrFun (show index x = a from hx) i)

lemma tile_bound {x : Vec d} {a : Site d} (hx : x ∈ tile a) :
    dist x (cast a) ≤ 1 := by
  rw [dist_comm,← show index x = a from hx]
  exact index_error x

def hull (A : Finset (Site d)) := convexHull ℝ (Cloud A) + Icc (0:Vec d) 1

lemma cells_subset (A : Finset (Site d)) : unionCells A ⊆ hull A := by
  intro x hx
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hx
  refine mem_add.mpr ⟨cast a,subset_convexHull ℝ _ (mem_image_of_mem _ ha),x-cast a,
    ⟨?_,?_⟩,add_sub_cancel _ _⟩
  · intro i
    exact sub_nonneg.mpr (tile_error h i).1
  · intro i
    change x i - (a i:ℝ) ≤ 1
    linarith [(tile_error h i).2]

lemma hull_compact (A : Finset (Site d)) : IsCompact (hull A) :=
  ((cloud_finite A).isCompact_convexHull ℝ).add isCompact_Icc

lemma hull_convex (A : Finset (Site d)) : Convex ℝ (hull A) :=
  (convex_convexHull ℝ _).add (convex_Icc _ _)

lemma hull_body (ha : A.Nonempty) : Body (hull A) := by
  have hp : 0 < volume (unionCells A) := by
    rw [cells_volume]
    exact_mod_cast Finset.card_pos.mpr ha
  exact Wang.Pointwise.positive_body (hull_compact _) (hull_convex _)
    (hp.trans_le (measure_mono (cells_subset _)))

lemma hull_near (ha : A.Nonempty) (h : Rounded A) :
    hull A ⊆ unionCells (near A) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
  obtain ⟨a,ha,hd⟩ := rounded_hull h ha hu
  apply cell_mem.mpr
  refine near_iff.mpr ⟨a,ha,fun i => ?_⟩
  have hi := (dist_le_pi_dist u (cast a) i).trans hd
  rw [Real.dist_eq,abs_le] at hi
  have lo : 0 ≤ v i := hv.1 i
  have up : v i ≤ 1 := hv.2 i
  have he : |(⌊u i + v i⌋ : ℝ) - (a i : ℝ)| ≤ (d:ℝ)+2 := by
    unfold cast at hi
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (u i+v i),Int.lt_floor_add_one (u i+v i)]
  change |⌊u i + v i⌋ - a i| ≤ (d:ℤ)+2
  exact_mod_cast he

lemma hull_volumes (ha : A.Nonempty) (h : Rounded A) :
    (A.card:ℝ) ≤ volume.real (hull A) ∧ volume.real (hull A) ≤ (near A).card := by
  rw [← cells_real,← cells_real (near A)]
  exact ⟨measureReal_mono (cells_subset A) (hull_compact A).measure_lt_top.ne,
    measureReal_mono (hull_near ha h) (cells_finite _)⟩

lemma near_dist {z : Site d} (hz : z ∈ near A) :
    ∃ a ∈ A, dist (cast z) (cast a) ≤ (d:ℝ)+2 := by
  obtain ⟨a,ha,he⟩ := near_iff.mp hz
  refine ⟨a,ha,(dist_pi_le_iff (by positivity)).mpr fun i => ?_⟩
  rw [Real.dist_eq]
  unfold cast
  exact_mod_cast he i

lemma cell_sum {f : Site d → ℝ} (A : Finset (Site d)) :
    (∫ x in unionCells A, f (index x)) = ∑ a ∈ A, f a := by
  have he (a : Site d) : Set.EqOn (fun x => f (index x)) (fun _ => f a) (tile a) :=
    fun x hx => congrArg f (show index x = a from hx)
  have hi (a : Site d) : IntegrableOn (fun x => f (index x)) (tile a) :=
    (integrableOn_const (C := f a) (μ := volume) (tile_finite a)).congr_fun
      (he a).symm (tile_meas a)
  rw [unionCells,integral_biUnion_finset A (fun a _ => tile_meas a) (tile_disjoint A)
    (fun a _ => hi a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [setIntegral_congr_fun (tile_meas a) (he a),setIntegral_const,measureReal_def,
    tile_volume,ENNReal.toReal_one,one_smul]

end Wang.Grid
