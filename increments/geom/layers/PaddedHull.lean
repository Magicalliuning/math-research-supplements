import LogRoundedHull

/-!
# A half-cell of extra volume

Padding the convex hull on the negative side buys at least half a
cell of volume. The interval of permissible shifts is chosen so that
rounding after an integral translation of the total sum stays inside
the original logarithmic neighbourhood.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open scoped ENNReal Pointwise
namespace Wang.Grid

variable {d : ℕ} {A : Finset (Site d)}

def pad (A : Finset (Site d)) : Set (Vec d) :=
  convexHull ℝ (Cloud A) + Icc (fun _ => -(1/2:ℝ)) (fun _ => 1)

lemma pad_compact (A : Finset (Site d)) : IsCompact (pad A) :=
  ((cloud_finite A).isCompact_convexHull ℝ).add isCompact_Icc

lemma hull_subset_pad (A : Finset (Site d)) : hull A ⊆ pad A := by
  intro x hx
  obtain ⟨y,hy,v,hv,rfl⟩ := mem_add.mp hx
  refine mem_add.mpr ⟨y,hy,v,⟨fun i => ?_,hv.2⟩,rfl⟩
  exact le_trans (by norm_num : -(1/2:ℝ) ≤ 0) (hv.1 i)

lemma pad_body (ha : A.Nonempty) : Body (pad A) :=
  ⟨pad_compact A,(convex_convexHull ℝ _).add (convex_Icc _ _),
    (hull_body ha).2.2.mono (interior_mono (hull_subset_pad A))⟩

def extra (a : Site d) (i : Fin d) : Set (Vec d) :=
  univ.pi fun j => Ico ((a j:ℝ) - 1/2) ((a j:ℝ) + (if j = i then 0 else 1/2))

lemma extra_meas (a : Site d) (i : Fin d) : MeasurableSet (extra a i) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma extra_real (a : Site d) (i : Fin d) : volume.real (extra a i) = 1/2 := by
  have h (j : Fin d) :
      volume (Ico ((a j:ℝ) - 1/2) ((a j:ℝ) + (if j = i then 0 else 1/2))) =
        (if j = i then ENNReal.ofReal (1/2) else 1) := by
    rw [Real.volume_Ico]
    split
    · congr 1; ring
    · rw [show (a j:ℝ) + 1/2 - ((a j:ℝ)-1/2) = 1 by ring,ENNReal.ofReal_one]
  rw [measureReal_def, extra, volume_pi, Measure.pi_pi]
  simp only [h,Finset.prod_ite_eq',Finset.mem_univ,if_true,ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1:ℝ)/2)]

lemma extra_subset (a : Site d) (ha : a ∈ A) (i : Fin d) : extra a i ⊆ pad A := by
  intro x hx
  refine mem_add.mpr ⟨cast a,subset_convexHull ℝ _ (mem_image_of_mem _ ha),
    x - cast a,⟨fun j => ?_,fun j => ?_⟩,add_sub_cancel _ _⟩
  · have hh := (hx j (mem_univ _)).1
    change - (1/2:ℝ) ≤ x j - (a j:ℝ)
    linarith
  · have hh := (hx j (mem_univ _)).2
    change x j - (a j:ℝ) ≤ 1
    split at hh <;> linarith

lemma extra_disjoint (a : Site d) (i : Fin d) (hmin : ∀ b ∈ A, a i ≤ b i) :
    Disjoint (unionCells A) (extra a i) := by
  apply disjoint_left.mpr
  intro x hx he
  have hl : (a i : ℝ) ≤ x i := by
    exact (show (a i:ℝ) ≤ (index x i:ℝ) by exact_mod_cast hmin _ (cell_mem.mp hx)).trans
      (Int.floor_le (x i))
  have hu := (he i (mem_univ _)).2
  simp only [if_true,add_zero] at hu
  exact hu.not_ge hl

theorem pad_volume (hd : 0 < d) (ha : A.Nonempty) :
    (A.card:ℝ) + 1/2 ≤ volume.real (pad A) := by
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨a,hA,hmin⟩ := A.exists_min_image (fun b => b i) ha
  have hu := extra_subset a hA i
  have hc : volume (pad A) ≠ ⊤ := (pad_compact A).measure_lt_top.ne
  have hv : volume (extra a i) ≠ ⊤ :=
    ((measure_mono hu).trans_lt (pad_compact A).measure_lt_top).ne
  rw [← cells_real, ← extra_real a i,
    ← measureReal_union (extra_disjoint a i hmin) (extra_meas a i) (cells_finite A) hv]
  exact measureReal_mono (union_subset ((cells_subset A).trans (hull_subset_pad A)) hu) hc

def digit (v y : Vec d) : Site d := index (v+y) - index v

lemma digit_error (v y : Vec d) (i : Fin d) :
    y i - 1 < (digit v y i:ℝ) ∧ (digit v y i:ℝ) < y i + 1 := by
  simp only [digit,index,Pi.sub_apply,Pi.add_apply,Int.cast_sub]
  constructor <;> linarith [Int.floor_le (v i),Int.lt_floor_add_one (v i),
    Int.floor_le (v i + y i),Int.lt_floor_add_one (v i + y i)]

lemma digit_log (ha : A.Nonempty) (h : Rounded A) {x : Vec d} (hx : x ∈ pad A)
    {δ : Vec d} (hδ : ∀ i, δ i ∈ Icc (-(1/2:ℝ)) 0) (v : Vec d) :
    digit v (x+δ) ∈ nearLog A := by
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_add.mp hx
  obtain ⟨a,ha',he⟩ := rounded_hull_clog h ha hu
  refine nearLog_iff.mpr ⟨a,ha',fun i => ?_⟩
  have hp := (dist_le_pi_dist u (cast a) i).trans he
  rw [Real.dist_eq,abs_le] at hp
  have hd := digit_error v (u+t+δ) i
  let z : ℤ := digit v (u+t+δ) i - a i
  let L : ℤ := Nat.clog 2 (d+1)
  have hl : -(L:ℝ)-2 < (z:ℝ) ∧ (z:ℝ) < (L:ℝ)+2 := by
    have h₁ : -(1/2:ℝ) ≤ t i := ht.1 i
    have h₂ : t i ≤ 1 := ht.2 i
    simp only [Pi.add_apply] at hd
    unfold cast at hp
    unfold z L
    push_cast
    constructor <;> linarith [(hδ i).1,(hδ i).2]
  have hz : -L-2 < z ∧ z < L+2 := by exact_mod_cast hl
  change |z| ≤ L + 1
  rw [abs_le]
  omega

end Wang.Grid
