import CornerSpread
import PlanarLift

/-! Transfer the ordered support gap back through an observation of any rank.
The resulting restrictions only involve the uncentered generating list. -/
open Set V13.Orbit
noncomputable section
namespace V13.Separation
variable {ι : Type} {v : ι → E} {r : ι} {p : ι → ι} {L : E →ₗ[ℝ] E}

def observation (v : ι → E) (L : E →ₗ[ℝ] E) := L ∘ spoke v

theorem obsDiff (v : ι → E) (L : E →ₗ[ℝ] E) (i j : ι) :
    observation v L i - observation v L j = L (v i-v j) := by
  change L (v i-centroid (hull v))-L (v j-centroid (hull v)) = _
  rw [← map_sub,sub_sub_sub_cancel_right]

theorem axisImage (bx : box v r) (top : radii (observation v L) r) (k : Fin 3) :
    ‖L (axis k)‖ ≤ 2*‖observation v L r‖ := by
  obtain ⟨i,h⟩ := bx.2.1 k
  rw [← h,← sub_zero (v i),← bx.1,← obsDiff]
  exact (norm_sub_le _ _).trans (by linarith only [top i])

theorem rootNotFlat (bx : box v r) (top : radii (observation v L) r) (nz : L ≠ 0) :
    observation v L r ≠ 0 := by
  intro h
  have eq (k) : L (axis k) = 0 := by
    have b := axisImage bx top k
    rw [h,norm_zero,mul_zero] at b
    exact norm_le_zero_iff.mp b
  apply nz
  apply LinearMap.ext
  intro x
  obtain ⟨x,y,z,e⟩ := standardBasis x
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,eq,eq,eq,smul_zero,smul_zero,smul_zero,
    zero_add,zero_add,LinearMap.zero_apply]

theorem affinePass {J : Type} (w : J → E) (L : E →ₗ[ℝ] E) (g : E) {S : Set J} {x : E}
    (hx : x ∈ convexHull ℝ (w '' S)) :
    L (x-g) ∈ convexHull ℝ ((fun i => L (w i-g)) '' S) := by
  let K := convexHull ℝ ((fun i => L (w i-g)) '' S)
  have sub : w '' S ⊆ {y | L (y-g) ∈ K} := by
    rintro _ ⟨i,hi,rfl⟩
    exact subset_convexHull ℝ _ ⟨i,hi,rfl⟩
  apply convexHull_min sub _ hx
  intro y hy z hz a b ha hb e
  change L (a • y + b • z - g) ∈ K
  have eq : a • y + b • z - g = a • (y-g)+b • (z-g) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul]
  rw [eq,map_add,map_smul,map_smul]
  exact (convex_convexHull ℝ _) hy hz ha hb e

theorem imageBefore {z : E} {f : Fin 8 → ι} {i : Fin 8} (L : E →ₗ[ℝ] E)
    (hz : z ∈ before v f i) : L (z-centroid (hull v)) ∈ before (observation v L) f i :=
  affinePass (v ∘ f) L _ hz

theorem imageHull {x : E} (L : E →ₗ[ℝ] E) (hx : x ∈ hull v) :
    L (x-centroid (hull v)) ∈ hull (observation v L) := by
  have eq : x ∈ convexHull ℝ (v '' univ) := by rw [image_univ];exact hx
  have h := affinePass v L (centroid (hull v)) eq
  rw [image_univ] at h
  exact h

def thickOrder (v : ι → E) (f : Fin 8 → ι) :=
  ∀ i, i ≠ 0 → ∀ z ∈ before v f i, ∀ x ∈ hull v, ∀ y ∈ hull v,
    (2000:ℝ) • (v (f i)-z) ≠ x-y

theorem backProject (tree : rooted r p) (ok : allowed (observation v L) r p)
    {f : Fin 8 → ι} (g : grows (observation v L) f (1/1000*‖observation v L r‖)) :
    thickOrder v f := by
  intro i n z hz x hx y hy e
  apply orderedGap tree ok g n _ (imageBefore L hz) _ _ (imageHull L hx) (imageHull L hy)
  change (2000:ℝ) • (L (v (f i)-centroid (hull v))-L (z-centroid (hull v))) = _
  rw [← map_sub,sub_sub_sub_cancel_right,← map_smul,e,← map_sub,sub_sub_sub_cancel_right]

def taxi (x : E) := |x 0|+|x 1|+|x 2|

theorem rawNorm (bx : box v r) (top : radii (observation v L) r) (x : E) :
    ‖L x‖ ≤ taxi x * (2*‖observation v L r‖) := by
  have h (k) : ‖L (x k • axis k)‖ ≤ |x k| * (2*‖observation v L r‖) := by
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (axisImage bx top k) (abs_nonneg _)
  have eq : L x = L (x 0 • axis 0)+L (x 1 • axis 1)+L (x 2 • axis 2) := by
    rw [← map_add,← map_add]
    congr 1
    ext j
    fin_cases j <;> simp [axis,Fin.ext_iff]
  rw [eq,taxi,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2))

theorem taxiGap (bx : box v r) (top : radii (observation v L) r)
    (nz : observation v L r ≠ 0) {f : Fin 8 → ι}
    (g : grows (observation v L) f (1/1000*‖observation v L r‖))
    {i : Fin 8} (n : i ≠ 0) {z : E} (hz : z ∈ before v f i) :
    1/2000 < taxi (v (f i)-z) := by
  have h := priorGap g n (imageBefore L hz)
  change _ < ‖L (v (f i) - centroid (hull v))-L (z-centroid (hull v))‖ at h
  rw [← map_sub,sub_sub_sub_cancel_right] at h
  apply (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr nz)).mp
  linarith only [h,rawNorm bx top (v (f i)-z)]

variable [Fintype ι]

theorem spatialOrder (bx : box v r) (tree : rooted r p)
    (ok : allowed (observation v L) r p) (nz : L ≠ 0) :
    ∃ f : Fin 8 → ι, f 0=r ∧ (∀ i, observation v L (f i) ∈ Corners (observation v L)) ∧
      thickOrder v f ∧ ∀ i, i ≠ 0 → ∀ z ∈ before v f i, 1/2000 < taxi (v (f i)-z) := by
  have top := (show radii (observation v L) r from radius tree ok)
  have nr := rootNotFlat bx top nz
  obtain ⟨f,hf,exts,g,_⟩ := actualCorners tree ok nr (observed (zeroSupport (fullBox bx)) L)
  exact ⟨f,hf,exts,backProject tree ok g,fun i n z h => taxiGap bx top nr g n h⟩

end V13.Separation
#print axioms V13.Separation.backProject
#print axioms V13.Separation.taxiGap
#print axioms V13.Separation.spatialOrder
