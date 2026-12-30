import CutMoment
open Set MeasureTheory
noncomputable section
namespace V13.Cut
open Tet

def rankOne (u d : E) : E →ₗ[ℝ] E where
  toFun x := x + inner ℝ u x • d
  map_add' := by intros; rw [inner_add_right,add_smul]; abel
  map_smul' := by intro c x; rw [real_inner_smul_right,smul_add,smul_smul];rfl

theorem detRank (u d : E) : (rankOne u d).det = 1 + inner ℝ u d := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => (if i=j then 1 else 0) + d i * u j
  have eq : rankOne u d = M.toLpLin 2 2 := by
    ext x i
    fin_cases i <;>
      simp [rankOne,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
        EuclideanSpace.inner_eq_star_dotProduct,M] <;> ring
  rw [eq,LinearMap.det_toLpLin]
  simp [M,Matrix.det_fin_three,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  ring

def shear (b : ℝ) (u d : E) (x : E) := x+aff b u x • d

theorem shearMass (S : Set E) (b : ℝ) (u d : E) :
    mass (shear b u d '' S) = |1+inner ℝ u d| * mass S := by
  have eq : shear b u d '' S =
      (fun y => b • d + y) '' (rankOne u d '' S) := by
    rw [image_image]; congr 1
    funext x
    change x + (b+inner ℝ u x) • d = b • d + (x+inner ℝ u x • d)
    rw [add_smul]; abel
  have m := (measurePreserving_add_left volume (b • d)).setIntegral_image_emb
    (Homeomorph.addLeft (b • d)).measurableEmbedding (fun _ => (1:ℝ)) (rankOne u d '' S)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at m
  rw [eq,mass,m,Measure.real,Measure.addHaar_image_linearMap,detRank,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

variable {S : Set E} {X R u : E} {b : ℝ}
def dir (b : ℝ) (u X R : E) := (aff b u X)⁻¹ • (R-X)

theorem shearVal (neg : aff b u X < 0) (R : E) :
    1 + inner ℝ u (dir b u X R) = aff b u R / aff b u X := by
  rw [dir,real_inner_smul_right,inner_sub_right,div_eq_inv_mul]
  calc
    _ = (aff b u X)⁻¹ * (aff b u X + (inner ℝ u R - inner ℝ u X)) := by
      rw [mul_add,inv_mul_cancel₀ neg.ne]
    _ = _ := by unfold aff; ring

theorem shearIn (hx : X ∈ S) (other : (S \ {X}).Nonempty)
    (hr : R ∈ convexHull ℝ S) (ok : ∀ x ∈ S, x ≠ X → 0 ≤ aff b u x)
    (neg : aff b u X < 0) (pos : 0 < aff b u R) :
    shear b u (dir b u X R) '' left (convexHull ℝ S) b u ⊆
      right (convexHull ℝ S) b u := by
  rintro _ ⟨z,hz,rfl⟩
  let t := aff b u z / aff b u X
  have hn : aff b u z ≤ 0 := hz.2
  have ht : 0 ≤ t := div_nonneg_of_nonpos hn neg.le
  have same : t * aff b u X = aff b u z := div_mul_cancel₀ _ neg.ne
  have move : shear b u (dir b u X R) z = z + t • (R-X) := by
    rw [shear,dir,smul_smul,← div_eq_mul_inv]
  rw [move]
  constructor
  · obtain ⟨p,q,y,hy,hp,hq,e,eq,fy⟩ := exceptional hx other ok hz.1
    have val : aff b u z = p*aff b u X + q*aff b u y := eq ▸ affCombo e
    have tp : t ≤ p := by
      by_contra! f
      linarith only [mul_lt_mul_of_neg_right f neg,val,same,mul_nonneg hq fy]
    have cv := convex_convexHull ℝ S
    rcases hp.eq_or_lt with h|h
    · rw [le_antisymm (tp.trans h.ge) ht,zero_smul,add_zero];exact hz.1
    have w := cv (subset_convexHull ℝ S hx) hr (div_nonneg (sub_nonneg.mpr tp) h.le)
      (div_nonneg ht h.le) (by rw [← add_div,sub_add_cancel,div_self h.ne'])
    have f := cv w hy hp hq e
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne'] at f
    rw [← eq,show p • X + q • y + t • (R-X) =
      (p-t) • X+t • R+q • y by module]
    exact f
  · change 0 ≤ aff b u (z + t • (R-X))
    have eq : aff b u (z + t • (R-X)) = aff b u z + t * (aff b u R-aff b u X) := by
      rw [aff,inner_add_right,real_inner_smul_right,inner_sub_right]; unfold aff; ring
    rw [eq]
    linarith only [same,mul_nonneg ht pos.le]


theorem apart (cv : Convex ℝ S) (neg : aff b u X < 0) (pos : 0 < aff b u R) :
    AEDisjoint volume (left S b u) (right S b u) := by
  apply measure_mono_null _ ((leftC (b:=b) (u:=u) cv).addHaar_frontier volume)
  rintro z ⟨low,high⟩
  refine ⟨subset_closure low,fun interiorZ => ?_⟩
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp interiorZ)
  obtain ⟨t,ht,_,htb⟩ := advance z (R-X) he
  have lo : aff b u (z + t • (R-X)) ≤ 0 := (ball htb).2
  have up : 0 ≤ aff b u z := high.2
  unfold aff at lo up neg pos
  rw [inner_add_right,real_inner_smul_right,inner_sub_right] at lo
  linarith only [lo,up,mul_pos ht (sub_pos.mpr (neg.trans pos))]

theorem compareMass (c : IsCompact (convexHull ℝ S))
    (hx : X ∈ S) (other : (S \ {X}).Nonempty)
    (hr : R ∈ convexHull ℝ S) (ok : ∀ x ∈ S, x ≠ X → 0 ≤ aff b u x)
    (neg : aff b u X < 0) (pos : 0 < aff b u R) :
    aff b u R * mass (left (convexHull ℝ S) b u) +
      aff b u X * mass (right (convexHull ℝ S) b u) ≤ 0 := by
  let L := left (convexHull ℝ S) b u
  let P := right (convexHull ℝ S) b u
  have bd : mass (shear b u (dir b u X R) '' L) ≤ mass P :=
    measureReal_mono (shearIn hx other hr ok neg pos) (closedR c).measure_ne_top
  rw [shearMass,shearVal neg,abs_of_neg (div_neg_of_pos_of_neg pos neg),
    ← neg_div,div_mul_eq_mul_div] at bd
  have rel := (div_le_iff_of_neg neg).mp bd
  change aff b u R * mass L + aff b u X * mass P ≤ 0
  linarith only [rel]


theorem cutBound (h : Body (convexHull ℝ S)) (hx : X ∈ S) (hr : R ∈ S)
    (ok : ∀ x ∈ S, x ≠ X → 0 ≤ aff b u x)
    (neg : aff b u X < 0) (pos : 0 < aff b u R) :
    aff b u X + aff b u R ≤ 4 * aff b u (centroid (convexHull ℝ S)) := by
  let K := convexHull ℝ S
  let L := left K b u
  let P := right K b u
  let f := aff b u
  have hrK : R ∈ K := subset_convexHull ℝ _ hr
  have other : (S \ {X}).Nonempty := ⟨R,hr,fun eq => (neg.trans pos).ne
    (congrArg f (Eq.symm eq))⟩
  have low : mass L * f X ≤ 4*∫ x in L, f x := lowMoment h.compact hx other ok neg
  have high : mass P * f R ≤ 4*∫ x in P, f x :=
    highMoment (rightC h.convex) (closedR h.compact) ⟨hrK,pos.le⟩ (fun _ hy => hy.2)
  have bound : f R*mass L+f X*mass P ≤ 0 := compareMass h.compact hx other hrK ok neg pos
  have cp : IsCompact P := closedR h.compact
  have cl : IsCompact L := closedL h.compact
  have dis : AEDisjoint volume L P := apart h.convex neg pos
  have together : L ∪ P = K := sides _ _ _
  have plus : mass K = mass L + mass P := by
    rw [← together]
    exact measureReal_union₀ cp.measurableSet.nullMeasurableSet dis cl.measure_ne_top cp.measure_ne_top
  have total : mass K * f (centroid K) = (∫ x in L, f x) + ∫ x in P, f x := by
    rw [← show (∫ x in K, f x) = mass K * f (centroid K) from affMean h b u,← together]
    exact setIntegral_union₀ dis cp.measurableSet.nullMeasurableSet (affInt cl _ _) (affInt cp _ _)
  change f X + f R ≤ 4 * f (centroid K)
  apply (mul_le_mul_iff_right₀ (show 0 < mass K from h.pos)).mp
  rw [mul_left_comm (mass K) 4,total,plus]
  linarith only [low,high,bound]

end V13.Cut
