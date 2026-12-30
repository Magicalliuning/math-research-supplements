import ScreenStar

/-! The determinant weight is unchanged if the shared edge and its two
opposite labels replace the original ordering of a selected tetrahedron. -/
open V13.Partition V13.Tet Set MeasureTheory
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}

omit [LinearOrder ι] [Fintype ι] in
theorem translated (v : ι → E) (s : Finset ι) (y : E) :
    mass (region (fun k => y+v k) s) = mass (region v s) := by
  let f := (AffineEquiv.constVAdd ℝ E y).toAffineMap
  have e : region (fun k => y+v k) s = (fun x => y+x) '' region v s := by
    change convexHull ℝ ((f ∘ v) '' (s : Set ι)) = f '' convexHull ℝ (v '' (s:Set ι))
    rw [Set.image_comp,AffineMap.image_convexHull]
  have m := (measurePreserving_add_left volume y).setIntegral_image_emb
    (Homeomorph.addLeft y).measurableEmbedding (fun _ => (1:ℝ)) (region v s)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at m
  rw [e];exact m

theorem weight (o : v r=0) (ne : i ≠ j) (t : Star v r i j) :
    |delta (v j-v i) (v (a ne t)-v i) (v (b ne t)-v i)| = |signedWeight v t.val.val| := by
  let w := fun k => -v i + v k
  have e : region w (nodes t.val) = cell (v j-v i) (v (a ne t)-v i) (v (b ne t)-v i) := by
    rw [four ne t]
    simp [region,cell,w,Set.image_insert_eq,sub_eq_neg_add]
  have e0 := translated v (nodes t.val) (-v i)
  rw [show region (fun k => -v i+v k) (nodes t.val)=_ from e,nodes,legCell t.val.val o,
    massByDelta,massByDelta] at e0
  exact mul_right_cancel₀ refPos.ne' e0

theorem weightNZ (o : v r=0) (ne : i ≠ j) (t : Star v r i j) :
    delta (v j-v i) (v (a ne t)-v i) (v (b ne t)-v i) ≠ 0 := by
  apply abs_pos.mp
  rw [weight o ne t]
  exact abs_pos.mpr t.val.property.1

end V13.Screen
#print axioms V13.Screen.translated
#print axioms V13.Screen.weight
#print axioms V13.Screen.weightNZ
