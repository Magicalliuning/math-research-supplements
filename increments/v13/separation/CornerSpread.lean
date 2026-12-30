import EightSpread
import TrueCorners
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The separation test applies to actual corners in a passing shadow,
even when many input labels project to the same point. -/
open Set V13.Orbit
noncomputable section
namespace V13.Separation

variable {ι : Type} {X : ι → E} {r : ι} {p : ι → ι} {D : ℝ}

def before (X : ι → E) (f : Fin 8 → ι) (i : Fin 8) :=
  convexHull ℝ ((X ∘ f) '' {j | j < i})

theorem priorGap {f : Fin 8 → ι} (g : grows X f D) {i : Fin 8} (n : i ≠ 0)
    {z : E} (hz : z ∈ before X f i) : D < ‖X (f i)-z‖ := by
  obtain ⟨u,h⟩ := g i n
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun y => inner ℝ u y
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun c y => real_inner_smul_right _ _ _ }
  have sub : (X ∘ f) '' {j | j < i} ⊆ {y | L y < L (X (f i))-D*‖u‖} := by
    rintro _ ⟨j,hj,rfl⟩
    have e := h j hj
    rw [inner_sub_right] at e
    exact lt_sub_comm.mp e
  have le : inner ℝ u z < inner ℝ u (X (f i))-D*‖u‖ :=
    convexHull_min sub (convex_halfSpace_lt L.isLinear _) hz
  have e : D*‖u‖ < inner ℝ u (X (f i)-z) := by rw [inner_sub_right];linarith only [le]
  by_contra! bad
  exact e.not_ge ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (by rw [mul_comm D];exact mul_le_mul_of_nonneg_left bad (norm_nonneg _))))

theorem orderedGap (tree : rooted r p) (ok : allowed X r p) {f : Fin 8 → ι}
    (g : grows X f (1/1000*‖X r‖)) {i : Fin 8} (n : i ≠ 0)
    (z : E) (hz : z ∈ before X f i) (x y : E) (hx : x ∈ hull X) (hy : y ∈ hull X) :
    (2000:ℝ) • (X (f i)-z) ≠ x-y := by
  have sub : hull X ⊆ Metric.closedBall (0:E) ‖X r‖ := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact radius tree ok j
  have bx := sub hx
  have by' := sub hy
  rw [Metric.mem_closedBall,dist_zero_right] at bx by'
  intro eq
  have up := norm_sub_le x y
  rw [← eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2000)] at up
  linarith only [up,bx,by',priorGap g n hz]

variable [Fintype ι]

theorem actualCorners (tree : rooted r p) (ok : allowed X r p) (nz : X r ≠ 0)
    (low : support X 0) :
    ∃ f : Fin 8 → ι, f 0=r ∧ (∀ i, X (f i) ∈ Corners X) ∧
      grows X f (1/1000*‖X r‖) ∧ follows X f (1/1000*‖X r‖) := by
  classical
  have fin : (Corners X).Finite := (finite_range X).subset extremePoints_convexHull_subset
  let _ := fin.fintype
  obtain ⟨a,q,eq,down,w⟩ := recoverCorners tree ok
  have az : a.val ≠ 0 := eq.symm ▸ nz
  rcases extract down w az (cornersSupport low) (by norm_num : (0:ℝ) ≤ 1/1000) 6 with
    ⟨b,_,hx⟩ | ⟨b,hb,step,g⟩
  · exact (noSevenSample _ hx).elim
  have orig (i : Fin 8) : ∃ k, X k=(b i).val ∧ (i=0 → k=r) := by
    by_cases e : i=0
    · exact ⟨r,by rw [e,hb,eq],fun _ => rfl⟩
    obtain ⟨j,hj⟩ := (show (b i).val ∈ range X from extremePoints_convexHull_subset (b i).property)
    exact ⟨j,hj,fun h => (e h).elim⟩
  choose f hit h0 using orig
  refine ⟨f,h0 0 rfl,fun i => by rw [hit];exact (b i).property,?_,?_⟩
  · unfold grows
    simp only [hit,← eq]
    exact g
  unfold follows
  simp only [hit,← eq]
  exact step

theorem cornerCount (tree : rooted r p) (ok : allowed X r p) (nz : X r ≠ 0)
    (low : support X 0) : 8 ≤ (Corners X).ncard := by
  obtain ⟨f,_,corn,g,_⟩ := actualCorners tree ok nz low
  have inj : Function.Injective (X ∘ f) := by
    intro i j eq
    change X (f i) = X (f j) at eq
    by_contra ne
    have h : 1/1000*‖X r‖ < ‖X (f i)-X (f j)‖ := by
      rcases lt_or_gt_of_ne ne with a|a
      · rw [norm_sub_rev];exact growDistance g a
      exact growDistance g a
    rw [eq,sub_self,norm_zero] at h
    exact (by positivity : (0:ℝ) ≤ 1/1000*‖X r‖).not_gt h
  have sub : range (X ∘ f) ⊆ Corners X := by rintro _ ⟨i,rfl⟩;exact corn i
  have fin : (Corners X).Finite := (finite_range X).subset extremePoints_convexHull_subset
  have card := ncard_le_ncard sub fin
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin] at card
  exact card

omit [Fintype ι] in
theorem observed (low : support X 0) (L : E →ₗ[ℝ] E) : support (L ∘ X) 0 := by
  intro u i
  obtain ⟨j,le⟩ := low (LinearMap.adjoint L u) i
  refine ⟨j,?_⟩
  simp only [Function.comp_apply]
  simpa only [LinearMap.adjoint_inner_left,mul_zero,zero_mul] using le

end V13.Separation
#print axioms V13.Separation.priorGap
#print axioms V13.Separation.orderedGap
#print axioms V13.Separation.actualCorners
#print axioms V13.Separation.cornerCount
#print axioms V13.Separation.observed
