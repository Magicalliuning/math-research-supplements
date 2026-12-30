import SupportSample

/-! Pass from a projected list to the actual extreme points of its hull,
without an assumption that the projected hull has interior in three-space. -/
open Set V13.Orbit
noncomputable section
namespace V13.Separation

variable {ι : Type} {X : ι → E} {r : ι} {p : ι → ι}

abbrev Corners (X : ι → E) := (hull X).extremePoints ℝ

theorem rootCorner (tree : rooted r p) (ok : allowed X r p) : X r ∈ Corners X := by
  apply Tet.expose (w:=X r) (mem_range_self _)
  rintro _ ⟨i,rfl⟩ ne
  by_contra! bad
  have e : blocked 0 (X r) (X i) := by
    rwa [blocked,sub_zero,inner_sub_right,sub_nonneg]
  have h := rise ne e
  rw [sub_zero,sub_zero] at h
  exact h.not_ge (pow_le_pow_left₀ (norm_nonneg _) (radius tree ok i) 2)

variable [Fintype ι]

theorem cornerHull (X : ι → E) : hull (fun j : Corners X => j.val) = hull X := by
  have fin : (Corners X).Finite := (finite_range X).subset extremePoints_convexHull_subset
  have h : IsCompact (hull X) := (finite_range X).isCompact_convexHull ℝ
  rw [hull,Subtype.range_coe,← (fin.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints h (convex_convexHull _ _)

theorem rootTouch (tree : rooted r p) (ok : allowed X r p) {x : E}
    (t : touch (hull X) 0 x) : x = X r := by
  classical
  obtain ⟨rank,down⟩ := tree
  obtain ⟨i,hi⟩ := ((touchHull _ _ _).mp t).1
  let F := Finset.univ.filter (fun j => X j=x)
  have mem (j) : j ∈ F ↔ X j=x := by simp [F]
  obtain ⟨j,hj,le⟩ := Finset.exists_min_image F rank ⟨i,(mem i).mpr hi⟩
  have eq := (mem _).mp hj
  by_cases n : j=r
  · rw [← n,eq]
  have ne : X (p j) ≠ x := fun e => (down j n).not_ge (le _ ((mem _).mpr e))
  have bad := t.2 _ (subset_convexHull ℝ _ (mem_range_self (p j))) ne
  rw [sub_zero,inner_sub_right,real_inner_self_eq_norm_sq,← eq] at bad
  exact ((ok j n).not_gt (sub_neg.mp bad)).elim

theorem cornersSupport (s : support X 0) : support (fun j : Corners X => j.val) 0 := by
  intro u i
  obtain ⟨k,e⟩ := (show i.val ∈ range X from extremePoints_convexHull_subset i.property)
  obtain ⟨t,ineq⟩ := s u k
  rw [e] at ineq
  have hx : X t ∈ hull (fun j : Corners X => j.val) := by
    rw [cornerHull]
    exact subset_convexHull ℝ _ (mem_range_self _)
  have existsLow : ∃ j : Corners X, inner ℝ u j.val ≤ inner ℝ u (X t) := by
    by_contra! h
    let L : E →ₗ[ℝ] ℝ :=
      { toFun := fun x => inner ℝ u x
        map_add' := fun x y => inner_add_right _ _ _
        map_smul' := fun c x => real_inner_smul_right _ _ _ }
    have sub : range (fun j : Corners X => j.val) ⊆ {x | L (X t) < L x} := by
      rintro _ ⟨j,rfl⟩
      exact h j
    exact lt_irrefl (L (X t)) (convexHull_min sub (convex_halfSpace_gt L.isLinear _) hx)
  obtain ⟨j,hj⟩ := existsLow
  exact ⟨j,by linarith only [ineq,hj]⟩

theorem recoverCorners (tree : rooted r p) (ok : allowed X r p) :
    ∃ (a : Corners X) (q : Corners X → Corners X), a.val=X r ∧
      rooted a q ∧ allowed (fun j => j.val) a q := by
  classical
  let a : Corners X := ⟨X r,rootCorner tree ok⟩
  let Y := fun j : Corners X => j.val
  have next (j : Corners X) : ∃ k, j ≠ a → k ≠ j ∧ blocked 0 (Y j) (Y k) := by
    by_cases h : j=a
    · exact ⟨a,fun n => (n h).elim⟩
    by_contra! miss
    apply h
    refine Subtype.ext (rootTouch tree ok ?_)
    rw [← cornerHull X]
    apply (touchHull _ _ _).mpr
    refine ⟨mem_range_self j,?_⟩
    rintro _ ⟨k,rfl⟩ ne
    exact lt_of_not_ge (miss k |>.2 (fun e => ne (congrArg Y e)))
  choose q step using next
  have higher (j) (ne : j ≠ a) : ‖Y j‖^2 < ‖Y (q j)‖^2 := by
    have up := rise (show Y (q j) ≠ Y j from fun e => (step j ne).1 (Subtype.ext e))
      (step j ne).2
    simpa only [sub_zero] using up
  have fin : (Corners X).Finite := (finite_range X).subset extremePoints_convexHull_subset
  let _ := fin.fintype
  let D := fun j => Finset.univ.filter fun k => ‖Y j‖^2 < ‖Y k‖^2
  refine ⟨a,q,rfl,⟨fun j => (D j).card,fun j ne => ?_⟩,fun j n => ?_⟩
  · apply Finset.card_lt_card
    refine ⟨fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (higher j ne).trans (Finset.mem_filter.mp hk).2⟩,fun rev => ?_⟩
    have h := rev (show q j ∈ D j from Finset.mem_filter.mpr ⟨Finset.mem_univ _,higher j ne⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp h).2
  have le := (step j n).2
  rwa [blocked,sub_zero,inner_sub_right,real_inner_self_eq_norm_sq,sub_nonneg] at le

end V13.Separation
#print axioms V13.Separation.rootCorner
#print axioms V13.Separation.cornersSupport
#print axioms V13.Separation.recoverCorners
