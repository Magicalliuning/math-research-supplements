import Observation

/-!
For any passing two-row projection, the number of genuine corners of
the projected hull is at least eight. The same numerical condition
on the raw labels is valid in the full-rank alternative.
-/
open Set V13.Orbit
noncomputable section
namespace V13.Separation
variable {ι : Type} {v : ι → E} {r : ι} {p : ι → ι} {a b : E}

def project (a b : E) : E →ₗ[ℝ] E where
  toFun x := Tet.pt (inner ℝ a x) (inner ℝ b x) 0
  map_add' x y := by ext j;fin_cases j <;> simp [Tet.pt,inner_add_right]
  map_smul' t x := by ext j;fin_cases j <;> simp [Tet.pt,real_inner_smul_right]

theorem leftRow (a b x : E) :
    project a b x 0 = inner ℝ a x := rfl

theorem projectNZ (na : a ≠ 0) (b : E) : project a b ≠ 0 := by
  intro e
  have le := leftRow a b a
  rw [e,LinearMap.zero_apply] at le
  exact inner_self_ne_zero.mpr na le.symm

theorem projectPair (a b x y : E) :
    inner ℝ (project a b x) (project a b y) =
      inner ℝ a x * inner ℝ a y + inner ℝ b x * inner ℝ b y := by
  change inner ℝ (Tet.pt _ _ _) (Tet.pt _ _ _) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  simp [dotProduct,Fin.sum_univ_succ,Tet.pt]

theorem projectionPass (ok : flatSteps v r p a b) : allowed (observation v (project a b)) r p := by
  intro i n
  have le := ok i n
  unfold loss at le
  rw [← projectPair] at le
  have h : inner ℝ (observation v (project a b) i)
      (observation v (project a b) i-observation v (project a b) (p i)) ≤ 0 := by
    rw [obsDiff];exact le
  rwa [inner_sub_right,real_inner_self_eq_norm_sq,sub_nonpos] at h

def admissibleOrder (v : ι → E) (r : ι) :=
  ∃ f : Fin 8 → ι, f 0=r ∧ thickOrder v f ∧
    ∀ i, i ≠ 0 → ∀ z ∈ before v f i, 1/2000 < taxi (v (f i)-z)

variable [Fintype ι]

theorem projectionCorners (bx : box v r) (tree : rooted r p)
    (na : a ≠ 0) (ok : flatSteps v r p a b) :
    8 ≤ (Corners (observation v (project a b))).ncard ∧ admissibleOrder v r := by
  have pass := projectionPass ok
  have nz := projectNZ na b
  have nr := rootNotFlat bx (radius tree pass) nz
  obtain ⟨f,hf,_,wide,dist⟩ := spatialOrder bx tree pass nz
  exact ⟨cornerCount tree pass nr (observed (zeroSupport (fullBox bx)) (project a b)),
    f,hf,wide,dist⟩

theorem orderIfFeasible (bx : box v r) (tree : rooted r p) (good : ¬excludes v r p) :
    admissibleOrder v r := by
  obtain ⟨z,pos,pass⟩ := failMetric good
  obtain ⟨L,pair⟩ := fullFactor pos
  have move : allowed (observation v L.toLinearMap) r p := by
    intro i n
    have le : inner ℝ (observation v L.toLinearMap i)
        (observation v L.toLinearMap i-observation v L.toLinearMap (p i)) ≤ 0 := by
      rw [obsDiff]
      exact (pair _ _).trans_le (pass i n)
    rwa [inner_sub_right,real_inner_self_eq_norm_sq,sub_nonpos] at le
  have nz : L.toLinearMap ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    exact hx (L.injective (by
      change L.toLinearMap x = L.toLinearMap 0
      rw [e];rfl))
  obtain ⟨f,hf,_,g,h⟩ := spatialOrder bx tree move nz
  exact ⟨f,hf,g,h⟩

theorem filterThrough (n : ℕ) :
    n < minimum ↔ ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p →
      ∀ v : Fin n → E, box v r → admissibleOrder v r → excludes v r p := by
  rw [through]
  refine ⟨fun h r p t v bv _ => h r p t v bv,fun h r p t v bv => ?_⟩
  by_contra good
  exact good (h r p t v bv (orderIfFeasible bv t good))

theorem widePaths (j : Fin 7) {v : Fin 13 → E} (bx : box v (pathRoot j))
    (ok : ¬excludes v (pathRoot j) (toward j)) : admissibleOrder v (pathRoot j) :=
  orderIfFeasible bx ⟨depth j,fun i n => by rw [closer j i n];omega⟩ ok

theorem hidden13 {v : Fin 13 → E} {r : Fin 13} {p : Fin 13 → Fin 13}
    (bx : box v r) (tree : rooted r p) (na : a ≠ 0) (ok : flatSteps v r p a b) :
    13 - (Corners (observation v (project a b))).ncard ≤ 5 := by
  have lb := (projectionCorners bx tree na ok).1
  omega

end V13.Separation
#print axioms V13.Separation.projectionPass
#print axioms V13.Separation.projectionCorners
#print axioms V13.Separation.orderIfFeasible
#print axioms V13.Separation.filterThrough
#print axioms V13.Separation.widePaths
#print axioms V13.Separation.hidden13
