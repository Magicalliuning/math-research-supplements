import MetricCone
open Matrix Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} {s : Finset ι} {f : ι → Six →ₗ[ℝ] ℝ}

theorem eitherMetric (none : ¬∃ z ∈ positiveMetrics, Halfspace.accepts s f z) :
    ∃ t ⊆ s, t.card ≤ 6 ∧ ∃ q : ι → ℝ, (∀ i ∈ t, 0 ≤ q i) ∧
      ∀ z ∈ positiveMetrics, 0 < ∑ i ∈ t, q i * f i z := by
  let K := {z | Halfspace.accepts s f z}
  have cv : Convex ℝ K := by
    intro x hx y hy a b ha hb _ i hi
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i hi))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i hi))
  have dis : Disjoint positiveMetrics K :=
    Set.disjoint_left.mpr fun z hz ok => none ⟨z,hz,ok⟩
  obtain ⟨g,u,up,down⟩ := geometric_hahn_banach_open positiveConvex positiveOpen cv dis
  have zK : (0:Six) ∈ K := fun _ _ => by rw [map_zero]
  have uz : u ≤ 0 := (down _ zK).trans_eq (map_zero _)
  have le (x) (hx : Halfspace.accepts s f x) : (-g.toLinearMap) x ≤ 0 := by
    change -g x ≤ 0
    rw [neg_nonpos]
    by_contra! neg
    let c := u / g x + 1
    have pos : 0 ≤ c := add_nonneg (div_nonneg_of_nonpos uz neg.le) zero_le_one
    have mem : c • x ∈ K := by
      intro i hi;rw [map_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos pos (hx i hi)
    have b := down _ mem
    rw [map_smul,smul_eq_mul,show c*g x=u+g x by
      unfold c;rw [add_mul,div_mul_cancel₀ _ neg.ne,one_mul]] at b
    linarith
  obtain ⟨t,sub,size,q,nn,eq⟩ := Halfspace.sparse s f _ le
  refine ⟨t,sub,by simpa [Six,Module.finrank_pi] using size,q,nn,fun x hx => ?_⟩
  rw [← eq]
  exact neg_pos.mpr ((up _ hx).trans_le uz)

def projCoord (u : E) : Six :=
  ![(u 0)^2,(u 1)^2,(u 2)^2,u 0*u 1,u 0*u 2,u 1*u 2]

theorem evalProj (u x y : E) :
    evaluate x y (projCoord u) = inner ℝ u x * inner ℝ u y := by
  change pair (full (projCoord u)) x y = _
  rw [pair_eq]
  simp [full,projCoord,Matrix.mulVec,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    Fin.sum_univ_succ]
  ring

theorem evalGram (A : Sq) (x y : E) :
    evaluate x y (readSq (Aᴴ*A)) = inner ℝ (action A x) (action A y) := by
  have hs := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  change pair (full _) x y = _
  rw [readFull hs,pair_eq,conjTranspose_eq_transpose_of_trivial,
    ← Matrix.mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

theorem positiveGram (L : E ≃ₗ[ℝ] E) :
    ∃ z ∈ positiveMetrics, ∀ x y, evaluate x y z = inner ℝ (L x) (L y) := by
  let A : Sq := Matrix.toEuclideanLin.symm L.toLinearMap
  let K := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have act : ∀ x, action A x = L x := by
    intro x; unfold action A;rw [LinearEquiv.apply_symm_apply];rfl
  let z := readSq (Aᴴ * A)
  have eq (x y) : evaluate x y z = inner ℝ (L x) (L y) := by
    rw [show z = _ from rfl,evalGram,act,act]
  refine ⟨z,?_,eq⟩
  let b := ‖K‖+1
  have pos : 0 < b := by unfold b;positivity
  refine ⟨(b^2)⁻¹,by positivity,fun x => ?_⟩
  rw [eq,real_inner_self_eq_norm_sq,inv_mul_le_iff₀ (sq_pos_of_pos pos),← mul_pow]
  have lo : ‖x‖ ≤ b * ‖L x‖ := by
    calc
      ‖x‖ = ‖K (L x)‖ := by change _ = ‖L.symm (L x)‖;rw [L.symm_apply_apply]
      _ ≤ ‖K‖ * ‖L x‖ := K.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold b;linarith) (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) lo 2

end V13.Orbit
