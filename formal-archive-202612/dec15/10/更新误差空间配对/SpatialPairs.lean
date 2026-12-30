import Mathlib

/-! Finite identities for real conditional projections and bounded resolvents.
No measure or continuum results are asserted here. -/
namespace SpatialPairs
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem far_pair (D K : E →ₗ[ℝ] E)
    (hd : ∀ x, D (D x) = D x) (hk : ∀ x, K (K x) = K x)
    (sd : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫)
    (sk : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (hc : ∀ x, K (D x) = D (K x)) (f : E) :
    ⟪D f, K f⟫ = ‖D (K f)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sd f, sd (K f), hd, sk f, hc, hk]

theorem split_defect (D : E →ₗ[ℝ] E)
    (hd : ∀ x, D (D x) = D x)
    (sd : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫) (u v : E) :
    ‖D u - v‖ ^ 2 = ‖D (u-v)‖ ^ 2 + ‖v-D v‖ ^ 2 := by
  have h : ⟪D (u-v), v-D v⟫ = 0 := by
    rw [sd, map_sub, hd, sub_self, inner_zero_right]
  have he : D u - v = D (u-v) - (v-D v) := by rw [map_sub]; abel
  rw [he, norm_sub_sq_real, h]
  ring

theorem score_deficit {a x y c : ℝ} (hx : 0 ≤ x)
    (hc : c ≤ a) (hs : a ≤ x*y) : c ≤ x*|y| :=
  hc.trans (hs.trans (mul_le_mul_of_nonneg_left (le_abs_self y) hx))

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

theorem resolvent_step (A R : V →ₗ[ℝ] V) (B S : U →ₗ[ℝ] U)
    (W : U →ₗ[ℝ] V) (t : ℝ) (ha : ∀ v, R (v + t • A v) = v)
    (hb : ∀ u, S u + t • B (S u) = u) (u : U) :
    R (W u) - W (S u) = -(t • R (A (W (S u)) - W (B (S u)))) := by
  have h := ha (W (S u))
  have k := congrArg (fun z => R (W z)) (hb u)
  simp only [map_add, map_smul] at h k
  simp only [map_sub, smul_sub]
  rw [← k]
  exact sub_eq_iff_eq_add.mpr (by nth_rw 3 [← h]; abel)

theorem resolvent_three (R : V →ₗ[ℝ] V) (S : U →ₗ[ℝ] U)
    (W G : U →ₗ[ℝ] V) (t : ℝ)
    (h : ∀ u, R (W u) - W (S u) = -(t • R (G (S u)))) (u : U) :
    R (R (R (W u))) - W (S (S (S u))) =
    -(t • (R (R (R (G (S u)))) + R (R (G (S (S u)))) + R (G (S (S (S u)))))) := by
  have a : ∀ x, R (W x) = W (S x) - t • R (G (S x)) := by
    intro x
    exact sub_eq_iff_eq_add.mp (h x) |>.trans (by abel)
  simp only [a, map_sub, map_smul, smul_add]
  abel

end SpatialPairs
#print axioms SpatialPairs.far_pair
#print axioms SpatialPairs.split_defect
#print axioms SpatialPairs.score_deficit
#print axioms SpatialPairs.resolvent_step
#print axioms SpatialPairs.resolvent_three
