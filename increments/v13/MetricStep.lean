import Signed
import Mathlib.Analysis.Matrix.Order

open Matrix Filter Set Topology
open scoped MatrixOrder
noncomputable section
namespace V13.Orbit
abbrev Sq := Matrix (Fin 3) (Fin 3) ℝ

def action (H : Sq) : End3 := H.toEuclideanLin.toContinuousLinearMap
def pair (H : Sq) (x y : E) := inner ℝ x (action H y)

theorem pair_eq (H : Sq) (x y : E) :
    pair H x y = x.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
  rw [pair,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

theorem realize {Q : Sq} (pos : Q.PosSemidef) :
    ∃ L : End3, L.det^2 = Q.det ∧ ∀ x y, inner ℝ (L x) (L y) = pair Q x y := by
  let B := CFC.sqrt Q
  have eq : Bᵀ * B = Q := by
    have e : Bᵀ = B := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact ((CFC.sqrt_nonneg Q).posSemidef.isHermitian).eq
    rw [e,← sq]
    exact CFC.sq_sqrt Q pos.nonneg
  refine ⟨action B,?_,?_⟩
  · have e := congrArg Matrix.det eq
    rw [Matrix.det_mul,Matrix.det_transpose,← sq] at e
    rw [action,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLpLin]
    exact e
  intro x y
  rw [pair_eq,← eq,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

theorem changePair (H : Sq) (t : ℝ) (x y : E) :
    pair (1+t • H) x y = inner ℝ x y + t*pair H x y := by
  rw [pair_eq,pair_eq,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,dotProduct_comm y.ofLp x.ofLp]

theorem soonPSD {H : Sq} (hs : H.IsHermitian) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (1+t • H).PosSemidef := by
  have q := soon (f:=fun t => t*‖action H‖) (g:=fun _ => (1:ℝ))
    (by fun_prop) continuous_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,q] with t ht bound
  change 0 < t at ht
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.add (hs.smul (by simp [isSelfAdjoint_iff]))) ?_
  intro y
  let x : E := WithLp.toLp 2 y
  rw [star_trivial]
  change 0 ≤ x.ofLp ⬝ᵥ ((1+t • H) *ᵥ x.ofLp)
  rw [← pair_eq,changePair,real_inner_self_eq_norm_sq,pair]
  have lower := (abs_le.mp (abs_real_inner_le_norm x (action H x))).1
  have upper := mul_le_mul_of_nonneg_left ((action H).le_opNorm x) (norm_nonneg x)
  have b := mul_le_mul_of_nonneg_right bound.le (sq_nonneg ‖x‖)
  linarith only [mul_le_mul_of_nonneg_left lower ht.le,
    mul_le_mul_of_nonneg_left upper ht.le,b]

end V13.Orbit
