import Reflect
import Mathlib.LinearAlgebra.Matrix.Rank

/-! All occupied cell marginals have the same rank at the selected witness. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H : Type} [Fintype H] [DecidableEq H]

theorem comparable {R : Cell → Op H} {Z : Hubs H} {X : Cell → Op H} (s : Stable R Z)
    (c : Common R Z X) (x : Cell) {P : Op H} (p : Projection P) :
    mass (X x * P) ≤ mass (Z.sums.whole * P) ∧
    mass (Z.sums.whole * P) ≤ (16 * quadratic Z)^2 * mass (X x * P) := by
  let B := Z.sums.whole * P
  let W := X x * P
  let r := 16 * quadratic Z
  have h₁ : mass W ≤ pairing B W := reflect_cell s c x p
  have h₂ : mass B ≤ r * pairing B W := reflect_global s c x p
  constructor
  · have hn := mass_nn (B-W)
    rw [mass_sub] at hn
    linarith only [h₁,hn]
  · have hn := mass_nn (B-r • W)
    rw [mass_sub,scale_mass,scale_pair] at hn
    linarith only [h₂,hn]

omit [DecidableEq H] in
theorem mass_nonpos_iff (M : Op H) : mass M ≤ 0 ↔ M = 0 := by
  constructor
  · intro h
    have hp := posSemidef_self_mul_conjTranspose M
    have he := Complex.le_def.mp hp.trace_nonneg
    have hz : (M*Mᴴ).trace = 0 := Complex.ext (le_antisymm h he.1) he.2.symm
    exact self_mul_conjTranspose_eq_zero.mp (hp.trace_eq_zero_iff.mp hz)
  · rintro rfl
    simp [mass]

theorem same_zero {R : Cell → Op H} {Z : Hubs H} {X : Cell → Op H} (s : Stable R Z)
    (c : Common R Z X) (x : Cell) {P : Op H} (p : Projection P) :
    X x * P = 0 ↔ Z.sums.whole * P = 0 := by
  obtain ⟨hu,hv⟩ := comparable s c x p
  constructor
  · intro h
    apply (mass_nonpos_iff _).mp
    exact hv.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((mass_nonpos_iff _).mpr h))
  · exact fun h => (mass_nonpos_iff _).mp (hu.trans ((mass_nonpos_iff _).mpr h))

def K0 (A : Op H) := LinearMap.ker A.toEuclideanLin

theorem vanishing_implies {X Y : Op H}
    (h : ∀ P, Projection P → X * P = 0 → Y * P = 0) : K0 X ≤ K0 Y := by
  let S := K0 X
  let P := Matrix.toEuclideanLin.symm S.starProjection.toLinearMap
  have hp : P.toEuclideanLin = S.starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have mul (A D : Op H) : (A * D).toEuclideanLin =
      A.toEuclideanLin.comp D.toEuclideanLin := Matrix.toLpLin_mul 2 2 2 A D
  have hP : Projection P := by
    constructor
    · apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_conjTranspose_eq_adjoint, hp]
      exact S.starProjection_isSymmetric.adjoint_eq
    · apply Matrix.toEuclideanLin.injective
      rw [mul, hp]
      exact LinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr
        (S.starProjection_apply_mem x)
  have hx : X * P = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [mul,hp,map_zero]
    exact LinearMap.ext fun v => LinearMap.mem_ker.mp (S.starProjection_apply_mem v)
  have hy := congrArg Matrix.toEuclideanLin (h P hP hx)
  rw [mul,hp,map_zero] at hy
  intro v hv
  change Y.toEuclideanLin v = 0
  have hev := LinearMap.congr_fun hy v
  change Y.toEuclideanLin (S.starProjection v) = 0 at hev
  rwa [Submodule.starProjection_eq_self_iff.mpr (show v ∈ S from hv)] at hev

theorem same_kernel {R : Cell → Op H} {Z : Hubs H} {X : Cell → Op H} (s : Stable R Z)
    (c : Common R Z X) (x : Cell) : K0 (X x) = K0 Z.sums.whole :=
  le_antisymm (vanishing_implies fun _ p => (same_zero s c x p).mp)
    (vanishing_implies fun _ p => (same_zero s c x p).mpr)

theorem same_rank {R : Cell → Op H} {Z : Hubs H} (s : Stable R Z) (x : Cell) :
    (R x).rank = Z.sums.whole.rank := by
  obtain ⟨X,c⟩ := common_frame s
  have hg : X x * (X x)ᴴ = R x := congrFun c.gram x
  rw [← hg, rank_self_mul_conjTranspose]
  have he : LinearMap.ker (X x).mulVecLin = LinearMap.ker Z.sums.whole.mulVecLin := by
    ext v
    have h := SetLike.ext_iff.mp (same_kernel s c x) (WithLp.toLp 2 v)
    change (X x).toEuclideanLin (WithLp.toLp 2 v) = 0 ↔
      Z.sums.whole.toEuclideanLin (WithLp.toLp 2 v) = 0 at h
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.toLp_eq_zero, LinearMap.mem_ker, Matrix.mulVecLin_apply] using h
  have hx := LinearMap.finrank_range_add_finrank_ker (X x).mulVecLin
  rw [he] at hx
  exact Nat.add_right_cancel (hx.trans
    (LinearMap.finrank_range_add_finrank_ker Z.sums.whole.mulVecLin).symm)

theorem total_floor {R : Cell → Op H} {Z : Hubs H} (s : Stable R Z) :
    1 ≤ mass Z.sums.whole := by
  obtain ⟨X,c⟩ := common_frame s
  have one : Projection (1 : Op H) := ⟨conjTranspose_one, Matrix.one_mul _⟩
  have h (x : Cell) : mass (X x) ≤ pairing Z.sums.whole (X x) := by
    simpa only [Matrix.mul_one] using reflect_cell s c x one
  have he : energy X = 1 := (energy_eq X).trans ((congrArg weight c.gram).trans s.normalized)
  rw [← he,energy,← pairing_self]
  calc
    _ ≤ ∑ x, pairing Z.sums.whole (X x) := Finset.sum_le_sum fun x _ => h x
    _ = pairing Z.sums.whole Z.sums.whole := by
      unfold pairing
      rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum,c.total]

theorem cell_floor {R : Cell → Op H} {Z : Hubs H} (s : Stable R Z) (x : Cell) :
    1 ≤ (16 * quadratic Z)^2 * (R x).trace.re := by
  obtain ⟨X,c⟩ := common_frame s
  have one : Projection (1 : Op H) := ⟨conjTranspose_one, Matrix.one_mul _⟩
  have h := (comparable s c x one).2
  have hg : X x * (X x)ᴴ = R x := congrFun c.gram x
  rw [Matrix.mul_one, Matrix.mul_one, mass, mass, hg] at h
  exact (total_floor s).trans h

/-- A fixed-dimension upper test on the reduced class. -/
def rankTest (H : Type) [Fintype H] [DecidableEq H] (t : ℝ) : Prop :=
  ∀ (R : Cell → Op H) (Z : Hubs H), Coupled R Z →
    (∀ x, (R x).rank = Z.sums.whole.rank) →
    (∀ x, 1 ≤ (16 * quadratic Z)^2 * (R x).trace.re) → quadratic Z ≤ t

theorem rank_criterion {t : ℝ} (ht : 0 ≤ t) :
    (∀ T : Tests H, T.valid → unrestricted T t) ↔ rankTest H t := by
  constructor
  · intro h R Z e _ _
    exact (coupled_criterion ht).mp h R Z e
  · intro h T hv
    apply (square_criterion T t).mpr
    intro R U hr hw
    let X := fun x => root (R x)
    have he : marg X = R := funext fun x => root_gram (hr x)
    have hx : energy X = 1 := by rw [energy_eq, he, hw]
    by_contra! hgt
    obtain ⟨S,Z,s,hb⟩ := stable_upgrade T hv X U hx (ht.trans_lt hgt)
    exact hgt.not_ge (hb.trans (h S Z s.toCoupled (same_rank s) (cell_floor s)))

end Clone2
