import DeficitCone
/-! Row masses replace an operator-norm parameter. Bessel controls the
isotropic part of the first row, and the trace caps its remaining part. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate
namespace Qutrit.U711
open U117

def RowBound (x y : LocalVec) (A B r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ z, A^2*‖star x ⬝ᵥ z‖^2 + B^2*‖star y ⬝ᵥ z‖^2 ≤ r * sqLen z

abbrev fiber (x : PlaneVec) (i : Fin 2) := Zeta2.slice x i
def massRow (x y : PlaneVec) := sqLen (fiber x 1) + sqLen (fiber y 1)
def clip (x y : PlaneVec) := max (1/2) (min 1 (massRow x y))
def concentrated (x y : PlaneVec) (A B : ℝ) :=
  A*sqLen (fiber x 1) + B*sqLen (fiber y 1)

theorem clip_range (x y : PlaneVec) : 1/2 ≤ clip x y ∧ clip x y ≤ 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_lower {x y : PlaneVec} {A B : ℝ} (hb : 0 ≤ B) (ha : B ≤ A)
    (hc : 1/2 < clip x y) : B*clip x y ≤ concentrated x y A B := by
  have hm : 1/2 < min 1 (massRow x y) := (lt_max_iff.mp hc).resolve_left (lt_irrefl _)
  have he : clip x y ≤ massRow x y := by
    rw [clip,max_eq_right hm.le]; exact min_le_right _ _
  apply le_trans (mul_le_mul_of_nonneg_left he hb)
  unfold concentrated massRow
  linarith only [mul_le_mul_of_nonneg_right ha (sqLen_nn (fiber x 1))]

theorem split_mass (x : PlaneVec) :
    sqLen (fiber x 0) + sqLen (fiber x 1) = sqLen x := by
  simp only [sqLen_sum,Fintype.sum_prod_type,Fin.sum_univ_two]
  rfl

def singleRow (i : Fin 2) (v : LocalVec) : PlaneVec := fun p => if p.1 = i then v p.2 else 0

theorem single_length (i : Fin 2) (v : LocalVec) : sqLen (singleRow i v) = sqLen v := by
  simp [sqLen_sum,singleRow,Fintype.sum_prod_type,apply_ite norm]

theorem single_ip (i : Fin 2) (v : LocalVec) (x : PlaneVec) :
    star x ⬝ᵥ singleRow i v = star (fiber x i) ⬝ᵥ v := by
  simp [dotProduct,singleRow,Fintype.sum_prod_type,fiber,Zeta2.slice]

theorem Pair.row_bessel {x y : PlaneVec} (h : Pair x y) (i : Fin 2) (v : LocalVec) :
    ‖star (fiber x i) ⬝ᵥ v‖^2 + ‖star (fiber y i) ⬝ᵥ v‖^2 ≤ sqLen v := by
  have he := h.bessel (singleRow i v)
  rwa [single_ip,single_ip,single_length] at he

theorem trace_cost (x y : LocalVec) (A B : ℝ) :
    RowBound x y A B (A^2*sqLen x+B^2*sqLen y) := by
  refine ⟨add_nonneg (mul_nonneg (sq_nonneg _) (sqLen_nn _))
    (mul_nonneg (sq_nonneg _) (sqLen_nn _)),fun z => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (dot_sq_le x z) (sq_nonneg A),
    mul_le_mul_of_nonneg_left (dot_sq_le y z) (sq_nonneg B)]

theorem row_costs {x y : PlaneVec} (h : Pair x y) {A B : ℝ} (hb : 0 ≤ B) (ha : B ≤ A) :
    ∃ r₀ r₁, RowBound (fiber x 0) (fiber y 0) A B r₀ ∧
      RowBound (fiber x 1) (fiber y 1) A B r₁ ∧ r₀ ≤ A^2 ∧
      r₀+r₁ ≤ A^2+B^2*clip x y := by
  let u := sqLen (fiber x 1)
  let v := sqLen (fiber y 1)
  let q := A^2-(A^2-B^2)*u
  let t := A^2*sqLen (fiber x 0)+B^2*sqLen (fiber y 0)
  have h1 := (split_mass x).trans h.len.1
  have h2 := (split_mass y).trans h.len.2
  have hu : 0 ≤ u := sqLen_nn _
  have hu' : u ≤ 1 := by unfold u; linarith [sqLen_nn (fiber x 0)]
  have hsq := pow_le_pow_left₀ hb ha 2
  have hq : 0 ≤ q := by
    unfold q
    linarith only [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hsq),sq_nonneg B]
  have ht : RowBound (fiber x 0) (fiber y 0) A B t := trace_cost ..
  refine ⟨min q t,A^2*u+B^2*v,⟨le_min hq ht.1,fun z => ?_⟩,trace_cost ..,
    (min_le_left ..).trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hsq) hu)),?_⟩
  · rw [min_mul_of_nonneg _ _ (sqLen_nn _)]
    refine le_min ?_ (ht.2 _)
    have he : q = B^2+(A^2-B^2)*sqLen (fiber x 0) := by
      unfold q u
      linarith only [congrArg (fun w => w*(A^2-B^2)) h1]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (h.row_bessel 0 z) (sq_nonneg B),
      mul_le_mul_of_nonneg_left (dot_sq_le (fiber x 0) z) (sub_nonneg.mpr hsq)]
  · apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left
      (show min 1 (massRow x y) ≤ clip x y from le_max_right _ _) (sq_nonneg B)) _)
    rw [mul_min_of_nonneg _ _ (sq_nonneg _),← min_add_add_left]
    apply le_min
    · unfold t u v
      linarith only [min_le_right q (A^2*sqLen (fiber x 0)+B^2*sqLen (fiber y 0)),
        congrArg (fun w => A^2*w) h1,congrArg (fun w => B^2*w) h2]
    · have he : massRow x y = u+v := rfl
      rw [he]
      have hl := min_le_left q t
      unfold q at hl ⊢
      linarith only [hl]

#print axioms row_costs
end Qutrit.U711
