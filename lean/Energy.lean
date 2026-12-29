import Nuclear
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section
open Wave.Cube
def norm2 {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : ℂ := (A * Aᴴ).trace
def tr4 {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : ℂ := ((A*A)*(A*A)).trace
def purity (W : Op) : ℝ := (W*W).trace.re
def fourth (W : Op) : ℝ := (tr4 W).re
def defect (W : Op) := W.trace • marg W - marg (W*W)
def frob (A B : Mat) : ℂ := (A*Bᴴ).trace

theorem norm_re {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    norm2 A = ((norm2 A).re:ℂ) := by
  have h := (posSemidef_self_mul_conjTranspose A).isHermitian
  have hh : star (norm2 A) = norm2 A := by rw [norm2,← trace_conjTranspose,h.eq]
  apply Complex.ext
  · simp
  · have t := congrArg Complex.im hh
    simp only [Complex.star_def,Complex.conj_im] at t
    simp only [Complex.ofReal_im]
    linarith

theorem norm_unroll {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    (norm2 A).re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [norm2,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem bp_basis {W : Op} (hw : BP W) (i j : I3) :
    (norm2 (sliceA W i j)).re ≤ (marg W i i).re * (marg W j j).re := by
  have h := frob_bound hw (Pi.single i 1) (Pi.single j 1)
  simpa only [wt,squeeze_unit,e2,marg,of_apply,norm2] using h
theorem by_slice (W : Op) :
    norm2 W = ∑ i, ∑ j, norm2 (sliceA W i j) := by
  simp only [norm2,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
    sliceA,of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem purity_eq {W : Op} (hw : W.IsHermitian) : purity W = (norm2 W).re := by
  rw [norm2,hw.eq]; rfl
theorem purity_bound {W : Op} (hw : BP W) : purity W ≤ W.trace.re ^ 2 := by
  rw [purity_eq hw.1,by_slice,← marg_trace W,sq]
  simp only [Matrix.trace,diag_apply,Complex.re_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => bp_basis hw _ _

theorem trace_normal {W : Op} (hw : Normal W) : purity W ≤ 1 := by
  simpa [hw.2] using purity_bound hw.1
theorem bp_entry {W : Op} (hw : BP W) (i j : Idx) :
    ‖W i j‖ ^ 2 ≤ purity W := by
  rw [purity_eq hw.1,norm_unroll]
  have h (k l : Idx) : 0 ≤ ‖W k l‖ ^ 2 := sq_nonneg _
  exact (Finset.single_le_sum (f:=fun l => ‖W i l‖^2) (fun l _ => h i l)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f:=fun k => ∑ l, ‖W k l‖^2) (fun k _ => Finset.sum_nonneg (fun l _ => h k l))
      (Finset.mem_univ i))

theorem blocks_mul (A B : Op) (i j : I3) :
    sliceA (A*B) i j = ∑ p, sliceA A i p * sliceA B p j := by
  ext a b
  simp only [sliceA,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
theorem slice_star (A : Op) (i j : I3) : sliceA Aᴴ i j = (sliceA A j i)ᴴ := rfl
theorem slice_h {W : Op} (hw : W.IsHermitian) (i j : I3) :
    (sliceA W i j)ᴴ = sliceA W j i := by rw [← slice_star,hw.eq]
theorem slice_sum (W : Op) : ∑ i, sliceA W i i = marg (turn W) := by
  ext i j
  simp only [Matrix.sum_apply,marg,Matrix.trace,diag_apply,turn,sliceA,of_apply,Prod.swap_prod_mk]

theorem split_marg {W : Op} (hw : W.IsHermitian) (i j : I3) :
    marg (W*W) i j = ∑ p, frob (sliceA W i p) (sliceA W j p) := by
  simp only [marg,of_apply,blocks_mul,trace_sum,frob,slice_h hw]
theorem defect_trace (W : Op) :
    (defect W).trace = W.trace ^ 2 - (W*W).trace := by
  rw [defect,trace_sub,trace_smul,marg_trace,marg_trace,smul_eq_mul,sq]

theorem square_h {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    (A*A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_mul,h.eq]
theorem turn_mul (A B : Op) : turn (A*B) = turn A * turn B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [turn,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Prod.swap_prod_mk]
  rw [Finset.sum_comm]
theorem turn_pt (A : Op) : rowPT (turn A) = (turn (rowPT A))ᵀ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rfl
theorem tr4_turn (A : Op) : tr4 (turn A) = tr4 A := by
  rw [tr4,← turn_mul,← turn_mul,turn_trace]; rfl
theorem tr4_pt_turn (A : Op) : tr4 (rowPT (turn A)) = tr4 (rowPT A) := by
  rw [turn_pt,tr4,← transpose_mul,← transpose_mul,trace_transpose]
  exact tr4_turn _
theorem normal_turn {W : Op} (hw : Normal W) : Normal (turn W) :=
  ⟨bp_turn hw.1,(turn_trace W).trans hw.2⟩
theorem purity_turn (W : Op) : purity (turn W) = purity W := by
  rw [purity,← turn_mul,turn_trace]; rfl
end
end Wave.Witness
#print axioms Wave.Witness.purity_bound
#print axioms Wave.Witness.tr4_pt_turn

