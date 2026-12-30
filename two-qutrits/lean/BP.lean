import Dual
import Cancel
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section
open Wave.Cube

theorem spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    A = ∑ i, (h.eigenvalues i) • ket (fun j => (h.eigenvectorUnitary : Matrix ι ι ℂ) j i) := by
  classical
  ext j k
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  have e0 : A = U * diagonal (fun i => (h.eigenvalues i:ℂ)) * Uᴴ := h.spectral_theorem
  have e := congrFun (congrFun e0 j) k
  rw [e,Matrix.mul_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [U,Matrix.mul_diagonal,conjTranspose_apply,ket,vecMulVec_apply,
    Matrix.smul_apply,Complex.real_smul,Pi.star_apply]
  ring

theorem bp_product {W : Op} (hw : BP W) {A B : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (W * (A ⊗ₖ B)).trace.re := by
  let e : I3 → Col := fun i j => (ha.isHermitian.eigenvectorUnitary : Mat) j i
  let f : I3 → Col := fun i j => (hb.isHermitian.eigenvectorUnitary : Mat) j i
  let a := ha.isHermitian.eigenvalues
  let b := hb.isHermitian.eigenvalues
  have eA : A = ∑ i, a i • ket (e i) := spectral_sum ha.isHermitian
  have eB : B = ∑ i, b i • ket (f i) := spectral_sum hb.isHermitian
  have E : A ⊗ₖ B = ∑ i, ∑ j, (a i * b j) • ket (tensorCol (e i) (f j)) := by
    rw [eA,eB]
    ext ⟨i,r⟩ ⟨j,s⟩
    simp only [kprod,kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
      Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [E]
  simp only [Matrix.mul_sum,trace_sum,Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.mul_smul,tr_real_scale,trace_form]
  exact mul_nonneg (mul_nonneg (ha.eigenvalues_nonneg _) (hb.eigenvalues_nonneg _)) (hw.2 _ _)

theorem bp_sep {W A : Op} (hw : BP W) (h : Sep A) : 0 ≤ (W*A).trace.re := by
  induction h with
  | product ha hb => exact bp_product hw ha hb
  | add _ _ u v =>
    rw [Matrix.mul_add,trace_add,Complex.add_re]
    exact add_nonneg u v
  | scale hz _ ih =>
    rw [Matrix.mul_smul,tr_real_scale]
    exact mul_nonneg hz ih

theorem bp_turn {W : Op} (hw : BP W) : BP (turn W) := by
  refine ⟨Matrix.IsHermitian.ext fun i j => hw.1.apply _ _,?_⟩
  intro x y
  have hh : turn (ket (tensorCol x y)) = ket (tensorCol y x) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [turn,ket,vecMulVec,tensorCol,mul_comm]
  have tr (A B : Op) : (turn A * B).trace = (A * turn B).trace := by
    have e : turn (turn A * B) = A * turn B := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp only [turn,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Prod.swap_prod_mk]
      rw [Finset.sum_comm]
    rw [← turn_trace (turn A * B),e]
  rw [← trace_form,tr,hh,trace_form]
  exact hw.2 _ _

def port (x : Col) : Matrix Idx I3 ℂ := Matrix.of fun i j =>
  if i.2=j then x i.1 else 0
def squeeze (W : Op) (x y : Col) : Mat := (port x)ᴴ * W * port y
def sliceA (W : Op) (i j : I3) : Mat := Matrix.of fun a b => W (i,a) (j,b)
def marg (W : Op) : Mat := Matrix.of fun i j => (sliceA W i j).trace
def wt (W : Op) (x : Col) : ℝ := (squeeze W x x).trace.re

theorem port_tensor (x y : Col) : port x *ᵥ y = tensorCol x y := by
  funext ⟨i,j⟩
  simp [port,Matrix.mulVec,dotProduct,tensorCol,ite_mul]

theorem squeeze_h {W : Op} (h : W.IsHermitian) (x y : Col) :
    (squeeze W x y)ᴴ = squeeze W y x := by
  rw [squeeze,squeeze,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]
theorem squeeze_pos {W : Op} (hw : BP W) (x : Col) : (squeeze W x x).PosSemidef := by
  refine positive_on_units (squeeze_h hw.1 _ _) fun y _ => ?_
  rw [trace_form,squeeze,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← Matrix.star_mulVec,
    port_tensor]
  exact hw.2 _ _

theorem squeeze_ent (W : Op) (x y : Col) (a b : I3) :
    squeeze W x y a b = ∑ i, ∑ j, star (x i) * W (i,a) (j,b) * y j := by
  simp [squeeze,port,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ),Finset.sum_mul]
  rw [Finset.sum_comm]

theorem squeeze_unit (W : Op) (i j : I3) :
    squeeze W (Pi.single i 1) (Pi.single j 1) = sliceA W i j := by
  ext a b
  simp [squeeze_ent,Pi.single_apply,ite_mul,mul_ite,sliceA,apply_ite (starRingEnd ℂ)]
theorem tr_squeeze (W : Op) (x y : Col) :
    (squeeze W x y).trace = star x ⬝ᵥ marg W *ᵥ y := by
  simp only [Matrix.trace,diag_apply,squeeze_ent,dotProduct,Pi.star_apply,Matrix.mulVec,marg,
    of_apply,sliceA,Finset.sum_mul,Finset.mul_sum]
  rw [reorder,reorder]
  exact Finset.sum_congr rfl fun _ _ => by
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem marg_trace (W : Op) : (marg W).trace = W.trace := by
  simp only [Matrix.trace,diag_apply,marg,sliceA,of_apply,Fintype.sum_prod_type]
theorem marg_h {W : Op} (hw : W.IsHermitian) : (marg W).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [marg,of_apply,← squeeze_unit,← trace_conjTranspose,squeeze_h hw]
theorem marg_pos {W : Op} (hw : BP W) : (marg W).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (marg_h hw.1) fun x => ?_
  rw [← tr_squeeze]
  exact (squeeze_pos hw x).trace_nonneg

theorem mv_rect {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℂ)
    (X : Matrix β β ℂ) (Y : Matrix α α ℂ) :
    (Y * (A * X * Aᴴ)).trace = (Aᴴ * Y * A * X).trace := by
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
end
end Wave.Witness
#print axioms Wave.Witness.bp_sep
#print axioms Wave.Witness.marg_pos

