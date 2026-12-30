import EvalTarget
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
def turn (A : Op) : Op := Matrix.of fun i j => A i.swap j.swap
theorem flip_sep {A : Op} (h : Sep A) : Sep (turn A) := by
  induction h with
  | product ha hb =>
    have he : ∀ A B : Mat, turn (A ⊗ₖ B) = B ⊗ₖ A := by
      intro A B
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [turn,mul_comm]
    rw [he]
    exact Sep.product hb ha
  | add _ _ u v => exact Sep.add u v
  | scale hz _ ih => exact Sep.scale hz ih

theorem turn_turn (A : Op) : turn (turn A) = A := by
  ext ⟨_,_⟩ ⟨_,_⟩
  rfl
theorem turn_add (A B : Op) : turn (A+B) = turn A + turn B := rfl
theorem turn_sub (A B : Op) : turn (A-B) = turn A - turn B := rfl
theorem turn_scale (z : ℂ) (A : Op) : turn (z • A) = z • turn A := rfl
theorem turn_one : turn 1 = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [turn,one_apply]
theorem turn_trace (A : Op) : (turn A).trace = A.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,turn,of_apply,Prod.swap_prod_mk]
  rw [Finset.sum_comm]

def reversed (X Y : XField) : Prop := ∀ i j a b, Y a b i j = - X i j a b
theorem reversed.symm {X Y : XField} (h : reversed X Y) : reversed Y X := by
  intro i j a b
  rw [h,neg_neg]
def lI (X : XField) (i j : I3) := if i=j then ∑ a, ∑ b, X a b * (X a b)ᴴ else (0:Mat)
def rI (X : XField) (i j : I3) := if i=j then ∑ a, ∑ b, (X a b)ᴴ * X a b else (0:Mat)
def nS (X : XField) (i j : I3) := ∑ c, normOp (X i c) (X j c)
def nC (X : XField) (i j : I3) := ∑ c, normOp (X c j) (X c i)
def rS (X : XField) (i j : I3) := ∑ c, (X j c)ᴴ * X i c
def lC (X : XField) (i j : I3) := ∑ c, X c j * (X c i)ᴴ
theorem reorder (f : I3 → I3 → I3 → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = (∑ k, ∑ i, ∑ j, f i j k) := by
  rw [Finset.sum_comm (f:=fun k i => ∑ j, f i j k)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
theorem left_tr {X Y : XField} (h : reversed X Y) (i j a b : I3) :
    lI X i j a b = nS Y a b i j := by
  unfold reversed at h
  by_cases he : i=j
  · simp only [lI,nS,normOp,if_pos he,Matrix.sum_apply,Matrix.smul_apply,one_apply,
      smul_eq_mul,mul_one,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,h,star_neg,
      neg_mul_neg]
    exact reorder (fun r s m => X r s a m * star (X r s b m))
  · simp [lI,nS,he,normOp,Matrix.sum_apply]
theorem right_tr {X Y : XField} (h : reversed X Y) (i j a b : I3) :
    rI X i j a b = nC Y a b i j := by
  unfold reversed at h
  by_cases he : i=j
  · simp only [rI,nC,normOp,if_pos he,Matrix.sum_apply,Matrix.smul_apply,one_apply,
      smul_eq_mul,mul_one,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,h,star_neg,
      neg_mul_neg]
    rw [reorder]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp [rI,nC,he,normOp,Matrix.sum_apply]
theorem cross_tr {X Y : XField} (h : reversed X Y) (i j a b : I3) :
    rS X i j a b = lC Y a b i j := by
  unfold reversed at h
  simp only [rS,lC,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,h,star_neg,neg_mul_neg]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem corr_exp (X : Coord) (i j a b : I3) :
    correction X (i,a) (j,b) =
      24*lI (xx X) i j a b + 12*rI (xx X) i j a b - 24*nS (xx X) i j a b -
        12*nC (xx X) i j a b + 27*rS (xx X) i j a b - 27*lC (xx X) i j a b := by
  simp only [correction,anti,of_apply,ev_add,ev_sub,ev_smul,apply_ite (ev X),ev_zero,
    betaK,deltaK,alphaK,sum3_eq,ev_sum,ev_l,ev_r,ev_n,lI,rI,nS,nC,rS,lC,xx]
  by_cases hi : i=j <;> simp only [if_pos,hi,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply] <;>
    norm_num [zsmul_eq_mul]
theorem cancellation {X Y : Coord} (h : reversed (xx X) (xx Y)) :
    correction X + turn (correction Y) = 0 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.add_apply,turn,of_apply,Prod.swap_prod_mk,Prod.swap_prod_mk,corr_exp,corr_exp,
    left_tr h,right_tr h,cross_tr h,left_tr h.symm,right_tr h.symm,cross_tr h.symm,Matrix.zero_apply]
  ring
end
end Wave.Cube
#print axioms Wave.Cube.cancellation
