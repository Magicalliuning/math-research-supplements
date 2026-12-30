import Rank

/-! The endpoint Bell contraction, before normalization, on the physical state. -/
noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]

abbrev State (A B : Type) := Matrix (Label × A) (Label × B) ℂ

def read (X : State A B) : Matrix A B ℂ := fun a b => ∑ i : Label, X (i,a) (i,b)

def insert (Z : Matrix A B ℂ) : State A B :=
  fun ia jb => if ia.1 = jb.1 then Z ia.2 jb.2 else 0

omit [Fintype A] [Fintype B] in
theorem read_add (X D : State A B) : read (X+D) = read X + read D := by
  ext a b
  simp [read,Finset.sum_add_distrib]

omit [Fintype A] [Fintype B] in
theorem read_sub (X D : State A B) : read (X-D) = read X - read D := by
  ext a b
  simp [read,Finset.sum_sub_distrib]

omit [Fintype A] [Fintype B] in
theorem read_smul (r : ℂ) (D : State A B) : read (r • D) = r • read D := by
  ext a b
  simp [read,Finset.mul_sum]

theorem adjoint (Y : Matrix A B ℂ) (X : State A B) :
    pairing Y (read X) = pairing (insert Y) X := by
  simp only [pairing,trace,diag,Matrix.mul_apply,conjTranspose_apply,read,insert,
    Fintype.sum_prod_type, Finset.mul_sum]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply congrArg Complex.re
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem right_projection (Y X : Matrix A B ℂ) (P : Op B) (p : Projection P) :
    pairing Y (X * P) = pairing (Y * P) X := by
  rw [pairing,pairing,conjTranspose_mul,p.herm,← Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc]

theorem scaleM (r : ℝ) (X : Matrix A B ℂ) : mass (r • X) = r^2 * mass X := by
  simp only [mass, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem scaleP (r : ℝ) (X Y : Matrix A B ℂ) :
    pairing X (r • Y) = r * pairing X Y := by
  simp only [pairing, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem plus (X Y : Matrix A B ℂ) : mass (X+Y) = mass X + mass Y + 2 * pairing X Y := by
  rw [← pairing_self, pairing, conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, trace_add, trace_add, trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
  change pairing X X + pairing X Y + (pairing Y X + pairing Y Y) = _
  rw [pairing_self, pairing_self, pairing_symm Y X]
  ring

theorem minus (X Y : Matrix A B ℂ) : mass (X-Y) = mass X + mass Y - 2 * pairing X Y := by
  rw [← pairing_self, pairing, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
  change pairing X X - pairing X Y - (pairing Y X - pairing Y Y) = _
  rw [pairing_self, pairing_self, pairing_symm Y X]
  ring

theorem mnn (X : Matrix A B ℂ) : 0 ≤ mass X :=
  Complex.re_le_re (posSemidef_self_mul_conjTranspose X).trace_nonneg

theorem nonpos (M : Matrix A B ℂ) (h : mass M ≤ 0) : M = 0 := by
  have hp := posSemidef_self_mul_conjTranspose M
  have he := Complex.le_def.mp hp.trace_nonneg
  have hz : (M*Mᴴ).trace = 0 := Complex.ext (le_antisymm h he.1) he.2.symm
  exact self_mul_conjTranspose_eq_zero.mp (hp.trace_eq_zero_iff.mp hz)

def rest (L : J → State A B →ₗ[ℝ] State A B) (X : State A B) := ∑ j, mass (L j X)

theorem midpoint (L : J → State A B →ₗ[ℝ] State A B) (X D : State A B) :
    2 * rest L X ≤ rest L (X + D) + rest L (X - D) := by
  simp only [rest, map_add, map_sub, plus, minus, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by linarith only [mnn (L j D)]

end Clone2.Bell
