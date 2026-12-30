import Quantitative

/-! A finite padded comparison. The extra private summand retains the old output word. -/
noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

abbrev Extra (B : Type) := B ⊕ Label × B

def branch (C D : Op (Label × B)) (i : Label) :
    Matrix (Label × B) (Label × Extra B) ℂ :=
  fun k p => Sum.elim (fun b => C k (p.1,b)) (fun l => if p.1 = i then D k l else 0) p.2

omit [DecidableEq B] in
theorem branch_gram (C D : Op (Label × B)) (i : Label) :
    branch C D i * (branch C D i)ᴴ = C * Cᴴ + D * Dᴴ := by
  ext k l
  simp only [Matrix.mul_apply,conjTranspose_apply,branch,Fintype.sum_prod_type,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply,
    Finset.sum_add_distrib, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul,mul_zero,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def slice (X : State A B) (i : Label) : Matrix A (Label × B) ℂ :=
  fun a k => X (i,a) k

omit [Fintype A] [DecidableEq B] in
theorem read_branch (X : State A B) (C D : Op (Label × B)) (i : Label) :
    read (X * branch C D i) = fromCols (read (X*C)) (slice (X*D) i) := by
  ext a b
  cases b with
  | inl b => simp [read, Matrix.mul_apply,branch]
  | inr k =>
    simp only [read, Matrix.mul_apply,branch,Sum.elim_inr, mul_ite,mul_zero,
      ← Finset.ite_sum_zero, Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl

omit [DecidableEq B] in
theorem slice_mass (X : State A B) : ∑ i, mass (slice X i) = mass X := by
  simp only [mass,trace,diag,Fintype.sum_prod_type,Matrix.mul_apply,conjTranspose_apply,
    slice,Complex.re_sum]

omit [DecidableEq B] in
theorem mass_cols {C : Type} [Fintype C] (M : Matrix A B ℂ) (N : Matrix A C ℂ) :
    mass (fromCols M N) = mass M + mass N := by
  simp only [mass, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
    trace_add, Complex.add_re]

theorem split_gram (P : Op (Label × B)) (p : Projection P) (i : Label)
    {r u : ℝ} (hu : u^2 = 2*r - r^2) :
    let V := branch (1 - r • P) (u • P) i
    V * Vᴴ = 1 := by
  dsimp only
  rw [branch_gram, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial,
    p.herm, conjTranspose_smul, star_trivial, p.herm, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, p.idem, smul_smul, smul_smul, ← sq, ← sq, hu, sub_smul, mul_smul,
    two_smul]
  abel

def embed (B : Type) [Fintype B] [DecidableEq B] :
    Matrix (Label × B) (Label × Extra B) ℂ := branch 1 0 0

theorem implement (P : Op (Label × B)) (p : Projection P) (i : Label)
    {r u : ℝ} (hu : u^2 = 2*r - r^2) :
    ∃ V : Op (Label × Extra B), V ∈ unitaryGroup (Label × Extra B) ℂ ∧
      embed B * V = branch (1-r • P) (u • P) i := by
  apply right_unitary
  rw [split_gram P p i hu,embed,branch_gram]
  simp

theorem split_score (X : State A B) (P : Op (Label × B)) (i : Label) (r u : ℝ) :
    mass (read (X * branch (1-r • P) (u • P) i)) =
      mass (read X) - 2*r*pairing (insert (read X)) (X*P) +
      r^2*mass (read (X*P)) + u^2*mass (slice (X*P) i) := by
  have h : read (r • (X*P)) = r • read (X*P) := by
    ext a b
    simp [read,Finset.smul_sum]
  have hs : slice (u • (X*P)) i = u • slice (X*P) i := rfl
  rw [read_branch, mass_cols, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_smul, hs, read_sub, h, minus, scaleP, scaleM, scaleM, ← adjoint]
  ring

end Clone2.Bell
