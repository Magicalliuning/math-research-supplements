import physical.Unify

/-!
# Shared Helpers for Exact Gaussian-Rational `d = (1, 1)` Obstruction Witnesses

Provides:
1. Lightweight Gaussian integer arithmetic `GI` with fast kernel reduction and ring hom `GI.toC`.
2. Generic `4 × 4` Cayley unitarity lemma: skew-Hermitian `K`, `P = h I + K`, `Q = h I - K`,
   invertible `P` witnessed by `P * R = d • 1` with `d ≠ 0` ⇒ `U = P⁻¹ * Q` is unitary and
   satisfies `U = d⁻¹ • W` whenever `P * W = d • Q`.
3. Exact `dA = dB = 1` correspondence between `4 × 4` matrices `(W, X, Y, Z)` on `Fin 4` and
   `Clone2.Physical` strategies `(U, V)` on `Reg 1`, giving closed-form expressions for
   `Emat`, `Bmat`, `Mmat`, and `Gmat - 4 • 1`.
4. Spectral moment identities for `spectralLawPt` (degree 2 and degree 3 polynomials).
5. `L¹` (no-sqrt) Gershgorin PSD criterion for negative-control upper bounds `Gmat - 4 • 1 ≤ c • 1`.
6. Cubic root enclosure `5197 / 1000 < s < 5198 / 1000` and direct degree-2 / degree-3
   obstruction constructors connected to `Clone2.Normal.cycle`, `Clone2.Normal.three`, and
   `Clone2.Physical.PhysPairs s`.
-/

noncomputable section
namespace Clone2.WitnessK3

open Matrix Set Polynomial
open Clone2.Duality Clone2.Normal
open Clone2.Physical hiding Pt
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace

abbrev Pt := Clone2.Duality.Phase.Point

/-! ### 1. Lightweight Gaussian integers for fast kernel verification -/

@[ext]
structure GI where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace GI

def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GI) : GI := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GI) : GI := ⟨-a.re, -a.im⟩
def conj (a : GI) : GI := ⟨a.re, -a.im⟩
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def normSq (a : GI) : ℤ := a.re * a.re + a.im * a.im
def ofInt (n : ℤ) : GI := ⟨n, 0⟩
def smulInt (n : ℤ) (a : GI) : GI := ⟨n * a.re, n * a.im⟩
def l1 (a : GI) : ℤ := a.re.natAbs + a.im.natAbs

instance : Zero GI := ⟨zero⟩
instance : One GI := ⟨one⟩
instance : Add GI := ⟨add⟩
instance : Sub GI := ⟨sub⟩
instance : Neg GI := ⟨neg⟩
instance : Mul GI := ⟨mul⟩

def toC (a : GI) : ℂ := ⟨(a.re : ℝ), (a.im : ℝ)⟩

@[simp] theorem toC_zero : toC 0 = 0 := by
  change toC ⟨0, 0⟩ = 0; apply Complex.ext <;> simp [toC]

@[simp] theorem toC_one : toC 1 = 1 := by
  change toC ⟨1, 0⟩ = 1; apply Complex.ext <;> simp [toC]

@[simp] theorem toC_add (a b : GI) : toC (a + b) = toC a + toC b := by
  change toC ⟨a.re + b.re, a.im + b.im⟩ = toC a + toC b; apply Complex.ext <;> simp [toC]

@[simp] theorem toC_sub (a b : GI) : toC (a - b) = toC a - toC b := by
  change toC ⟨a.re - b.re, a.im - b.im⟩ = toC a - toC b; apply Complex.ext <;> simp [toC]

@[simp] theorem toC_neg (a : GI) : toC (-a) = -toC a := by
  change toC ⟨-a.re, -a.im⟩ = -toC a; apply Complex.ext <;> simp [toC]

@[simp] theorem toC_conj (a : GI) : toC (conj a) = star (toC a) := by
  apply Complex.ext <;> simp [toC, conj]

@[simp] theorem toC_mul (a b : GI) : toC (a * b) = toC a * toC b := by
  change toC ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩ = toC a * toC b
  apply Complex.ext <;> simp [toC]

@[simp] theorem toC_ofInt (n : ℤ) : toC (ofInt n) = (n : ℂ) := by
  apply Complex.ext <;> simp [toC, ofInt]

@[simp] theorem toC_smulInt (n : ℤ) (a : GI) : toC (smulInt n a) = (n : ℂ) * toC a := by
  apply Complex.ext <;> simp [toC, smulInt]

theorem toC_mul_conj (a : GI) : toC a * star (toC a) = ((a.normSq : ℤ) : ℂ) := by
  rw [← toC_conj, ← toC_mul]
  change toC ⟨a.re * a.re - a.im * (-a.im), a.re * (-a.im) + a.im * a.re⟩ = ((a.normSq : ℤ) : ℂ)
  apply Complex.ext <;> simp [toC, normSq] <;> ring

theorem toC_conj_mul (a : GI) : star (toC a) * toC a = ((a.normSq : ℤ) : ℂ) := by
  rw [mul_comm, toC_mul_conj]

theorem toC_re (a : GI) : (toC a).re = (a.re : ℝ) := rfl
theorem toC_im (a : GI) : (toC a).im = (a.im : ℝ) := rfl

theorem toC_ne_zero_of_ne {a : GI} (h : a ≠ 0) : toC a ≠ 0 := by
  intro hz
  apply h
  have hr : (a.re : ℝ) = 0 := congrArg Complex.re hz
  have hi : (a.im : ℝ) = 0 := congrArg Complex.im hz
  exact GI.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

theorem norm_toC_le_l1 (a : GI) : ‖toC a‖ ≤ (a.l1 : ℝ) := by
  have h1 : ‖toC a‖ ≤ |(toC a).re| + |(toC a).im| := Complex.norm_le_abs_re_add_abs_im (toC a)
  have h2 : |(toC a).re| + |(toC a).im| = (a.l1 : ℝ) := by
    simp only [toC_re, toC_im, l1, Int.cast_add, Int.cast_natCast]
    have ha : |(a.re : ℝ)| = ((a.re.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    have hb : |(a.im : ℝ)| = ((a.im.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    rw [ha, hb]
  linarith

def sum4 (f : Fin 4 → GI) : GI := f 0 + f 1 + f 2 + f 3

theorem toC_sum4 (f : Fin 4 → GI) : toC (sum4 f) = ∑ i : Fin 4, toC (f i) := by
  simp only [sum4, toC_add, Fin.sum_univ_four]

def sum16 (f : Fin 16 → GI) : GI :=
  sum4 (fun i => sum4 (fun j => f ⟨4 * i.val + j.val, by omega⟩))

def sum16Int (f : Fin 16 → ℤ) : ℤ :=
  let s4 (g : Fin 4 → ℤ) : ℤ := g 0 + g 1 + g 2 + g 3
  s4 (fun i => s4 (fun j => f ⟨4 * i.val + j.val, by omega⟩))

private def fin4ProdEquivFin16 : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)
  left_inv p := by rcases p with ⟨a, b⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv k := by apply Fin.ext; dsimp; omega

theorem toC_sum16 (f : Fin 16 → GI) : toC (sum16 f) = ∑ k : Fin 16, toC (f k) := by
  unfold sum16
  rw [toC_sum4]
  simp_rw [toC_sum4]
  exact (Fintype.sum_prod_type (fun p : Fin 4 × Fin 4 => toC (f (fin4ProdEquivFin16 p)))).symm.trans
    (Equiv.sum_comp fin4ProdEquivFin16 (fun k => toC (f k)))

theorem sum16Int_eq (f : Fin 16 → ℤ) : (sum16Int f : ℝ) = ∑ k : Fin 16, (f k : ℝ) := by
  have hsum : sum16Int f = ∑ i : Fin 4, ∑ j : Fin 4, f (fin4ProdEquivFin16 (i, j)) := by
    simp only [sum16Int, Fin.sum_univ_four, fin4ProdEquivFin16, Equiv.coe_fn_mk]
  rw [hsum]
  push_cast
  exact (Fintype.sum_prod_type (fun p : Fin 4 × Fin 4 => (f (fin4ProdEquivFin16 p) : ℝ))).symm.trans
    (Equiv.sum_comp fin4ProdEquivFin16 (fun k => (f k : ℝ)))

def mat4Mul (A B : Fin 4 → Fin 4 → GI) : Fin 4 → Fin 4 → GI :=
  fun i j => sum4 (fun k => A i k * B k j)

def mat4ToC (A : Fin 4 → Fin 4 → GI) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => toC (A i j)

def mat4ConjT (A : Fin 4 → Fin 4 → GI) : Fin 4 → Fin 4 → GI :=
  fun i j => conj (A j i)

def mat4Scale (d : GI) (A : Fin 4 → Fin 4 → GI) : Fin 4 → Fin 4 → GI :=
  fun i j => d * A i j

def mat4Id : Fin 4 → Fin 4 → GI :=
  fun i j => if i = j then 1 else 0

theorem mat4ToC_mul (A B : Fin 4 → Fin 4 → GI) :
    mat4ToC (mat4Mul A B) = mat4ToC A * mat4ToC B := by
  ext i j
  simp only [mat4ToC, mat4Mul, Matrix.mul_apply, toC_sum4, toC_mul]

theorem mat4ToC_conjT (A : Fin 4 → Fin 4 → GI) :
    mat4ToC (mat4ConjT A) = (mat4ToC A)ᴴ := by
  ext i j
  simp only [mat4ToC, mat4ConjT, conjTranspose_apply, toC_conj]

theorem mat4ToC_scale (d : GI) (A : Fin 4 → Fin 4 → GI) :
    mat4ToC (mat4Scale d A) = toC d • mat4ToC A := by
  ext i j
  simp only [mat4ToC, mat4Scale, Matrix.smul_apply, smul_eq_mul, toC_mul]

theorem mat4ToC_id : mat4ToC mat4Id = 1 := by
  ext i j
  simp only [mat4ToC, mat4Id, Matrix.one_apply]
  split_ifs <;> simp

def vec4ToC (v : Fin 4 → GI) : Fin 4 → ℂ := fun i => toC (v i)

def mat4Vec (A : Fin 4 → Fin 4 → GI) (v : Fin 4 → GI) : Fin 4 → GI :=
  fun i => sum4 (fun j => A i j * v j)

def dot4 (u v : Fin 4 → GI) : GI := sum4 (fun i => conj (u i) * v i)

theorem dot4_toC (u v : Fin 4 → GI) :
    toC (dot4 u v) = ∑ i : Fin 4, star (toC (u i)) * toC (v i) := by
  simp only [dot4, toC_sum4, toC_mul, toC_conj]

theorem mat4Vec_toC (A : Fin 4 → Fin 4 → GI) (v : Fin 4 → GI) :
    vec4ToC (mat4Vec A v) = (mat4ToC A).mulVec (vec4ToC v) := by
  ext i
  simp only [vec4ToC, mat4Vec, mat4ToC, mulVec, dotProduct, toC_sum4, toC_mul]

def mat16Mul (A B : Fin 16 → Fin 16 → GI) : Fin 16 → Fin 16 → GI :=
  fun i j => sum16 (fun k => A i k * B k j)

def mat16ToC (A : Fin 16 → Fin 16 → GI) : Matrix (Fin 16) (Fin 16) ℂ :=
  fun i j => toC (A i j)

theorem mat16ToC_mul (A B : Fin 16 → Fin 16 → GI) :
    mat16ToC (mat16Mul A B) = mat16ToC A * mat16ToC B := by
  ext i j
  simp only [mat16ToC, mat16Mul, Matrix.mul_apply, toC_sum16, toC_mul]

def mat16ConjT (A : Fin 16 → Fin 16 → GI) : Fin 16 → Fin 16 → GI :=
  fun i j => conj (A j i)

theorem mat16ToC_conjT (A : Fin 16 → Fin 16 → GI) :
    mat16ToC (mat16ConjT A) = (mat16ToC A)ᴴ := by
  ext i j
  simp only [mat16ToC, mat16ConjT, conjTranspose_apply, toC_conj]

end GI

/-! ### 2. Generic Cayley transform unitarity and exact rational witness lemma -/

theorem cayley_unitary_of_int (h : ℤ) (K R W : Fin 4 → Fin 4 → GI) (d : GI)
    (hskew : ∀ i j : Fin 4, K i j = -(GI.conj (K j i)))
    (hd : d ≠ 0)
    (hinv : GI.mat4Mul (fun i j => (if i = j then GI.ofInt h else 0) + K i j) R =
      GI.mat4Scale d GI.mat4Id)
    (hW : GI.mat4Mul (fun i j => (if i = j then GI.ofInt h else 0) + K i j) W =
      GI.mat4Scale d (fun i j => (if i = j then GI.ofInt h else 0) - K i j)) :
    let U : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d)⁻¹ • GI.mat4ToC W
    U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro U
  let Pgi : Fin 4 → Fin 4 → GI := fun i j => (if i = j then GI.ofInt h else 0) + K i j
  let Qgi : Fin 4 → Fin 4 → GI := fun i j => (if i = j then GI.ofInt h else 0) - K i j
  let P : Matrix (Fin 4) (Fin 4) ℂ := GI.mat4ToC Pgi
  let Q : Matrix (Fin 4) (Fin 4) ℂ := GI.mat4ToC Qgi
  have hP_herm : Pᴴ = Q := by
    ext i j
    simp only [P, Q, Pgi, Qgi, GI.mat4ToC, conjTranspose_apply, GI.toC_add, GI.toC_sub]
    have hsk : GI.toC (K j i) = -star (GI.toC (K i j)) := by
      have := congrArg GI.toC (hskew j i)
      simpa using this
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, GI.toC_ofInt, star_add, Complex.star_def, map_intCast, ← Complex.star_def]
      conv_lhs => rw [hsk]
      rw [star_neg, star_star]; ring
    · rw [if_neg (Ne.symm hij), if_neg hij, GI.toC_zero, zero_add, zero_sub, hsk, star_neg,
          star_star]
  have hQ_herm : Qᴴ = P := by rw [← hP_herm, Matrix.conjTranspose_conjTranspose]
  have hcomm : P * Q = Q * P := by
    let Kc : Matrix (Fin 4) (Fin 4) ℂ := GI.mat4ToC K
    have hPe : P = (h : ℂ) • 1 + Kc := by
      ext i j; simp only [P, Pgi, Kc, GI.mat4ToC, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, GI.toC_add]; split_ifs <;> simp
    have hQe : Q = (h : ℂ) • 1 - Kc := by
      ext i j; simp only [Q, Qgi, Kc, GI.mat4ToC, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, GI.toC_sub]; split_ifs <;> simp
    rw [hPe, hQe]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub]
    abel
  have hdc : GI.toC d ≠ 0 := GI.toC_ne_zero_of_ne hd
  have hPR : P * ((GI.toC d)⁻¹ • GI.mat4ToC R) = 1 := by
    have h1 := congrArg GI.mat4ToC hinv
    rw [GI.mat4ToC_mul, GI.mat4ToC_scale, GI.mat4ToC_id] at h1
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hdc, one_smul]
  have hRP : ((GI.toC d)⁻¹ • GI.mat4ToC R) * P = 1 := mul_eq_one_comm.mp hPR
  have hPU : P * U = Q := by
    have h1 := congrArg GI.mat4ToC hW
    rw [GI.mat4ToC_mul, GI.mat4ToC_scale] at h1
    dsimp [U]
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hdc, one_smul]
  have hUUh : P * (U * Uᴴ) * Q = P * Q := by
    calc P * (U * Uᴴ) * Q
        = (P * U) * (Uᴴ * Pᴴ) := by rw [hP_herm]; simp only [Matrix.mul_assoc]
      _ = Q * (P * U)ᴴ := by rw [← conjTranspose_mul, hPU]
      _ = Q * Qᴴ := by rw [hPU]
      _ = Q * P := by rw [hQ_herm]
      _ = P * Q := hcomm.symm
  have hQinv_r : Q * ((GI.toC d)⁻¹ • GI.mat4ToC R)ᴴ = 1 := by
    have h := congrArg conjTranspose hRP
    simpa [conjTranspose_mul, hP_herm] using h
  have hUUh_one : U * Uᴴ = 1 := by
    have h1 : ((GI.toC d)⁻¹ • GI.mat4ToC R) * (P * (U * Uᴴ) * Q) *
        ((GI.toC d)⁻¹ • GI.mat4ToC R)ᴴ =
        ((GI.toC d)⁻¹ • GI.mat4ToC R) * (P * Q) *
        ((GI.toC d)⁻¹ • GI.mat4ToC R)ᴴ := by rw [hUUh]
    calc U * Uᴴ
        = (((GI.toC d)⁻¹ • GI.mat4ToC R) * P) * (U * Uᴴ) *
            (Q * ((GI.toC d)⁻¹ • GI.mat4ToC R)ᴴ) := by rw [hRP, hQinv_r, Matrix.one_mul, Matrix.mul_one]
      _ = ((GI.toC d)⁻¹ • GI.mat4ToC R) * (P * (U * Uᴴ) * Q) *
            ((GI.toC d)⁻¹ • GI.mat4ToC R)ᴴ := by simp only [Matrix.mul_assoc]
      _ = ((GI.toC d)⁻¹ • GI.mat4ToC R) * (P * Q) *
            ((GI.toC d)⁻¹ • GI.mat4ToC R)ᴴ := h1
      _ = (((GI.toC d)⁻¹ • GI.mat4ToC R) * P) *
            (Q * ((GI.toC d)⁻¹ • GI.mat4ToC R)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRP, hQinv_r, Matrix.one_mul]
  rw [Matrix.mem_unitaryGroup_iff]
  rwa [star_eq_conjTranspose]

/-! ### 3. Exact `dA = dB = 1` mapping between `Fin 4` and `Reg 1` -/

def fin4EquivReg1 : Fin 4 ≃ Reg 1 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩, 0)
  invFun r := ⟨2 * r.1.val + r.2.1.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by
    rcases r with ⟨a, b, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases e <;> rfl

def fin4EquivFree1 : Fin 4 ≃ FreeIdx 1 1 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩, 0, 0)
  invFun f := ⟨2 * f.1.val + f.2.1.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv f := by
    rcases f with ⟨a, b, e1, e2⟩
    fin_cases a <;> fin_cases b <;> fin_cases e1 <;> fin_cases e2 <;> rfl

def liftReg1 (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Reg 1) (Reg 1) ℂ :=
  Matrix.reindex fin4EquivReg1 fin4EquivReg1 M

theorem liftReg1_unitary {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    liftReg1 M ∈ Matrix.unitaryGroup (Reg 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  rw [star_eq_conjTranspose] at hM ⊢
  unfold liftReg1
  rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, hM]
  ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]

def swap4 : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if i = ⟨2 * (j.val % 2) + j.val / 2, by omega⟩ then 1 else 0

theorem swap4_unitary : swap4 ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [swap4, Fin.sum_univ_four, conjTranspose_apply]

theorem mul_swap4_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (M * swap4) i j = M i ⟨2 * (j.val % 2) + j.val / 2, by omega⟩ := by
  rw [Matrix.mul_apply]
  fin_cases j <;> simp [swap4, Fin.sum_univ_four]

/-- Assemble a `dA = dB = 1` strategy from four `Fin 4` unitaries `(W, X, Y, Z)` matching
    the convention of `search_r2/core_cloning.py`. -/
def stratU (W _X Y _Z : Matrix (Fin 4) (Fin 4) ℂ) : Challenge → Matrix (Reg 1) (Reg 1) ℂ
  | (0, 0) => 1
  | (1, 1) => 1
  | (0, 1) => liftReg1 Wᴴ
  | (1, 0) => liftReg1 (swap4 * Yᴴ)

def stratV (_W X _Y Z : Matrix (Fin 4) (Fin 4) ℂ) : Challenge → Matrix (Reg 1) (Reg 1) ℂ
  | (0, 0) => 1
  | (1, 1) => 1
  | (0, 1) => liftReg1 (swap4 * Xᴴ)
  | (1, 0) => liftReg1 Zᴴ

private theorem swap4_herm : swap4ᴴ = swap4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap4, conjTranspose_apply]

private theorem liftReg1_conjTranspose (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (liftReg1 M)ᴴ = liftReg1 Mᴴ := by
  unfold liftReg1; exact Matrix.conjTranspose_reindex _ _ _

private theorem unitary_conjTranspose_mem {K : Type*} [Fintype K] [DecidableEq K]
    {M : Matrix K K ℂ} (hM : M ∈ Matrix.unitaryGroup K ℂ) :
    Mᴴ ∈ Matrix.unitaryGroup K ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa [star_eq_conjTranspose] using hM

theorem stratU_unitary {W X Y Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hY : Y ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    ∀ x, stratU W X Y Z x ∈ Matrix.unitaryGroup (Reg 1) ℂ := by
  rintro ⟨x1, x2⟩
  fin_cases x1 <;> fin_cases x2
  · exact one_mem _
  · exact liftReg1_unitary (unitary_conjTranspose_mem hW)
  · exact liftReg1_unitary (mul_mem swap4_unitary (unitary_conjTranspose_mem hY))
  · exact one_mem _

theorem stratV_unitary {W X Y Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    ∀ x, stratV W X Y Z x ∈ Matrix.unitaryGroup (Reg 1) ℂ := by
  rintro ⟨x1, x2⟩
  fin_cases x1 <;> fin_cases x2
  · exact one_mem _
  · exact liftReg1_unitary (mul_mem swap4_unitary (unitary_conjTranspose_mem hX))
  · exact liftReg1_unitary (unitary_conjTranspose_mem hZ)
  · exact one_mem _

/-- Helper: `Cmat` entry evaluated directly in terms of `U` and `V` via `insEmb`. -/
private theorem Cmat_apply_eq {U V} (x : Challenge) (i : Idx 1 1) (f : FreeIdx 1 1) :
    Cmat U V x i f = (U x)ᴴ i.2.1 (insEmb x i.1 f).2.1 * (V x)ᴴ i.2.2 (insEmb x i.1 f).2.2 := by
  rw [Cmat, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · rw [Finset.sum_eq_single (insEmb x i.1 f).2]
    · have heq : (i.1, (insEmb x i.1 f).2) = insEmb x i.1 f := Prod.ext (insEmb_fst x i.1 f).symm rfl
      rw [respOp_conjTranspose, respOp, insK]
      simp only [heq, ↓reduceIte, one_mul, mul_one]
    · intro p _ hp
      have hne : (i.1, p) ≠ insEmb x i.1 f := fun h => hp (congrArg Prod.snd h)
      simp [insK, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [respOp_conjTranspose, respOp, hr, Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Index packing `p = 2 * a + b` on `Fin 2 × Fin 2` into `Fin 4`. -/
def pair4 (a b : Fin 2) : Fin 4 := ⟨2 * a.val + b.val, by omega⟩

private theorem insEmb_00_A (r : Fin 2 × Fin 2) (p : Fin 4) :
    fin4EquivReg1.symm (insEmb (0, 0) r (fin4EquivFree1 p)).2.1 = pair4 r.1 r.2 := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases p <;> decide
private theorem insEmb_00_B (r : Fin 2 × Fin 2) (p : Fin 4) :
    fin4EquivReg1.symm (insEmb (0, 0) r (fin4EquivFree1 p)).2.2 = p := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases p <;> decide
private theorem insEmb_11_A (r : Fin 2 × Fin 2) (p : Fin 4) :
    fin4EquivReg1.symm (insEmb (1, 1) r (fin4EquivFree1 p)).2.1 = p := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases p <;> decide
private theorem insEmb_11_B (r : Fin 2 × Fin 2) (p : Fin 4) :
    fin4EquivReg1.symm (insEmb (1, 1) r (fin4EquivFree1 p)).2.2 = pair4 r.1 r.2 := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases p <;> decide
private theorem insEmb_01_A (r : Fin 2 × Fin 2) (q : Fin 4) :
    fin4EquivReg1.symm (insEmb (0, 1) r (fin4EquivFree1 q)).2.1 =
      pair4 r.1 ⟨q.val / 2, by omega⟩ := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases q <;> decide
private theorem insEmb_01_B (r : Fin 2 × Fin 2) (q : Fin 4) :
    fin4EquivReg1.symm (insEmb (0, 1) r (fin4EquivFree1 q)).2.2 =
      pair4 ⟨q.val % 2, by omega⟩ r.2 := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases q <;> decide
private theorem insEmb_10_A (r : Fin 2 × Fin 2) (q : Fin 4) :
    fin4EquivReg1.symm (insEmb (1, 0) r (fin4EquivFree1 q)).2.1 =
      pair4 ⟨q.val / 2, by omega⟩ r.2 := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases q <;> decide
private theorem insEmb_10_B (r : Fin 2 × Fin 2) (q : Fin 4) :
    fin4EquivReg1.symm (insEmb (1, 0) r (fin4EquivFree1 q)).2.2 =
      pair4 r.1 ⟨q.val % 2, by omega⟩ := by
  rcases r with ⟨r0, r1⟩; fin_cases r0 <;> fin_cases r1 <;> fin_cases q <;> decide
private theorem swap4_pair4 (a b : Fin 2) :
    (⟨2 * ((pair4 a b).val % 2) + (pair4 a b).val / 2, by omega⟩ : Fin 4) = pair4 b a := by
  fin_cases a <;> fin_cases b <;> decide

private theorem Cmat_strat_00 (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) :
    Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 0) = insK (0, 0) := by
  rw [Cmat, stratU, stratV, respOp_one, conjTranspose_one, Matrix.one_mul]
private theorem Cmat_strat_11 (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) :
    Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 1) = insK (1, 1) := by
  rw [Cmat, stratU, stratV, respOp_one, conjTranspose_one, Matrix.one_mul]
private theorem Cmat_strat_01_apply (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ)
    (r : Fin 2 × Fin 2) (a b : Reg 1) (q : Fin 4) :
    Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1) (r, a, b) (fin4EquivFree1 q) =
      W (fin4EquivReg1.symm a) (pair4 r.1 ⟨q.val / 2, by omega⟩) *
      X (fin4EquivReg1.symm b) (pair4 r.2 ⟨q.val % 2, by omega⟩) := by
  rw [Cmat_apply_eq, stratU, stratV, liftReg1_conjTranspose, liftReg1_conjTranspose,
      conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, swap4_herm]
  simp only [liftReg1, Matrix.reindex_apply, Matrix.submatrix_apply, mul_swap4_apply,
    insEmb_01_A, insEmb_01_B, swap4_pair4]
private theorem Cmat_strat_10_apply (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ)
    (r : Fin 2 × Fin 2) (a b : Reg 1) (q : Fin 4) :
    Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0) (r, a, b) (fin4EquivFree1 q) =
      Y (fin4EquivReg1.symm a) (pair4 r.2 ⟨q.val / 2, by omega⟩) *
      Z (fin4EquivReg1.symm b) (pair4 r.1 ⟨q.val % 2, by omega⟩) := by
  rw [Cmat_apply_eq, stratU, stratV, liftReg1_conjTranspose, liftReg1_conjTranspose,
      conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, swap4_herm]
  simp only [liftReg1, Matrix.reindex_apply, Matrix.submatrix_apply, mul_swap4_apply,
    insEmb_10_A, insEmb_10_B, swap4_pair4]

/-- Exact formula for `C₀₁ᴴ C₀₀` in `Fin 4` coordinates. -/
theorem block_B00_eq (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (q p : Fin 4) :
    ((Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1))ᴴ *
      Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 0)) (fin4EquivFree1 q) (fin4EquivFree1 p) =
    ∑ r : Fin 4, star (W r (pair4 ⟨q.val / 2, by omega⟩ ⟨r.val / 2, by omega⟩ |>
      fun _ => pair4 ⟨r.val / 2, by omega⟩ ⟨q.val / 2, by omega⟩)) *
      star (X p (pair4 ⟨r.val % 2, by omega⟩ ⟨q.val % 2, by omega⟩)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin 2 × Fin 2,
      (∑ ab : Reg 1 × Reg 1,
        (Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1))ᴴ (fin4EquivFree1 q) (r, ab) *
        Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 0) (r, ab) (fin4EquivFree1 p)) =
      star (W (pair4 r.1 r.2) (pair4 r.1 ⟨q.val / 2, by omega⟩)) *
      star (X p (pair4 r.2 ⟨q.val % 2, by omega⟩)) := by
    intro r
    rw [Finset.sum_eq_single (insEmb (0, 0) r (fin4EquivFree1 p)).2]
    · have heq : (r, (insEmb (0, 0) r (fin4EquivFree1 p)).2) = insEmb (0, 0) r (fin4EquivFree1 p) :=
        Prod.ext (insEmb_fst _ _ _).symm rfl
      rw [conjTranspose_apply, Cmat_strat_01_apply, Cmat_strat_00, insK, if_pos heq, mul_one,
          insEmb_00_A, insEmb_00_B, star_mul', mul_comm]
    · intro ab _ hab
      have hne : (r, ab) ≠ insEmb (0, 0) r (fin4EquivFree1 p) := fun h => hab (congrArg Prod.snd h)
      rw [Cmat_strat_00, insK, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [show (∑ r : Fin 2 × Fin 2,
      star (W (pair4 r.1 r.2) (pair4 r.1 ⟨q.val / 2, by omega⟩)) *
      star (X p (pair4 r.2 ⟨q.val % 2, by omega⟩))) =
      ∑ r : Fin 4,
      star (W r (pair4 ⟨r.val / 2, by omega⟩ ⟨q.val / 2, by omega⟩)) *
      star (X p (pair4 ⟨r.val % 2, by omega⟩ ⟨q.val % 2, by omega⟩)) by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, Fin.sum_univ_four, pair4, add_assoc]]

/-- Exact formula for `C₀₁ᴴ C₁₁` in `Fin 4` coordinates. -/
theorem block_B01_eq (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (q p : Fin 4) :
    ((Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1))ᴴ *
      Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 1)) (fin4EquivFree1 q) (fin4EquivFree1 p) =
    ∑ r : Fin 4, star (W p (pair4 ⟨r.val / 2, by omega⟩ ⟨q.val / 2, by omega⟩)) *
      star (X r (pair4 ⟨r.val % 2, by omega⟩ ⟨q.val % 2, by omega⟩)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin 2 × Fin 2,
      (∑ ab : Reg 1 × Reg 1,
        (Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1))ᴴ (fin4EquivFree1 q) (r, ab) *
        Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 1) (r, ab) (fin4EquivFree1 p)) =
      star (W p (pair4 r.1 ⟨q.val / 2, by omega⟩)) *
      star (X (pair4 r.1 r.2) (pair4 r.2 ⟨q.val % 2, by omega⟩)) := by
    intro r
    rw [Finset.sum_eq_single (insEmb (1, 1) r (fin4EquivFree1 p)).2]
    · have heq : (r, (insEmb (1, 1) r (fin4EquivFree1 p)).2) = insEmb (1, 1) r (fin4EquivFree1 p) :=
        Prod.ext (insEmb_fst _ _ _).symm rfl
      rw [conjTranspose_apply, Cmat_strat_01_apply, Cmat_strat_11, insK, if_pos heq, mul_one,
          insEmb_11_A, insEmb_11_B, star_mul', mul_comm]
    · intro ab _ hab
      have hne : (r, ab) ≠ insEmb (1, 1) r (fin4EquivFree1 p) := fun h => hab (congrArg Prod.snd h)
      rw [Cmat_strat_11, insK, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.sum_univ_four, pair4, add_assoc]

/-- Exact formula for `C₁₀ᴴ C₀₀` in `Fin 4` coordinates. -/
theorem block_B10_eq (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (q p : Fin 4) :
    ((Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0))ᴴ *
      Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 0)) (fin4EquivFree1 q) (fin4EquivFree1 p) =
    ∑ r : Fin 4, star (Y r (pair4 ⟨r.val % 2, by omega⟩ ⟨q.val / 2, by omega⟩)) *
      star (Z p (pair4 ⟨r.val / 2, by omega⟩ ⟨q.val % 2, by omega⟩)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin 2 × Fin 2,
      (∑ ab : Reg 1 × Reg 1,
        (Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0))ᴴ (fin4EquivFree1 q) (r, ab) *
        Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 0) (r, ab) (fin4EquivFree1 p)) =
      star (Y (pair4 r.1 r.2) (pair4 r.2 ⟨q.val / 2, by omega⟩)) *
      star (Z p (pair4 r.1 ⟨q.val % 2, by omega⟩)) := by
    intro r
    rw [Finset.sum_eq_single (insEmb (0, 0) r (fin4EquivFree1 p)).2]
    · have heq : (r, (insEmb (0, 0) r (fin4EquivFree1 p)).2) = insEmb (0, 0) r (fin4EquivFree1 p) :=
        Prod.ext (insEmb_fst _ _ _).symm rfl
      rw [conjTranspose_apply, Cmat_strat_10_apply, Cmat_strat_00, insK, if_pos heq, mul_one,
          insEmb_00_A, insEmb_00_B, star_mul', mul_comm]
    · intro ab _ hab
      have hne : (r, ab) ≠ insEmb (0, 0) r (fin4EquivFree1 p) := fun h => hab (congrArg Prod.snd h)
      rw [Cmat_strat_00, insK, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.sum_univ_four, pair4, add_assoc]

/-- Exact formula for `C₁₀ᴴ C₁₁` in `Fin 4` coordinates. -/
theorem block_B11_eq (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (q p : Fin 4) :
    ((Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0))ᴴ *
      Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 1)) (fin4EquivFree1 q) (fin4EquivFree1 p) =
    ∑ r : Fin 4, star (Y p (pair4 ⟨r.val % 2, by omega⟩ ⟨q.val / 2, by omega⟩)) *
      star (Z r (pair4 ⟨r.val / 2, by omega⟩ ⟨q.val % 2, by omega⟩)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin 2 × Fin 2,
      (∑ ab : Reg 1 × Reg 1,
        (Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0))ᴴ (fin4EquivFree1 q) (r, ab) *
        Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 1) (r, ab) (fin4EquivFree1 p)) =
      star (Y p (pair4 r.2 ⟨q.val / 2, by omega⟩)) *
      star (Z (pair4 r.1 r.2) (pair4 r.1 ⟨q.val % 2, by omega⟩)) := by
    intro r
    rw [Finset.sum_eq_single (insEmb (1, 1) r (fin4EquivFree1 p)).2]
    · have heq : (r, (insEmb (1, 1) r (fin4EquivFree1 p)).2) = insEmb (1, 1) r (fin4EquivFree1 p) :=
        Prod.ext (insEmb_fst _ _ _).symm rfl
      rw [conjTranspose_apply, Cmat_strat_10_apply, Cmat_strat_11, insK, if_pos heq, mul_one,
          insEmb_11_A, insEmb_11_B, star_mul', mul_comm]
    · intro ab _ hab
      have hne : (r, ab) ≠ insEmb (1, 1) r (fin4EquivFree1 p) := fun h => hab (congrArg Prod.snd h)
      rw [Cmat_strat_11, insK, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.sum_univ_four, pair4, add_assoc]

/-- Exact formula for `C₀₀ᴴ C₁₁ = 1` when `dA = dB = 1`. -/
theorem block_E01_eq (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (q p : Fin 4) :
    ((Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 0))ᴴ *
      Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 1)) (fin4EquivFree1 q) (fin4EquivFree1 p) =
    if q = p then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin 2 × Fin 2,
      (∑ ab : Reg 1 × Reg 1,
        (Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 0))ᴴ (fin4EquivFree1 q) (r, ab) *
        Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 1) (r, ab) (fin4EquivFree1 p)) =
      if r = (⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩) ∧ q = p then 1 else 0 := by
    intro r
    rw [Finset.sum_eq_single (insEmb (1, 1) r (fin4EquivFree1 p)).2]
    · have heq : (r, (insEmb (1, 1) r (fin4EquivFree1 p)).2) = insEmb (1, 1) r (fin4EquivFree1 p) :=
        Prod.ext (insEmb_fst _ _ _).symm rfl
      rw [conjTranspose_apply, Cmat_strat_00, Cmat_strat_11, insK, insK, if_pos heq, mul_one]
      rcases r with ⟨r0, r1⟩
      fin_cases r0 <;> fin_cases r1 <;> fin_cases q <;> fin_cases p <;>
        simp [fin4EquivFree1, insEmb]
    · intro ab _ hab
      have hne : (r, ab) ≠ insEmb (1, 1) r (fin4EquivFree1 p) := fun h => hab (congrArg Prod.snd h)
      rw [Cmat_strat_11, insK, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  fin_cases q <;> fin_cases p <;> simp [Fin.sum_univ_two] <;> decide

/-- Exact factored formula for `M₂₃ = C₀₁ᴴ C₁₀` in `Fin 4` coordinates. -/
theorem block_M23_eq (W X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (q p : Fin 4) :
    ((Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1))ᴴ *
      Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0)) (fin4EquivFree1 q) (fin4EquivFree1 p) =
    ∑ r : Fin 4,
      (Wᴴ * Y) (pair4 ⟨r.val / 2, by omega⟩ ⟨q.val / 2, by omega⟩)
               (pair4 ⟨r.val % 2, by omega⟩ ⟨p.val / 2, by omega⟩) *
      (Xᴴ * Z) (pair4 ⟨r.val % 2, by omega⟩ ⟨q.val % 2, by omega⟩)
               (pair4 ⟨r.val / 2, by omega⟩ ⟨p.val % 2, by omega⟩) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin 2 × Fin 2,
      (∑ ab : Reg 1 × Reg 1,
        (Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1))ᴴ (fin4EquivFree1 q) (r, ab) *
        Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0) (r, ab) (fin4EquivFree1 p)) =
      (Wᴴ * Y) (pair4 r.1 ⟨q.val / 2, by omega⟩) (pair4 r.2 ⟨p.val / 2, by omega⟩) *
      (Xᴴ * Z) (pair4 r.2 ⟨q.val % 2, by omega⟩) (pair4 r.1 ⟨p.val % 2, by omega⟩) := by
    intro r
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ a b : Reg 1,
        (Cmat (stratU W X Y Z) (stratV W X Y Z) (0, 1))ᴴ (fin4EquivFree1 q) (r, a, b) *
        Cmat (stratU W X Y Z) (stratV W X Y Z) (1, 0) (r, a, b) (fin4EquivFree1 p) =
        (Wᴴ (pair4 r.1 ⟨q.val / 2, by omega⟩) (fin4EquivReg1.symm a) *
          Y (fin4EquivReg1.symm a) (pair4 r.2 ⟨p.val / 2, by omega⟩)) *
        (Xᴴ (pair4 r.2 ⟨q.val % 2, by omega⟩) (fin4EquivReg1.symm b) *
          Z (fin4EquivReg1.symm b) (pair4 r.1 ⟨p.val % 2, by omega⟩)) := by
      intro a b
      rw [conjTranspose_apply, Cmat_strat_01_apply, Cmat_strat_10_apply, star_mul']
      simp only [conjTranspose_apply]; ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Matrix.mul_apply]
      refine Equiv.sum_comp fin4EquivReg1.symm (fun k =>
        Wᴴ (pair4 r.1 ⟨q.val / 2, by omega⟩) k * Y k (pair4 r.2 ⟨p.val / 2, by omega⟩))
    · rw [Matrix.mul_apply]
      refine Equiv.sum_comp fin4EquivReg1.symm (fun k =>
        Xᴴ (pair4 r.2 ⟨q.val % 2, by omega⟩) k * Z k (pair4 r.1 ⟨p.val % 2, by omega⟩))
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.sum_univ_four, pair4, add_assoc]

/-! ### 4. Spectral moment formulas for `spectralLawPt` -/

private theorem toEuclideanLin_mul_apply {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℂ) (u : EuclideanSpace ℂ K) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

theorem lin_pow_spectralLawPt {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB) (k : ℕ) :
    lin (fun x : Pt => x.val ^ k) (spectralLawPt hU hV h) =
      (⟪h, ((Mmat U V) ^ k).toEuclideanLin h⟫_ℂ).re := by
  let hM := Mmat_isHermitian U V
  let b := hM.eigenvectorBasis
  let lam := hM.eigenvalues
  have heig : ∀ i, ((Mmat U V) ^ k).toEuclideanLin (b i) = ((lam i : ℂ) ^ k) • b i := by
    intro i
    induction k with
    | zero => simp [Matrix.toLpLin_one]
    | succ k ih =>
      rw [pow_succ', toEuclideanLin_mul_apply, ih, map_smul]
      have hm : (Mmat U V).toEuclideanLin (b i) = (lam i : ℂ) • b i := by
        ext t; exact congrArg (fun w => w t) (hM.mulVec_eigenvectorBasis i)
      rw [hm, smul_smul, pow_succ', mul_comm]
  rw [lin_spectralLawPt]
  have hrepr : ((Mmat U V) ^ k).toEuclideanLin h =
      ∑ i, ⟪b i, h⟫_ℂ • ((Mmat U V) ^ k).toEuclideanLin (b i) := by
    conv_lhs => rw [← b.sum_repr' h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hrepr, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heig i, smul_smul]
  have hL : ⟪h, (⟪b i, h⟫_ℂ * (lam i : ℂ) ^ k) • b i⟫_ℂ =
      (⟪b i, h⟫_ℂ * (lam i : ℂ) ^ k) * ⟪h, b i⟫_ℂ := by
    rw [inner_smul_right]
  rw [hL]
  have hprod : ⟪b i, h⟫_ℂ * ⟪h, b i⟫_ℂ = ((‖⟪b i, h⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm h (b i), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrew : (⟪b i, h⟫_ℂ * (lam i : ℂ) ^ k) * ⟪h, b i⟫_ℂ =
      ((‖⟪b i, h⟫_ℂ‖ ^ 2 * lam i ^ k : ℝ) : ℂ) := by
    calc (⟪b i, h⟫_ℂ * (lam i : ℂ) ^ k) * ⟪h, b i⟫_ℂ
        = (⟪b i, h⟫_ℂ * ⟪h, b i⟫_ℂ) * (lam i : ℂ) ^ k := by ring
      _ = ((‖⟪b i, h⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (lam i : ℂ) ^ k := by rw [hprod]
      _ = ((‖⟪b i, h⟫_ℂ‖ ^ 2 * lam i ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hrew, Complex.ofReal_re]

theorem moment0_eq {dA dB : ℕ} (M : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ) (h : MixSpace dA dB) :
    (⟪h, (M ^ 0).toEuclideanLin h⟫_ℂ).re = ‖h‖ ^ 2 := by
  rw [pow_zero, Matrix.toLpLin_one, LinearMap.id_apply, re_inner_self_eq_norm_sq]

theorem moment1_eq {dA dB : ℕ} (M : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ) (h : MixSpace dA dB) :
    (⟪h, (M ^ 1).toEuclideanLin h⟫_ℂ).re = (⟪h, M.toEuclideanLin h⟫_ℂ).re := by
  simp

theorem moment2_eq {dA dB : ℕ} {M : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ}
    (hM : M.IsHermitian) (h : MixSpace dA dB) :
    (⟪h, (M ^ 2).toEuclideanLin h⟫_ℂ).re = ‖M.toEuclideanLin h‖ ^ 2 := by
  rw [pow_two, toEuclideanLin_mul_apply,
      show ⟪h, M.toEuclideanLin (M.toEuclideanLin h)⟫_ℂ =
          ⟪M.toEuclideanLin h, M.toEuclideanLin h⟫_ℂ by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]]
  exact re_inner_self_eq_norm_sq _

theorem moment3_eq {dA dB : ℕ} {M : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ}
    (hM : M.IsHermitian) (h : MixSpace dA dB) :
    (⟪h, (M ^ 3).toEuclideanLin h⟫_ℂ).re =
      (⟪M.toEuclideanLin h, M.toEuclideanLin (M.toEuclideanLin h)⟫_ℂ).re := by
  rw [show M ^ 3 = M * (M * M) by rw [pow_succ', pow_two], toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply,
      show ⟪h, M.toEuclideanLin (M.toEuclideanLin (M.toEuclideanLin h))⟫_ℂ =
          ⟪M.toEuclideanLin h, M.toEuclideanLin (M.toEuclideanLin h)⟫_ℂ by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]]

theorem lin_poly3_spectralLawPt {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB) (a0 a1 a2 a3 : ℝ) :
    lin (fun x : Pt => a0 + a1 * x.val + a2 * x.val ^ 2 + a3 * x.val ^ 3)
      (spectralLawPt hU hV h) =
    a0 * ‖h‖ ^ 2 +
    a1 * (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re +
    a2 * ‖(Mmat U V).toEuclideanLin h‖ ^ 2 +
    a3 * (⟪(Mmat U V).toEuclideanLin h,
            (Mmat U V).toEuclideanLin ((Mmat U V).toEuclideanLin h)⟫_ℂ).re := by
  have hlin_add : ∀ f g : Pt → ℝ, ∀ μ, lin (fun x => f x + g x) μ = lin f μ + lin g μ := by
    intro f g μ; simp [lin, Finsupp.linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
  have hlin_smul : ∀ c : ℝ, ∀ f : Pt → ℝ, ∀ μ, lin (fun x => c * f x) μ = c * lin f μ := by
    intro c f μ; simp [lin, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
  have hm0 := lin_pow_spectralLawPt hU hV h 0
  have hm1 := lin_pow_spectralLawPt hU hV h 1
  have hm2 := lin_pow_spectralLawPt hU hV h 2
  have hm3 := lin_pow_spectralLawPt hU hV h 3
  rw [moment0_eq] at hm0
  rw [moment1_eq] at hm1
  rw [moment2_eq (Mmat_isHermitian U V)] at hm2
  rw [moment3_eq (Mmat_isHermitian U V)] at hm3
  calc lin (fun x : Pt => a0 + a1 * x.val + a2 * x.val ^ 2 + a3 * x.val ^ 3) (spectralLawPt hU hV h)
      = lin (fun x : Pt => a0 * x.val ^ 0 + a1 * x.val ^ 1 + a2 * x.val ^ 2 + a3 * x.val ^ 3)
          (spectralLawPt hU hV h) :=
        congrArg (fun f => lin f (spectralLawPt hU hV h)) (funext fun x => by ring)
    _ = a0 * lin (fun x : Pt => x.val ^ 0) (spectralLawPt hU hV h) +
        a1 * lin (fun x : Pt => x.val ^ 1) (spectralLawPt hU hV h) +
        a2 * lin (fun x : Pt => x.val ^ 2) (spectralLawPt hU hV h) +
        a3 * lin (fun x : Pt => x.val ^ 3) (spectralLawPt hU hV h) := by
          simp only [hlin_add, hlin_smul]
    _ = a0 * ‖h‖ ^ 2 +
        a1 * (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re +
        a2 * ‖(Mmat U V).toEuclideanLin h‖ ^ 2 +
        a3 * (⟪(Mmat U V).toEuclideanLin h,
                (Mmat U V).toEuclideanLin ((Mmat U V).toEuclideanLin h)⟫_ℂ).re := by
          rw [hm0, hm1, hm2, hm3]

/-! ### 5. `L¹` Gershgorin PSD criterion (zero square roots!) -/

theorem hermitian_posSemidef_of_l1_dd (Δ : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Δ.IsHermitian)
    (hdd : ∀ i : Fin 16,
      ∑ j ∈ Finset.univ.erase i, (|(Δ i j).re| + |(Δ i j).im|) ≤ (Δ i i).re) :
    Δ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  have hreal : (star x ⬝ᵥ Δ.mulVec x).im = 0 := by
    have hconj : star (star x ⬝ᵥ Δ.mulVec x) = star x ⬝ᵥ Δ.mulVec x := by
      have := hH.eq
      calc star (star x ⬝ᵥ Δ.mulVec x)
          = star (Δ.mulVec x) ⬝ᵥ x := by
            simp [dotProduct, star_sum, star_mul', mul_comm]
        _ = star x ⬝ᵥ (Δᴴ).mulVec x := by
            simp only [dotProduct, mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
              star_sum, star_mul', conjTranspose_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = star x ⬝ᵥ Δ.mulVec x := by rw [this]
    have := congrArg Complex.im hconj
    simp at this
    linarith
  have hre : 0 ≤ (star x ⬝ᵥ Δ.mulVec x).re := by
    have hexp : (star x ⬝ᵥ Δ.mulVec x).re =
        ∑ i : Fin 16, (Δ i i).re * ‖x i‖ ^ 2 +
        ∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i, (star (x i) * Δ i j * x j).re := by
      have h1 : star x ⬝ᵥ Δ.mulVec x =
          ∑ i : Fin 16, ∑ j : Fin 16, star (x i) * Δ i j * x j := by
        simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      rw [h1, Complex.re_sum]
      simp_rw [Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      have hdiag : (Δ i i).im = 0 := by
        have := congrArg Complex.im (congrFun (congrFun hH.eq i) i)
        simp [conjTranspose_apply] at this; linarith
      have : star (x i) * Δ i i * x i = ((Δ i i).re * ‖x i‖ ^ 2 : ℝ) := by
        calc star (x i) * Δ i i * x i
            = Δ i i * (x i * star (x i)) := by ring
          _ = ((Δ i i).re : ℂ) * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
              rw [show Δ i i = ((Δ i i).re : ℂ) from Complex.ext rfl (by simp [hdiag]),
                  Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          _ = ((Δ i i).re * ‖x i‖ ^ 2 : ℝ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hbound :
        -(∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i, (|(Δ i j).re| + |(Δ i j).im|) * ‖x i‖ ^ 2) ≤
        ∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i, (star (x i) * Δ i j * x j).re := by
      have hstep : ∀ i : Fin 16, ∀ j ∈ Finset.univ.erase i,
          -((|(Δ i j).re| + |(Δ i j).im|) * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)) ≤
          (star (x i) * Δ i j * x j).re := by
        intro i j _
        have habs : |(star (x i) * Δ i j * x j).re| ≤ ‖star (x i) * Δ i j * x j‖ :=
          Complex.abs_re_le_norm _
        have hnorm : ‖star (x i) * Δ i j * x j‖ = ‖Δ i j‖ * (‖x i‖ * ‖x j‖) := by
          simp [norm_mul]; ring
        have h1 : ‖Δ i j‖ ≤ |(Δ i j).re| + |(Δ i j).im| :=
          Complex.norm_le_abs_re_add_abs_im (Δ i j)
        have ham : ‖x i‖ * ‖x j‖ ≤ (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
        have h2 : ‖Δ i j‖ * (‖x i‖ * ‖x j‖) ≤
            (|(Δ i j).re| + |(Δ i j).im|) * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) :=
          mul_le_mul h1 ham (by positivity) (by positivity)
        linarith [(abs_le.mp habs).1]
      have hsum_le :
          -(∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
            (|(Δ i j).re| + |(Δ i j).im|) * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)) ≤
          ∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i, (star (x i) * Δ i j * x j).re := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j hj => hstep i j hj
      have hsymm : ∀ i j : Fin 16,
          |(Δ i j).re| + |(Δ i j).im| = |(Δ j i).re| + |(Δ j i).im| := by
        intro i j
        have he := congrFun (congrFun hH.eq i) j
        have hr : (Δ j i).re = (Δ i j).re := by simpa [conjTranspose_apply] using congrArg Complex.re he
        have hi : -(Δ j i).im = (Δ i j).im := by simpa [conjTranspose_apply] using congrArg Complex.im he
        rw [hr, show (Δ j i).im = -(Δ i j).im by linarith, abs_neg]
      have heq_sum :
          (∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
            (|(Δ i j).re| + |(Δ i j).im|) * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)) =
          ∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
            (|(Δ i j).re| + |(Δ i j).im|) * ‖x i‖ ^ 2 := by
        have hswap :
            (∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
              (|(Δ i j).re| + |(Δ i j).im|) * ‖x j‖ ^ 2) =
            ∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
              (|(Δ i j).re| + |(Δ i j).im|) * ‖x i‖ ^ 2 := by
          have hmask : ∀ (f : Fin 16 → Fin 16 → ℝ),
              (∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i, f i j) =
              ∑ i : Fin 16, ∑ j : Fin 16, if j ≠ i then f i j else 0 := fun f => by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext j; simp
          rw [hmask, hmask, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j
          · simp [h]
          · simp [h, Ne.symm h, hsymm j i]
        have hsplit :
            (∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
              (|(Δ i j).re| + |(Δ i j).im|) * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)) =
            (1 / 2 : ℝ) * (∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
              (|(Δ i j).re| + |(Δ i j).im|) * ‖x i‖ ^ 2) +
            (1 / 2 : ℝ) * (∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
              (|(Δ i j).re| + |(Δ i j).im|) * ‖x j‖ ^ 2) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, hswap]; ring
      linarith
    rw [hexp]
    have hdiag_ge :
        ∑ i : Fin 16, ∑ j ∈ Finset.univ.erase i,
          (|(Δ i j).re| + |(Δ i j).im|) * ‖x i‖ ^ 2 ≤
        ∑ i : Fin 16, (Δ i i).re * ‖x i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hdd i) (sq_nonneg _)
    linarith
  exact Complex.le_def.mpr ⟨hre, hreal.symm⟩

/-! ### 6. Reindexing `TotIdx 1 1 ≃ Fin 16` and exact negative-control helper -/

def totIdxEquivFin16 : TotIdx 1 1 ≃ Fin 16 where
  toFun
    | .inl (.inl f) => ⟨(fin4EquivFree1.symm f).val, by omega⟩
    | .inl (.inr f) => ⟨4 + (fin4EquivFree1.symm f).val, by omega⟩
    | .inr (.inl f) => ⟨8 + (fin4EquivFree1.symm f).val, by omega⟩
    | .inr (.inr f) => ⟨12 + (fin4EquivFree1.symm f).val, by omega⟩
  invFun k :=
    if h1 : k.val < 4 then .inl (.inl (fin4EquivFree1 ⟨k.val, h1⟩))
    else if h2 : k.val < 8 then .inl (.inr (fin4EquivFree1 ⟨k.val - 4, by omega⟩))
    else if h3 : k.val < 12 then .inr (.inl (fin4EquivFree1 ⟨k.val - 8, by omega⟩))
    else .inr (.inr (fin4EquivFree1 ⟨k.val - 12, by omega⟩))
  left_inv t := by
    rcases t with (f | f) | (f | f) <;>
    · have hf := (fin4EquivFree1.symm f).isLt
      have hs : fin4EquivFree1 (fin4EquivFree1.symm f) = f := fin4EquivFree1.apply_symm_apply f
      simp only [show ¬(4 + (fin4EquivFree1.symm f).val < 4) by omega,
        show ¬(8 + (fin4EquivFree1.symm f).val < 4) by omega,
        show ¬(8 + (fin4EquivFree1.symm f).val < 8) by omega,
        show ¬(12 + (fin4EquivFree1.symm f).val < 4) by omega,
        show ¬(12 + (fin4EquivFree1.symm f).val < 8) by omega,
        show ¬(12 + (fin4EquivFree1.symm f).val < 12) by omega,
        show 4 + (fin4EquivFree1.symm f).val < 8 by omega,
        show 8 + (fin4EquivFree1.symm f).val < 12 by omega,
        hf, ↓reduceDIte, Nat.add_sub_cancel_left]
      simp only [hs]
  right_inv k := by
    fin_cases k <;> simp [fin4EquivFree1]

theorem gram_le_of_gi_cert (U : Challenge → Matrix (Reg 1) (Reg 1) ℂ)
    (V : Challenge → Matrix (Reg 1) (Reg 1) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    (DG : ℤ) (hDG : 0 < DG)
    (Gnum : Fin 16 → Fin 16 → GI)
    (hG : ∀ i j : Fin 16,
      (Gmat U V - (4 : ℂ) • 1) (totIdxEquivFin16.symm i) (totIdxEquivFin16.symm j) =
      (DG : ℂ)⁻¹ * GI.toC (Gnum i j))
    (Rnum : Fin 16 → Fin 16 → GI)
    (DR : ℤ) (hDR : 0 < DR)
    (sNum sDen : ℤ) (hsDen : 0 < sDen)
    (hHnum : ∀ i j : Fin 16, Gnum i j = GI.conj (Gnum j i))
    (hdd : ∀ i : Fin 16,
      let Delta : Fin 16 → Fin 16 → GI := fun a b =>
        GI.smulInt (DR * DR) ((if a = b then GI.ofInt (sNum * DG) else 0) -
          GI.smulInt sDen (Gnum a b)) -
        GI.smulInt (sDen * DG) (GI.mat16Mul (GI.mat16ConjT Rnum) Rnum a b)
      GI.sum16Int (fun j => if j = i then 0 else GI.l1 (Delta i j)) ≤ (Delta i i).re) :
    ∀ w : EuclideanSpace ℂ (TotIdx 1 1),
      (⟪w, (Gmat U V - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ).re ≤
        ((sNum : ℝ) / (sDen : ℝ)) * ‖w‖ ^ 2 := by
  let scale : ℤ := sDen * DG * (DR * DR)
  have hsc_pos : (0 : ℝ) < (scale : ℝ) := by
    have : (0 : ℤ) < scale := by positivity
    exact_mod_cast this
  let DeltaGI : Fin 16 → Fin 16 → GI := fun a b =>
    GI.smulInt (DR * DR) ((if a = b then GI.ofInt (sNum * DG) else 0) -
      GI.smulInt sDen (Gnum a b)) -
    GI.smulInt (sDen * DG) (GI.mat16Mul (GI.mat16ConjT Rnum) Rnum a b)
  let Δ : Matrix (Fin 16) (Fin 16) ℂ := GI.mat16ToC DeltaGI
  have hRRh : (GI.mat16ToC (GI.mat16Mul (GI.mat16ConjT Rnum) Rnum)).IsHermitian := by
    rw [GI.mat16ToC_mul, GI.mat16ToC_conjT]
    exact (Matrix.posSemidef_conjTranspose_mul_self (GI.mat16ToC Rnum)).isHermitian
  have hΔH : Δ.IsHermitian := by
    ext i j
    simp only [Δ, DeltaGI, GI.mat16ToC, conjTranspose_apply, GI.toC_sub, GI.toC_smulInt,
      star_sub, star_mul', star_intCast]
    have hg : star (GI.toC (Gnum j i)) = GI.toC (Gnum i j) := by
      rw [← GI.toC_conj, ← hHnum i j]
    have hr : star (GI.toC (GI.mat16Mul (GI.mat16ConjT Rnum) Rnum j i)) =
        GI.toC (GI.mat16Mul (GI.mat16ConjT Rnum) Rnum i j) :=
      congrFun (congrFun hRRh.eq i) j
    have hdiag : star (GI.toC (if j = i then GI.ofInt (sNum * DG) else 0)) =
        GI.toC (if i = j then GI.ofInt (sNum * DG) else 0) := by
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hdiag, hg, hr]
  have hΔ_psd : Δ.PosSemidef := by
    refine hermitian_posSemidef_of_l1_dd Δ hΔH fun i => ?_
    have h1 := hdd i
    have h2 : (∑ j ∈ Finset.univ.erase i, (|(Δ i j).re| + |(Δ i j).im|)) =
        (GI.sum16Int (fun j => if j = i then 0 else GI.l1 (DeltaGI i j)) : ℝ) := by
      rw [GI.sum16Int_eq]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, Int.cast_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [hne, ↓reduceIte, Δ, GI.mat16ToC, GI.toC_re, GI.toC_im, GI.l1,
        Int.cast_add, Int.cast_natCast]
      have ha : |(DeltaGI i j).re.cast (R := ℝ)| = ((DeltaGI i j).re.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      have hb : |(DeltaGI i j).im.cast (R := ℝ)| = ((DeltaGI i j).im.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [ha, hb]
    have h3 : (Δ i i).re = ((DeltaGI i i).re : ℝ) := rfl
    rw [h2, h3]
    exact_mod_cast h1
  let A : Matrix (Fin 16) (Fin 16) ℂ :=
    (((sNum : ℝ) / (sDen : ℝ) : ℝ) : ℂ) • 1 -
      Matrix.reindex totIdxEquivFin16 totIdxEquivFin16 (Gmat U V - (4 : ℂ) • 1)
  have hA_eq : A = ((scale : ℝ)⁻¹ : ℂ) •
      (Δ + ((sDen * DG : ℤ) : ℂ) •
        ((GI.mat16ToC Rnum)ᴴ * GI.mat16ToC Rnum)) := by
    ext i j
    simp only [A, Δ, DeltaGI, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
      hG i j, GI.mat16ToC, GI.toC_sub, GI.toC_smulInt, ← GI.mat16ToC_conjT, ← GI.mat16ToC_mul]
    have hdGc : (DG : ℂ) ≠ 0 := by exact_mod_cast hDG.ne'
    have hdRc : (DR : ℂ) ≠ 0 := by exact_mod_cast hDR.ne'
    have hsDc : (sDen : ℂ) ≠ 0 := by exact_mod_cast hsDen.ne'
    have hsc : (scale : ℂ) = (sDen : ℂ) * (DG : ℂ) * ((DR : ℂ) * (DR : ℂ)) := by
      dsimp [scale]; push_cast; ring
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, GI.toC_ofInt]
      push_cast
      rw [hsc]
      field_simp [hdGc, hdRc, hsDc]
      ring
    · simp only [hij, ↓reduceIte, GI.toC_zero]
      push_cast
      rw [hsc]
      field_simp [hdGc, hdRc, hsDc]
      ring
  have hA_psd : A.PosSemidef := by
    rw [hA_eq]
    have hR_psd := Matrix.posSemidef_conjTranspose_mul_self (GI.mat16ToC Rnum)
    have hsdg : (0 : ℝ) ≤ (sDen * DG : ℤ) := by
      have : (0 : ℤ) ≤ sDen * DG := by positivity
      exact_mod_cast this
    have hsmul_eq : (((sDen * DG : ℤ) : ℂ) • ((GI.mat16ToC Rnum)ᴴ * GI.mat16ToC Rnum)) =
        (((sDen * DG : ℤ) : ℝ) • ((GI.mat16ToC Rnum)ᴴ * GI.mat16ToC Rnum)) := by
      ext i j; simp [Complex.real_smul]
    have h1 : (((sDen * DG : ℤ) : ℂ) • ((GI.mat16ToC Rnum)ᴴ * GI.mat16ToC Rnum)).PosSemidef := by
      rw [hsmul_eq]; exact hR_psd.smul hsdg
    have hsc_inv : (0 : ℝ) ≤ (scale : ℝ)⁻¹ := by positivity
    have hsmul2 : (((scale : ℝ)⁻¹ : ℂ) • (Δ + ((sDen * DG : ℤ) : ℂ) •
        ((GI.mat16ToC Rnum)ᴴ * GI.mat16ToC Rnum))) =
        ((scale : ℝ)⁻¹ • (Δ + ((sDen * DG : ℤ) : ℂ) •
        ((GI.mat16ToC Rnum)ᴴ * GI.mat16ToC Rnum))) := by
      ext i j; simp [Complex.real_smul, Complex.ofReal_inv]; ring
    rw [hsmul2]
    exact (hΔ_psd.add h1).smul hsc_inv
  intro w
  let y : Fin 16 → ℂ := fun i => w (totIdxEquivFin16.symm i)
  have hnn : 0 ≤ (star y ⬝ᵥ A.mulVec y).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_psd).2 y)).1
  have hval : (star y ⬝ᵥ A.mulVec y).re =
      ((sNum : ℝ) / (sDen : ℝ)) * ‖w‖ ^ 2 -
      (⟪w, (Gmat U V - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ).re := by
    have heq : star y ⬝ᵥ A.mulVec y =
        (((sNum : ℝ) / (sDen : ℝ) : ℝ) : ℂ) * (∑ i : Fin 16, star (y i) * y i) -
        ∑ i : Fin 16, ∑ j : Fin 16,
          star (y i) * ((Gmat U V - (4 : ℂ) • 1) (totIdxEquivFin16.symm i)
            (totIdxEquivFin16.symm j) * y j) := by
      simp only [A, dotProduct, mulVec, Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
        sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
        ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hnorm : (∑ i : Fin 16, star (y i) * y i) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have : (∑ i : Fin 16, star (y i) * y i) =
          ∑ t : TotIdx 1 1, star (w t) * w t :=
        Equiv.sum_comp totIdxEquivFin16.symm (fun t => star (w t) * w t)
      rw [this]
      have hinner : ⟪w, w⟫_ℂ = ∑ t : TotIdx 1 1, star (w t) * w t := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      rw [← hinner, inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow ‖w‖ 2).symm
    have hquad : (∑ i : Fin 16, ∑ j : Fin 16,
        star (y i) * ((Gmat U V - (4 : ℂ) • 1) (totIdxEquivFin16.symm i)
          (totIdxEquivFin16.symm j) * y j)) =
        ⟪w, (Gmat U V - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ := by
      have : (∑ i : Fin 16, ∑ j : Fin 16,
          star (y i) * ((Gmat U V - (4 : ℂ) • 1) (totIdxEquivFin16.symm i)
            (totIdxEquivFin16.symm j) * y j)) =
          ∑ s : TotIdx 1 1, ∑ t : TotIdx 1 1,
            star (w s) * ((Gmat U V - (4 : ℂ) • 1) s t * w t) := by
        rw [Equiv.sum_comp totIdxEquivFin16.symm (fun s =>
          ∑ j : Fin 16, star (w s) * ((Gmat U V - (4 : ℂ) • 1) s (totIdxEquivFin16.symm j) *
            w (totIdxEquivFin16.symm j)))]
        refine Finset.sum_congr rfl fun s _ =>
          Equiv.sum_comp totIdxEquivFin16.symm (fun t =>
            star (w s) * ((Gmat U V - (4 : ℂ) • 1) s t * w t))
      rw [this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      change (∑ s, ∑ t, star (w s) * ((Gmat U V - (4 : ℂ) • 1) s t * w t)) =
        ∑ s, (∑ t, (Gmat U V - (4 : ℂ) • 1) s t * w t) * star (w s)
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [heq, hnorm, hquad, Complex.sub_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith

theorem true_excess_neg_of_gram_le {U : Challenge → Matrix (Reg 1) (Reg 1) ℂ}
    {V : Challenge → Matrix (Reg 1) (Reg 1) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    {s : ℝ} (hs : 5197 / 1000 < s)
    (hG : ∀ w : EuclideanSpace ℂ (TotIdx 1 1),
      (⟪w, (Gmat U V - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ).re ≤ (5197 / 1000 : ℝ) * ‖w‖ ^ 2) :
    ∀ v : EndSpace 1 1, ‖v‖ = 1 →
      lin (Clone2.Duality.Phase.inverse s) (spectralLawPt hU hV ((Bmat U V).toEuclideanLin v)) <
        s - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re := by
  intro v hv
  let h : MixSpace 1 1 := (Bmat U V).toEuclideanLin v
  let t : MixSpace 1 1 := ((5197 / 1000 : ℝ) • 1 - Mmat U V)⁻¹.toEuclideanLin h
  have h5 : (2 : ℝ) < 5197 / 1000 := by norm_num
  have hG' : ∀ w : EuclideanSpace ℂ (TotIdx 1 1),
      (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re ≤ (4 + 5197 / 1000 : ℝ) * ‖w‖ ^ 2 := by
    intro w
    have h1 := hG w
    have hsmul : ((4 : ℂ) • (1 : Matrix (TotIdx 1 1) (TotIdx 1 1) ℂ)).toEuclideanLin w =
        (4 : ℂ) • w := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
    rw [map_sub, LinearMap.sub_apply, hsmul, inner_sub_right, inner_smul_right,
        Complex.sub_re, Complex.mul_re, re_inner_self_eq_norm_sq] at h1
    have h4re : (4 : ℂ).re = 4 := by norm_num
    have h4im : (4 : ℂ).im = 0 := by norm_num
    rw [h4re, h4im, zero_mul, sub_zero] at h1
    linarith
  have hle_c : lin (Clone2.Duality.Phase.inverse (5197 / 1000)) (spectralLawPt hU hV h) ≤
      (5197 / 1000 : ℝ) - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re :=
    (gram_le_iff_schur h5 hU hV).mp hG' v hv
  have hmono : lin (Clone2.Duality.Phase.inverse s) (spectralLawPt hU hV h) ≤
      lin (Clone2.Duality.Phase.inverse (5197 / 1000)) (spectralLawPt hU hV h) := by
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (spectralLawPt_positive hU hV h x)
    exact one_div_le_one_div_of_le (by linarith [x.property.2]) (by linarith)
  linarith

/-! ### 7. Cubic root enclosure and exact degree-2 / degree-3 majorant polynomials -/

theorem cubic_root_bounds {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    (519704 / 100000 : ℝ) < s ∧ s < (519705 / 100000 : ℝ) := by
  constructor
  · by_contra hle
    push_neg at hle
    have : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 ≤
        (519704 / 100000 : ℝ) ^ 3 - 2 * (519704 / 100000 : ℝ) ^ 2 -
          17 * (519704 / 100000 : ℝ) + 2 := by
      have hf : (s ^ 3 - 2 * s ^ 2 - 17 * s + 2) -
          ((519704 / 100000 : ℝ) ^ 3 - 2 * (519704 / 100000 : ℝ) ^ 2 -
            17 * (519704 / 100000 : ℝ) + 2) =
          (s - 519704 / 100000) * (s ^ 2 + (519704 / 100000 - 2) * s +
            ((519704 / 100000) ^ 2 - 2 * (519704 / 100000) - 17)) := by ring
      have hpos : 0 < s ^ 2 + (519704 / 100000 - 2) * s +
          ((519704 / 100000) ^ 2 - 2 * (519704 / 100000) - 17) := by nlinarith
      nlinarith
    norm_num at this
    linarith
  · by_contra hge
    push_neg at hge
    have : (519705 / 100000 : ℝ) ^ 3 - 2 * (519705 / 100000 : ℝ) ^ 2 -
          17 * (519705 / 100000 : ℝ) + 2 ≤
        s ^ 3 - 2 * s ^ 2 - 17 * s + 2 := by
      have hf : (s ^ 3 - 2 * s ^ 2 - 17 * s + 2) -
          ((519705 / 100000 : ℝ) ^ 3 - 2 * (519705 / 100000 : ℝ) ^ 2 -
            17 * (519705 / 100000 : ℝ) + 2) =
          (s - 519705 / 100000) * (s ^ 2 + (519705 / 100000 - 2) * s +
            ((519705 / 100000) ^ 2 - 2 * (519705 / 100000) - 17)) := by ring
      have hpos : 0 < s ^ 2 + (519705 / 100000 - 2) * s +
          ((519705 / 100000) ^ 2 - 2 * (519705 / 100000) - 17) := by nlinarith
      nlinarith
    norm_num at this
    linarith

/-- Exact numerator/denominator of `q₂(s - x) = full s (s - x) 1`. -/
def q2Den (s : ℝ) : ℝ := (s - 2) * (s + 1) ^ 2
def q2c0 (s : ℝ) : ℝ := s ^ 2 - 3
def q2c1 (s : ℝ) : ℝ := s
def q2c2 (_s : ℝ) : ℝ := 1

theorem full_q2_eq {s x : ℝ} (hs : 2 < s) (hx : x ∈ Icc (-2 : ℝ) 2) :
    full s (s - x) 1 = (q2c0 s + q2c1 s * x + q2c2 s * x ^ 2) / q2Den s := by
  have hl : s - 2 ≠ 0 := by linarith
  have h1 : s + 1 ≠ 0 := by linarith
  have ht : s - x ≠ 0 := by linarith [hx.2]
  unfold full q2c0 q2c1 q2c2 q2Den
  field_simp [hl, h1, ht]
  ring

/-- Exact numerator/denominator of `q₃(s - x) = full s (s - x) (1 - (s - x)/(s + 2))`. -/
def q3Den (s : ℝ) : ℝ := (s - 2) * (s + 1) ^ 2 * (s + 2)
def q3c0 (s : ℝ) : ℝ := s ^ 3 + 2 * s ^ 2 - 3 * s - 8
def q3c1 (s : ℝ) : ℝ := s ^ 2 + 2 * s - 3
def q3c2 (s : ℝ) : ℝ := s + 2
def q3c3 (_s : ℝ) : ℝ := 1

theorem full_q3_eq {s x : ℝ} (hs : 2 < s) (hx : x ∈ Icc (-2 : ℝ) 2) :
    full s (s - x) (1 - (s - x) / (s + 2)) =
      (q3c0 s + q3c1 s * x + q3c2 s * x ^ 2 + q3c3 s * x ^ 3) / q3Den s := by
  have hl : s - 2 ≠ 0 := by linarith
  have h1 : s + 1 ≠ 0 := by linarith
  have hr : s + 2 ≠ 0 := by linarith
  have ht : s - x ≠ 0 := by linarith [hx.2]
  unfold full q3c0 q3c1 q3c2 q3c3 q3Den
  field_simp [hl, h1, hr, ht]
  ring

theorem no_deg2_of_witness {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    {U : Challenge → Matrix (Reg 1) (Reg 1) ℂ}
    {V : Challenge → Matrix (Reg 1) (Reg 1) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    (v : EndSpace 1 1) (hv_ne : ‖v‖ ≠ 0)
    (he0 : (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re = ‖v‖ ^ 2)
    (hstrict :
      let h := (Bmat U V).toEuclideanLin v
      s - 1 < ((q2c0 s * ‖h‖ ^ 2 + q2c1 s * (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re +
        q2c2 s * ‖(Mmat U V).toEuclideanLin h‖ ^ 2) / q2Den s) / ‖v‖ ^ 2) :
    let vhat : EndSpace 1 1 := ((‖v‖ : ℝ)⁻¹ : ℂ) • v
    let z : Datum Pt :=
      (spectralLawPt hU hV ((Bmat U V).toEuclideanLin vhat),
       s - (⟪vhat, (Emat U V).toEuclideanLin vhat⟫_ℂ).re)
    z ∈ PhysPairs s ∧
    z.2 < lin (fun x : Pt => full s (s - x.val) 1) z.1 ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ y ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) y.1 ≤ y.2) := by
  intro vhat z
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) hv_ne.symm
  have hnorm_vhat : ‖vhat‖ = 1 := by
    simp only [vhat, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
    exact inv_mul_cancel₀ hvpos.ne'
  have hz_mem : z ∈ PhysPairs s := ⟨1, 1, by omega, by omega, U, V, hU, hV, vhat, hnorm_vhat, rfl, rfl⟩
  have hinv_c : starRingEnd ℂ ((‖v‖ : ℂ)⁻¹) * (‖v‖ : ℂ)⁻¹ = (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [map_inv₀, Complex.conj_ofReal]; push_cast; ring
  have hinv_c' : (‖v‖ : ℂ)⁻¹ * starRingEnd ℂ ((‖v‖ : ℂ)⁻¹) = (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [mul_comm]; exact hinv_c
  have hz2 : z.2 = s - 1 := by
    dsimp [z, vhat]
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hinv_c, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he0]
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hvpos.ne')]
  have hlin_eq : lin (fun x : Pt => full s (s - x.val) 1) z.1 =
      ((q2c0 s * ‖(Bmat U V).toEuclideanLin v‖ ^ 2 +
        q2c1 s * (⟪(Bmat U V).toEuclideanLin v,
          (Mmat U V).toEuclideanLin ((Bmat U V).toEuclideanLin v)⟫_ℂ).re +
        q2c2 s * ‖(Mmat U V).toEuclideanLin ((Bmat U V).toEuclideanLin v)‖ ^ 2) / q2Den s) /
      ‖v‖ ^ 2 := by
    have hfun : (fun x : Pt => full s (s - x.val) 1) =
        (fun x : Pt => (q2c0 s / q2Den s) + (q2c1 s / q2Den s) * x.val +
          (q2c2 s / q2Den s) * x.val ^ 2 + 0 * x.val ^ 3) := by
      ext x; rw [full_q2_eq (by linarith) x.property]; ring
    rw [show z.1 = spectralLawPt hU hV ((Bmat U V).toEuclideanLin vhat) from rfl,
        hfun, lin_poly3_spectralLawPt hU hV]
    simp only [zero_mul, add_zero, vhat, map_smul, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hvpos.le, inner_smul_left, inner_smul_right,
      ← mul_assoc, hinv_c, hinv_c', Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, mul_pow, inv_pow]
    ring
  have hgt : z.2 < lin (fun x : Pt => full s (s - x.val) 1) z.1 := by
    rw [hz2, hlin_eq]; exact hstrict
  have hno_single : ¬ ∃ p : ℝ[X], p.natDegree ≤ 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2 := by
    rintro ⟨p, hd, hdom, hpass, hpz⟩
    let q : ℝ[X] := p.comp (C s - X)
    have ⟨hqd, hqe⟩ := shift_poly s p
    have hqdom : dominates s q := by
      intro t ht; rw [hqe t]
      simpa using hdom (s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨f, hf, hle⟩ := cycle (n := 0) (by linarith) hc hpass hqdom (hqd.trans hd)
    cases hf
    have hpoint : ∀ x : Pt, full s (s - x.val) 1 ≤ p.eval x.val := by
      intro x
      have h1 := (hle (s - x.val) ⟨by linarith [x.property.2], by linarith [x.property.1]⟩).2
      simpa [hqe (s - x.val)] using h1
    have hmono : lin (fun x : Pt => full s (s - x.val) 1) z.1 ≤
        lin (fun x : Pt => p.eval x.val) z.1 := by
      simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hpoint x) (PhysPairs_positive s z hz_mem x)
    linarith
  refine ⟨hz_mem, hgt, hno_single, ?_⟩
  rintro ⟨p, hd, hdom, hp⟩
  apply hno_single
  refine ⟨p, hd, hdom, ?_, hp z hz_mem⟩
  have hcyc := hp (zCycPt s) (cycle_law_mem s)
  unfold pass
  have ⟨_, hqe⟩ := shift_poly s p
  rw [hqe (s - 2), hqe (s + 1)]
  have hlin_cyc : lin (fun x : Pt => p.eval x.val) (zCycPt s).1 =
      (32 / 3 : ℝ) * p.eval 2 + (16 / 3 : ℝ) * p.eval (-1) := by
    simp [zCycPt, lin, map_add, Finsupp.linearCombination_single, smul_eq_mul]
  rw [hlin_cyc] at hcyc
  have : s - (s - 2) = 2 := by ring
  have : s - (s + 1) = -1 := by ring
  simp only [show s - (s - 2) = 2 by ring, show s - (s + 1) = -1 by ring]
  linarith [show (zCycPt s).2 = s - 1 from rfl]

theorem no_deg3_of_witness {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    {U : Challenge → Matrix (Reg 1) (Reg 1) ℂ}
    {V : Challenge → Matrix (Reg 1) (Reg 1) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg 1) ℂ)
    (v : EndSpace 1 1) (hv_ne : ‖v‖ ≠ 0)
    (he0 : (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re = ‖v‖ ^ 2)
    (hstrict :
      let h := (Bmat U V).toEuclideanLin v
      s - 1 < ((q3c0 s * ‖h‖ ^ 2 +
        q3c1 s * (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re +
        q3c2 s * ‖(Mmat U V).toEuclideanLin h‖ ^ 2 +
        q3c3 s * (⟪(Mmat U V).toEuclideanLin h,
          (Mmat U V).toEuclideanLin ((Mmat U V).toEuclideanLin h)⟫_ℂ).re) / q3Den s) /
      ‖v‖ ^ 2) :
    let vhat : EndSpace 1 1 := ((‖v‖ : ℝ)⁻¹ : ℂ) • v
    let z : Datum Pt :=
      (spectralLawPt hU hV ((Bmat U V).toEuclideanLin vhat),
       s - (⟪vhat, (Emat U V).toEuclideanLin vhat⟫_ℂ).re)
    z ∈ PhysPairs s ∧
    z.2 < lin (fun x : Pt => full s (s - x.val) (1 - (s - x.val) / (s + 2))) z.1 ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ y ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) y.1 ≤ y.2) := by
  intro vhat z
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) hv_ne.symm
  have hnorm_vhat : ‖vhat‖ = 1 := by
    simp only [vhat, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
    exact inv_mul_cancel₀ hvpos.ne'
  have hz_mem : z ∈ PhysPairs s := ⟨1, 1, by omega, by omega, U, V, hU, hV, vhat, hnorm_vhat, rfl, rfl⟩
  have hinv_c : starRingEnd ℂ ((‖v‖ : ℂ)⁻¹) * (‖v‖ : ℂ)⁻¹ = (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [map_inv₀, Complex.conj_ofReal]; push_cast; ring
  have hinv_c' : (‖v‖ : ℂ)⁻¹ * starRingEnd ℂ ((‖v‖ : ℂ)⁻¹) = (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [mul_comm]; exact hinv_c
  have hz2 : z.2 = s - 1 := by
    dsimp [z, vhat]
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hinv_c, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he0]
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hvpos.ne')]
  have hlin_eq : lin (fun x : Pt => full s (s - x.val) (1 - (s - x.val) / (s + 2))) z.1 =
      ((q3c0 s * ‖(Bmat U V).toEuclideanLin v‖ ^ 2 +
        q3c1 s * (⟪(Bmat U V).toEuclideanLin v,
          (Mmat U V).toEuclideanLin ((Bmat U V).toEuclideanLin v)⟫_ℂ).re +
        q3c2 s * ‖(Mmat U V).toEuclideanLin ((Bmat U V).toEuclideanLin v)‖ ^ 2 +
        q3c3 s * (⟪(Mmat U V).toEuclideanLin ((Bmat U V).toEuclideanLin v),
          (Mmat U V).toEuclideanLin
            ((Mmat U V).toEuclideanLin ((Bmat U V).toEuclideanLin v))⟫_ℂ).re) / q3Den s) /
      ‖v‖ ^ 2 := by
    have hfun : (fun x : Pt => full s (s - x.val) (1 - (s - x.val) / (s + 2))) =
        (fun x : Pt => (q3c0 s / q3Den s) + (q3c1 s / q3Den s) * x.val +
          (q3c2 s / q3Den s) * x.val ^ 2 + (q3c3 s / q3Den s) * x.val ^ 3) := by
      ext x; rw [full_q3_eq (by linarith) x.property]; ring
    rw [show z.1 = spectralLawPt hU hV ((Bmat U V).toEuclideanLin vhat) from rfl,
        hfun, lin_poly3_spectralLawPt hU hV]
    simp only [vhat, map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hvpos.le, inner_smul_left, inner_smul_right,
      ← mul_assoc, hinv_c, hinv_c', Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, mul_pow, inv_pow]
    ring
  have hgt : z.2 < lin (fun x : Pt => full s (s - x.val) (1 - (s - x.val) / (s + 2))) z.1 := by
    rw [hz2, hlin_eq]; exact hstrict
  have hno_single : ¬ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2 := by
    rintro ⟨p, hd, hdom, hpass, hpz⟩
    let q : ℝ[X] := p.comp (C s - X)
    have ⟨hqd, hqe⟩ := shift_poly s p
    have hqdom : dominates s q := by
      intro t ht; rw [hqe t]
      simpa using hdom (s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hle := three (by linarith) hc hpass hqdom (hqd.trans hd)
    have hpoint : ∀ x : Pt, full s (s - x.val) (1 - (s - x.val) / (s + 2)) ≤ p.eval x.val := by
      intro x
      have h1 := hle (s - x.val) ⟨by linarith [x.property.2], by linarith [x.property.1]⟩
      simpa [hqe (s - x.val)] using h1
    have hmono : lin (fun x : Pt => full s (s - x.val) (1 - (s - x.val) / (s + 2))) z.1 ≤
        lin (fun x : Pt => p.eval x.val) z.1 := by
      simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hpoint x) (PhysPairs_positive s z hz_mem x)
    linarith
  refine ⟨hz_mem, hgt, hno_single, ?_⟩
  rintro ⟨p, hd, hdom, hp⟩
  apply hno_single
  refine ⟨p, hd, hdom, ?_, hp z hz_mem⟩
  have hcyc := hp (zCycPt s) (cycle_law_mem s)
  unfold pass
  have ⟨_, hqe⟩ := shift_poly s p
  rw [hqe (s - 2), hqe (s + 1)]
  have hlin_cyc : lin (fun x : Pt => p.eval x.val) (zCycPt s).1 =
      (32 / 3 : ℝ) * p.eval 2 + (16 / 3 : ℝ) * p.eval (-1) := by
    simp [zCycPt, lin, map_add, Finsupp.linearCombination_single, smul_eq_mul]
  rw [hlin_cyc] at hcyc
  simp only [show s - (s - 2) = 2 by ring, show s - (s + 1) = -1 by ring]
  linarith [show (zCycPt s).2 = s - 1 from rfl]

end Clone2.WitnessK3
