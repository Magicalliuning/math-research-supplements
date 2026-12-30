import GramMark

/-! Passing to independent left and right eigenbases for the two marked
rank-one forms. No commutation with the cross matrix is assumed. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.U117
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev SqM (I : Type) := Matrix I I ℂ
def mark (u : I → ℂ) : SqM I := vecMulVec u (star u)
def diagR (x : I → ℝ) : SqM I := diagonal fun i => (x i : ℂ)
def coordinates (U V X : SqM I) : SqM I := Uᴴ * X * V
def IsFrame (U : SqM I) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem mark_axes {u : I → ℂ} (hu : sqLen u ≤ 1) :
    ∃ (U : SqM I) (x : I → ℝ), IsFrame U ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ coordinates U U (mark u) = diagR x := by
  have hp : (mark u).PosSemidef := posSemidef_vecMulVec_self_star _
  let H := hp.isHermitian
  have ht : ∑ i, H.eigenvalues i = sqLen u := by
    have he := H.trace_eq_sum_eigenvalues
    have hm : (mark u).trace = (sqLen u : ℂ) := by
      rw [mark,trace_vecMulVec,dotProduct_comm,sqLen_dot]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    exact he.symm.trans hm
  refine ⟨H.eigenvectorUnitary,H.eigenvalues,
    ⟨H.eigenvectorUnitary.property.1,H.eigenvectorUnitary.property.2⟩,?_,?_⟩
  · intro i
    have hn : ∀ j, 0 ≤ H.eigenvalues j := hp.eigenvalues_nonneg
    exact ⟨hn i,(Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans (ht.trans_le hu)⟩
  · simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using!
      H.conjStarAlgAut_star_eigenvectorUnitary

omit [DecidableEq I] in
theorem coords_adj (U V X : SqM I) :
    (coordinates U V X)ᴴ = coordinates V U Xᴴ := by
  simp [coordinates,Matrix.mul_assoc]

theorem coords_mul {U V W : SqM I} (hv : IsFrame V) (A B : SqM I) :
    coordinates U V A * coordinates V W B = coordinates U W (A*B) := by
  unfold coordinates
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V, hv.2, Matrix.one_mul]

theorem coords_tr {U : SqM I} (hu : IsFrame U) (A : SqM I) :
    (coordinates U U A).trace = A.trace := by
  rw [coordinates,trace_mul_cycle, hu.2,Matrix.one_mul]

theorem coords_frob {U V : SqM I} (hu : IsFrame U) (hv : IsFrame V) (X : SqM I) :
    ‖coordinates U V X‖^2 = ‖X‖^2 := by
  apply Complex.ofReal_injective
  rw [← gram_trace, ← gram_trace,coords_adj,coords_mul hv,coords_tr hu]

end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem trace_mark (u : I → ℂ) (A : SqM I) :
    (mark u * A).trace = star u ⬝ᵥ (A *ᵥ u) := by
  rw [trace_mul_comm,mark,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

omit [DecidableEq I] in
theorem sandwich_mark (Y : SqM I) (v : I → ℂ) :
    Y * mark v * Yᴴ = mark (Y *ᵥ v) := by
  rw [mark,mul_vecMulVec,vecMulVec_mul,← star_mulVec,mark]

omit [DecidableEq I] in
theorem trace_two_marks (u v : I → ℂ) (Y : SqM I) :
    (mark u * Y * mark v * Yᴴ).trace.re = ‖star u ⬝ᵥ (Y *ᵥ v)‖^2 := by
  rw [Matrix.mul_assoc (mark u),Matrix.mul_assoc (mark u),sandwich_mark,trace_mark,
    mark,vecMulVec_mulVec,dotProduct_smul]
  let z := star u ⬝ᵥ (Y *ᵥ v)
  have he : star (Y *ᵥ v) ⬝ᵥ u = conj z := star_dotProduct _ _
  rw [he]
  change (z * conj z).re = ‖z‖^2
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def sqEntries (Y : SqM I) (ij : I × I) : ℝ := ‖Y ij.1 ij.2‖^2

theorem sum_sqEntries (Y : SqM I) : ∑ ij, sqEntries Y ij = ‖Y‖^2 := by
  rw [Fintype.sum_prod_type,fsum]
  rfl

theorem trace_diag_left (x : I → ℝ) (Z : SqM I) :
    ∑ ij : I × I, x ij.1 * sqEntries Z ij = (diagR x * Z * Zᴴ).trace.re := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply (N := Zᴴ),diagR,diagonal_mul,
    conjTranspose_apply,Complex.star_def,Complex.re_sum,mul_assoc,Complex.mul_conj,
    Finset.mul_sum,← Complex.ofReal_mul,Complex.ofReal_re,sqEntries,Complex.sq_norm]

theorem trace_diag_both (x y : I → ℝ) (Z : SqM I) :
    ∑ ij : I × I, (x ij.1*y ij.2) * sqEntries Z ij =
      (diagR x * Z * diagR y * Zᴴ).trace.re := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply (N := Zᴴ),diagR,mul_diagonal,
    diagonal_mul, conjTranspose_apply, Complex.star_def, Complex.re_sum,sqEntries]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (x i : ℂ)*Z i j*(y j : ℂ)*conj (Z i j) =
    ((x i : ℂ)*(y j : ℂ))*(Z i j * conj (Z i j)) by ring]
  rw [Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem coord_left {U V : SqM I} (hu : IsFrame U) (hv : IsFrame V)
    {x : I → ℝ} {u : I → ℂ} (hx : coordinates U U (mark u) = diagR x) (Y : SqM I) :
    ∑ ij : I × I, x ij.1 * sqEntries (coordinates U V Y) ij = sqLen (Yᴴ *ᵥ u) := by
  rw [trace_diag_left,← hx,coords_adj,coords_mul hu,coords_mul hv,coords_tr hu,
    Matrix.mul_assoc,trace_mark,eval_gram,Complex.ofReal_re]

theorem coord_right {U V : SqM I} (hu : IsFrame U) (hv : IsFrame V)
    {y : I → ℝ} {v : I → ℂ} (hy : coordinates V V (mark v) = diagR y) (Y : SqM I) :
    ∑ ij : I × I, y ij.2 * sqEntries (coordinates U V Y) ij = sqLen (Y *ᵥ v) := by
  have h := coord_left hv hu hy Yᴴ
  rw [conjTranspose_conjTranspose,← coords_adj] at h
  rw [Fintype.sum_prod_type_right]
  rw [Fintype.sum_prod_type] at h
  simpa [sqEntries] using h

theorem coord_both {U V : SqM I} (hu : IsFrame U) (hv : IsFrame V)
    {x y : I → ℝ} {u v : I → ℂ} (hx : coordinates U U (mark u) = diagR x)
    (hy : coordinates V V (mark v) = diagR y) (Y : SqM I) :
    ∑ ij : I × I, (x ij.1*y ij.2)*sqEntries (coordinates U V Y) ij =
      ‖star u ⬝ᵥ (Y *ᵥ v)‖^2 := by
  rw [trace_diag_both,← hx,← hy,coords_adj,coords_mul hu,coords_mul hv,coords_mul hv,
    coords_tr hu,trace_two_marks]

def realEntries (X Y : SqM I) (ij : I × I) : ℝ := (X ij.1 ij.2 * conj (Y ij.1 ij.2)).re

theorem coord_pair {U V : SqM I} (hu : IsFrame U) (hv : IsFrame V) (X Y : SqM I) :
    ∑ ij, realEntries (coordinates U V X) (coordinates U V Y) ij = (X * Yᴴ).trace.re := by
  rw [← coords_tr hu (X * Yᴴ), ← coords_mul hv,← coords_adj]
  simp only [Fintype.sum_prod_type,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.re_sum,realEntries]

omit [Fintype I] [DecidableEq I] in
theorem realEntries_le (X Y : SqM I) (i : I × I) :
    realEntries X Y i ^ 2 ≤ sqEntries Y i * sqEntries X i := by
  have hl := Complex.abs_re_le_norm (X i.1 i.2 * conj (Y i.1 i.2))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,norm_mul,RCLike.norm_conj,mul_pow,mul_comm (‖X i.1 i.2‖^2)] at hs
  exact hs

#print axioms coord_both
#print axioms coord_pair
end Qutrit.U117
