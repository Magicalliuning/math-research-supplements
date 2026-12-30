import Dual
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Convex.Birkhoff

/-! Hermitian witnesses, eigenvalues and reduction of the frame inequality. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit

def pairing (A : Op) : TestFn where
  toFun M := tr (A * M)
  map_add' M N := by rw [Matrix.mul_add, map_add]
  map_smul' r M := by rw [Matrix.mul_smul, map_smul]; rfl

def raw (F : TestFn) : Op :=
  Matrix.of fun i j => (F (Matrix.single j i 1) : ℂ) -
    (F (Matrix.single j i Complex.I) : ℂ) * Complex.I

theorem raw_entry (F : TestFn) (i j : Ix) (z : ℂ) :
    pairing (raw F) (Matrix.single i j z) = F (Matrix.single i j z) := by
  change (Matrix.trace (raw F * Matrix.single i j z)).re = _
  rw [Matrix.trace_mul_single]
  have he : Matrix.single i j z = z.re • (Matrix.single i j 1 : Op) +
      z.im • (Matrix.single i j Complex.I : Op) := by
    rw [smul_single, smul_single, ← single_add, Complex.real_smul, Complex.real_smul,
      mul_one, Complex.re_add_im]
  conv_rhs => rw [he, map_add, map_smul, map_smul]
  simp [raw]
  ring

theorem raw_repr (F : TestFn) (A : Op) : pairing (raw F) A = F A := by
  rw [matrix_eq_sum_single A]
  simp only [map_sum, raw_entry]

def witness (F : TestFn) : Op := (2 : ℝ)⁻¹ • (raw F + (raw F)ᴴ)

theorem witness_hermitian (F : TestFn) : (witness F).IsHermitian := by
  unfold witness
  apply IsHermitian.smul _ (by rfl)
  unfold IsHermitian
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem herm_repr (F : TestFn) {M : Op} (hm : M.IsHermitian) :
    pairing (witness F) M = F M := by
  have he : tr ((raw F)ᴴ * M) = tr (raw F * M) := by
    change (Matrix.trace ((raw F)ᴴ * M)).re = (Matrix.trace (raw F * M)).re
    rw [trace_mul_comm, ← hm.eq, ← conjTranspose_mul, trace_conjTranspose, hm.eq]
    rfl
  change tr (witness F * M) = _
  rw [witness, Matrix.smul_mul, Matrix.add_mul, map_smul, map_add, he]
  change (2 : ℝ)⁻¹ * (pairing (raw F) M + pairing (raw F) M) = _
  rw [raw_repr]
  ring

theorem outer_hermitian (v : Ket) : (outer v).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [outer, vecMulVec_apply, mul_comm]

theorem witness_diag (F : TestFn) (U : Frame) :
    prices (pairing (witness F)) U = prices F U := by
  funext i
  exact herm_repr F (outer_hermitian _)

#print axioms herm_repr
end Qutrit

namespace Qutrit
open Matrix
open scoped ComplexConjugate

theorem decompose {W : Op} (hw : W.IsHermitian) :
    ∃ (U : Frame) (w : Spec), Unitary U ∧ Monotone w ∧ W = orbit U w := by
  let e : Fin 9 ≃ Ix := Fintype.equivOfCardEq (by decide)
  let f := hw.eigenvalues ∘ e
  let σ := Tuple.sort f
  let g : Fin 9 ≃ Ix := σ.trans e
  let B : Op := hw.eigenvectorUnitary
  have hb : Bᴴ * B = 1 := hw.eigenvectorUnitary.property.1
  have hc : B * Bᴴ = 1 := hw.eigenvectorUnitary.property.2
  refine ⟨B.submatrix id g, f ∘ σ, ⟨?_, ?_⟩, Tuple.monotone_sort f, ?_⟩
  · change Bᴴ.submatrix g id * B.submatrix id g = 1
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hb, submatrix_one_equiv]
  · change B.submatrix id g * Bᴴ.submatrix g id = 1
    rw [submatrix_mul_equiv, hc, submatrix_id_id]
  · have hd : W = B * diagonal (fun i => (hw.eigenvalues i : ℂ)) * Bᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using! hw.spectral_theorem
    ext i j
    conv_lhs => rw [hd, Matrix.mul_apply, ← g.sum_comp]
    rw [orbit, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_diagonal, mul_diagonal]
    rfl

def overlap (v z : Ket) : ℂ := star v ⬝ᵥ z

theorem trace_pair (v z : Ket) :
    tr (outer v * outer z) = Complex.normSq (overlap v z) := by
  have hh : v ⬝ᵥ star z = conj (star v ⬝ᵥ z) := by
    simp [dotProduct, map_sum]
  change (Matrix.trace (outer v * outer z)).re = _
  rw [outer, outer, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, hh,
    smul_eq_mul, Complex.mul_conj]
  rfl

theorem spectral_price (V : Frame) (w : Spec) (z : Ket) :
    pairing (orbit V w) (outer z) =
      ∑ k, w k * Complex.normSq (overlap (V.col k) z) := by
  change tr (orbit V w * outer z) = _
  rw [expansion, Matrix.sum_mul, map_sum]
  simp only [Matrix.smul_mul, map_smul, smul_eq_mul, trace_pair]

theorem overlap_matrix (V U : Frame) (k i : Fin 9) :
    overlap (V.col k) (U.col i) = (Vᴴ * U) k i := by
  simp [overlap, dotProduct, col_apply, Matrix.mul_apply]

theorem exact_prices {V : Frame} (hv : Unitary V) (w : Spec) :
    prices (pairing (orbit V w)) V = w := by
  funext i
  simp [prices, spectral_price, overlap_matrix, hv.1, one_apply, apply_ite Complex.normSq]

def transition (V U : Frame) : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i k =>
  Complex.normSq ((Vᴴ * U) k i)

theorem doubly {V U : Frame} (hv : Unitary V) (hu : Unitary U) :
    transition V U ∈ doublyStochastic ℝ (Fin 9) := by
  let A := Vᴴ * U
  have h1 : Aᴴ * A = 1 := by
    unfold A
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hv.2, Matrix.one_mul, hu.1]
  have h2 : A * Aᴴ = 1 := by
    unfold A
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hu.2, Matrix.one_mul, hv.1]
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => Complex.normSq_nonneg _, fun i => ?_, fun i => ?_⟩
  · have he := congrArg (fun M => ((M : Matrix (Fin 9) (Fin 9) ℂ) i i).re) h1
    change ∑ k, Complex.normSq (A k i) = 1
    simpa [Matrix.mul_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using he
  · have he := congrArg (fun M => ((M : Matrix (Fin 9) (Fin 9) ℂ) i i).re) h2
    change ∑ k, Complex.normSq (A i k) = 1
    simpa [Matrix.mul_apply, Complex.re_sum, Complex.mul_conj] using he

#print axioms decompose
#print axioms doubly
end Qutrit
