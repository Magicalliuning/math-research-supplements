import Spectral
import Mathlib.Analysis.Matrix.Order

/-! Lifting the finite design to *indefinite* block-positive operators.
Each local slice of the witness is tested on arbitrary complex vectors. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
namespace Qutrit

abbrev LocalOp := Matrix Tri Tri ℂ

def smallOuter (a : LocalVec) : LocalOp := vecMulVec a (star a)

def place (a : LocalVec) : LocalOp →ₗ[ℝ] Op where
  toFun B := Matrix.of fun i j => a i.1 * conj (a j.1) * B i.2 j.2
  map_add' B C := by ext; simp [mul_add]
  map_smul' r B := by ext; simp [Complex.real_smul]; ring

theorem place_small (a z : LocalVec) :
    place a (smallOuter z) = outer (productVec a z) := by
  ext i j
  change a i.1 * conj (a j.1) * smallOuter z i.2 j.2 = _
  simp [smallOuter, outer, productVec, vecMulVec_apply]
  ring

theorem sep_place (a : LocalVec) {B : LocalOp} (hb : B.PosSemidef) :
    Sep (place a B) := by
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  have he : B = ∑ i, smallOuter (Cᴴ.col i) := by
    rw [hc, star_eq_conjTranspose]
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, smallOuter, vecMulVec_apply, col_apply]
  rw [he, map_sum]
  simp_rw [place_small]
  exact Sep.sum _ fun _ => Sep.product _ _

def ip (z y : LocalVec) : ℂ := star z ⬝ᵥ y

theorem wedge_ip (z y : LocalVec) (r : Tri) :
    ip (wedge z r) y = -conj (ip z (wedge y r)) := by
  fin_cases r <;> simp [ip, wedge, dotProduct, Fin.sum_univ_succ]

theorem compress_ip (z : Ket) (n : Fin 12) (y : LocalVec) :
    ip (compress z n) y = overlap z (productVec (sample n) y) := by
  simp only [ip, overlap, dotProduct, compress, coeff, colV, productVec, Pi.star_apply,
    Complex.star_def, map_sum, map_mul, starRingEnd_self_apply, Fintype.sum_prod_type_right,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem small_quad (z y : LocalVec) :
    star y ⬝ᵥ (smallOuter z *ᵥ y) = (Complex.normSq (ip z y) : ℂ) := by
  have he : star y ⬝ᵥ z = conj (ip z y) := by simp [ip, dotProduct, mul_comm]
  rw [smallOuter, vecMulVec_mulVec, dotProduct_smul, he]
  change conj (ip z y) * ip z y = _
  rw [mul_comm, Complex.mul_conj]

def localMix (w : Spec) (z : Fin 9 → LocalVec) : LocalOp :=
  ∑ i, w i • smallOuter (z i)

theorem local_psd (w : Spec) (z : Fin 9 → LocalVec)
    (h : ∀ y, 0 ≤ ∑ i, w i * Complex.normSq (ip (z i) y)) :
    (localMix w z).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    intro i j
    simp [localMix, Matrix.sum_apply, Matrix.smul_apply, smallOuter, vecMulVec_apply,
      Complex.real_smul, mul_comm]
  · intro y
    have he : star y ⬝ᵥ (localMix w z *ᵥ y) =
        ((∑ i, w i * Complex.normSq (ip (z i) y) : ℝ) : ℂ) := by
      simp only [localMix, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
        dotProduct_smul, small_quad, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [he]
    exact_mod_cast h y

#print axioms local_psd
end Qutrit

namespace Qutrit
open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

theorem pack_block {Z : Fin 9 → Ket} {w : Spec}
    (hb : ∀ a b : LocalVec, 0 ≤ ∑ i, w i * Complex.normSq (overlap (Z i) (productVec a b))) :
    Sep (∑ i, w i • pack (Z i)) := by
  simp only [pack, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Sep.sum
  intro n
  rw [Finset.sum_comm]
  apply Sep.sum
  intro r
  let z := fun i => wedge (compress (Z i) n) r
  have hp : (localMix w z).PosSemidef := by
    apply local_psd
    intro y
    simpa only [z, wedge_ip, compress_ip, map_neg, Complex.normSq_neg, Complex.normSq_conj]
      using hb (sample n) (wedge y r)
  have hs := sep_place (sample n) hp
  simp only [localMix, map_sum, map_smul, place_small, z] at hs
  exact hs

theorem flip_overlap (v : Ket) (a b : LocalVec) :
    overlap (flipV v) (productVec a b) = overlap v (productVec b a) := by
  unfold overlap dotProduct
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp [flipV, productVec, mul_comm]

theorem witness_complement {V : Frame} (hv : Unitary V) {w : Spec} (hb : Block V w) :
    Sep ((∑ i, w i) • (1 : Op) - orbit V w) := by
  have h1 := pack_block (Z := V.col) (w := w) hb
  have h2 := (pack_block (Z := fun i => flipV (V.col i)) (w := w)
    (by intro a b; simp_rw [flip_overlap]; exact hb b a)).flip
  have h3 := Sep.add h1 h2
  have hflip : swapOp (∑ i, w i • pack (flipV (V.col i))) =
      ∑ i, w i • swapOp (pack (flipV (V.col i))) := by
    ext i j
    simp [swapOp, Matrix.sum_apply]
  rw [hflip, ← Finset.sum_add_distrib] at h3
  have hpair (i : Fin 9) :
      w i • pack (V.col i) + w i • swapOp (pack (flipV (V.col i))) =
      (8 : ℝ) • (w i • (1 : Op) - w i • outer (V.col i)) := by
    rw [← smul_add, pack_pair, column_mass hv, one_smul, smul_comm, smul_sub]
  simp_rw [hpair, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← expansion] at h3
  have h4 := Sep.scale (show 0 ≤ (8 : ℝ)⁻¹ by norm_num) h3
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (8 : ℝ) ≠ 0), one_smul] using h4

theorem witness_purity {V : Frame} (hv : Unitary V) {w : Spec} (hb : Block V w) :
    (∑ i, w i ^ 2) ≤ (∑ i, w i)^2 := by
  have h := (witness_complement hv hb).evaluate ((block_iff V w).mp hb)
  have htr : pairing (orbit V w) 1 = ∑ i, w i := by
    change tr (orbit V w * 1) = _
    rw [Matrix.mul_one, trace_orbit hv]
  rw [map_sub, map_smul, htr, smul_eq_mul, spectral_equal hv] at h
  simpa only [sq] using sub_nonneg.mp h

#print axioms witness_complement
#print axioms witness_purity
end Qutrit
