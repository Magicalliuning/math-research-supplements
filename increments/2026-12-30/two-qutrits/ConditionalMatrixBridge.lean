import ConditionalBlocks
import ConditionalSoundness
import ConditionalCertTilt
import ConditionalCertTilt2
import BernsteinBridge

/-! Matrix-level bridge connecting:
- `ConditionalBlocks` (`lem_physical_diagonal`, `lem_blocks`, `blkJ_frobSq_le`,
  `blkD_add_blkH_le`, `lem_elementary_scalar`, `elementary_493`),
- `ConditionalSoundness` + `ConditionalCertTilt` + `ConditionalCertTilt2` (`lem:extensions`),
- `BernsteinBridge` (`lem_norm_cert`, unconditional `NormCertHyp`),

via the explicit `9 × 9` unitary isometry `isoMat g V` decomposing `ℂ³ ⊗ ℂ³` into
`ℂ X ⊕ ArmA ⊕ ArmB ⊕ Corner(X⊥)`.

Exports unconditional purity bounds for every aligned block-positive operator `W`
with `W *ᵥ schmidtVec s = schmidtVec s` and `W.trace.re = 1 + ε`:
- `lem_elementary_493_aligned` (`0.42 ≤ g ≤ 0.715 ⇒ frobSq K ≤ 4.93 * ε^2`)
- `lem_extensions_tilt_150` (`0.38 ≤ g ≤ 0.715 ∧ 0.15 ≤ ε ⇒ frobSq K ≤ 4.74 * ε^2`)
- `lem_extensions_tilt_210` (`0.38 ≤ g ≤ 0.715 ∧ 0.21 ≤ ε ⇒ frobSq K ≤ 4.45 * ε^2`)
- `lem_norm_cert_aligned` (`0.715 ≤ g ∧ s 2 ≤ s 1 ≤ s 0 ⇒ frobSq K ≤ 4.02 * ε^2`)
as well as all exact aligned block identities needed for `Comparison.lean`. -/

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real Kronecker ComplexConjugate BigOperators

namespace Qutrit.ConditionalMatrixBridge
open Qutrit Qutrit.Wick Qutrit.Fourth Qutrit.Six Qutrit.RowBounds
open Qutrit.ConditionalBlocks Qutrit.ConditionalSoundness Qutrit.ConditionalChecker

/-! ### 1. Basic Frobenius-norm and `2 × 2` PSD helpers -/

def frobSqRect {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ 2

theorem frobSqRect_eq_trace_re {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    frobSqRect M = (M * Mᴴ).trace.re := by
  simp only [frobSqRect, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem frobSq_eq_frobSqRect {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) :
    frobSq M = frobSqRect M := by
  rw [frobSq_eq_sum]
  simp only [frobSqRect, Complex.normSq_eq_norm_sq]

theorem frobSq_scale {ι : Type} [Fintype ι] (c : ℝ) (M : Matrix ι ι ℂ) :
    frobSq ((c : ℂ) • M) = c ^ 2 * frobSq M := by
  simp only [frobSq_eq_frobSqRect, frobSqRect, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem frobSqRect_scale {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℝ) (M : Matrix ι κ ℂ) :
    frobSqRect ((c : ℂ) • M) = c ^ 2 * frobSqRect M := by
  simp only [frobSqRect, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem trace_unitary_conj {ι : Type} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) :
    (Uᴴ * M * U).trace = M.trace := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]

theorem frobSq_unitary_conj {ι : Type} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) :
    frobSq (Uᴴ * M * U) = frobSq M := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  rw [frobSq_eq_frobSqRect, frobSq_eq_frobSqRect, frobSqRect_eq_trace_re, frobSqRect_eq_trace_re]
  congr 1
  have h1 : (Uᴴ * M * U) * (Uᴴ * M * U)ᴴ = Uᴴ * (M * Mᴴ) * U := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  rw [h1, trace_unitary_conj hU]

theorem psd2_frobSq_le {M : Mat2} (hM : M.PosSemidef) :
    frobSq M ≤ (M.trace.re) ^ 2 := by
  have h00 : 0 ≤ (M 0 0).re := (Complex.nonneg_iff.mp (hM.diag_nonneg)).1
  have h11 : 0 ≤ (M 1 1).re := (Complex.nonneg_iff.mp (hM.diag_nonneg)).1
  have h00i : (M 0 0).im = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg)).2.symm
  have h11i : (M 1 1).im = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg)).2.symm
  have h10 : M 1 0 = conj (M 0 1) := by
    have h := hM.isHermitian.apply 1 0
    simpa [conjTranspose_apply] using h.symm
  set m00 : ℝ := (M 0 0).re
  set m11 : ℝ := (M 1 1).re
  have hM00_eq : M 0 0 = (m00 : ℂ) := Complex.ext rfl (by simp [h00i])
  have hM11_eq : M 1 1 = (m11 : ℂ) := Complex.ext rfl (by simp [h11i])
  have hdet : ‖M 0 1‖ ^ 2 ≤ m00 * m11 := by
    by_cases h0 : m00 = 0
    · have hM00 : M 0 0 = 0 := by rw [hM00_eq, h0, Complex.ofReal_zero]
      by_contra hlt
      push Not at hlt
      have hne : M 0 1 ≠ 0 := by
        intro h; rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hlt; nlinarith
      let w : Vec2 := ![-(↑(m11 + 1) : ℂ) * M 0 1, ((‖M 0 1‖ ^ 2 : ℝ) : ℂ)]
      have hpos := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg w)).1
      have hval : (star w ⬝ᵥ (M *ᵥ w)).re =
          -2 * (m11 + 1) * ‖M 0 1‖ ^ 4 + m11 * ‖M 0 1‖ ^ 4 := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, hM00, hM11_eq, h10, zero_mul, zero_add]
        have hcc : conj (M 0 1) * M 0 1 = ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow]
        simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
        have hsimp :
            -((m11 + 1 : ℝ) : ℂ) * conj (M 0 1) * (M 0 1 * ((‖M 0 1‖ ^ 2 : ℝ) : ℂ)) +
            ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) *
              (conj (M 0 1) * (-((m11 + 1 : ℝ) : ℂ) * M 0 1) +
                (m11 : ℂ) * ((‖M 0 1‖ ^ 2 : ℝ) : ℂ)) =
            ((-2 * (m11 + 1) * ‖M 0 1‖ ^ 4 + m11 * ‖M 0 1‖ ^ 4 : ℝ) : ℂ) := by
          calc _ = -((m11 + 1 : ℝ) : ℂ) * (conj (M 0 1) * M 0 1) * ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) -
                   ((m11 + 1 : ℝ) : ℂ) * (conj (M 0 1) * M 0 1) * ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) +
                   (m11 : ℂ) * ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) * ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) := by ring
            _ = _ := by rw [hcc]; push_cast; ring
        rw [hsimp, Complex.ofReal_re]
      have hnp : 0 < ‖M 0 1‖ ^ 4 := by
        have : 0 < ‖M 0 1‖ := norm_pos_iff.mpr hne
        positivity
      rw [hval] at hpos
      nlinarith
    · have h0p : 0 < m00 := lt_of_le_of_ne h00 (Ne.symm h0)
      let w : Vec2 := ![-(M 0 1), (m00 : ℂ)]
      have hpos := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg w)).1
      have hval : (star w ⬝ᵥ (M *ᵥ w)).re =
          m00 * (m00 * m11 - ‖M 0 1‖ ^ 2) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, hM00_eq, hM11_eq, h10, Complex.star_def, map_neg,
          Complex.conj_ofReal]
        have hcc : conj (M 0 1) * M 0 1 = ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow]
        have hsimp :
            -conj (M 0 1) * ((m00 : ℂ) * -M 0 1 + M 0 1 * (m00 : ℂ)) +
            (m00 : ℂ) * (conj (M 0 1) * -M 0 1 + (m11 : ℂ) * (m00 : ℂ)) =
            ((m00 * (m00 * m11 - ‖M 0 1‖ ^ 2) : ℝ) : ℂ) := by
          calc _ = -(m00 : ℂ) * (conj (M 0 1) * M 0 1) +
                   (m00 : ℂ) * (m00 : ℂ) * (m11 : ℂ) := by ring
            _ = _ := by rw [hcc]; push_cast; ring
        rw [hsimp, Complex.ofReal_re]
      rw [hval] at hpos
      nlinarith
  have hfrob : frobSq M = m00 ^ 2 + m11 ^ 2 + 2 * ‖M 0 1‖ ^ 2 := by
    rw [frobSq_eq_sum]
    simp only [Fin.sum_univ_two, h10, Complex.normSq_eq_norm_sq, Complex.norm_conj]
    have h0' : ‖M 0 0‖ ^ 2 = m00 ^ 2 := by
      rw [hM00_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1' : ‖M 1 1‖ ^ 2 = m11 ^ 2 := by
      rw [hM11_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h0', h1']; ring
  have htr : M.trace.re = m00 + m11 := by
    simp [Matrix.trace, diag_apply, Fin.sum_univ_two, m00, m11]
  rw [hfrob, htr]; nlinarith

/-! ### 2. The `9 × 9` Unitary Isometry `isoMat g V` into `{X} ⊕ ArmA ⊕ ArmB ⊕ Corner(X⊥)` -/

/-- Columns of the unitary basis change from standard product basis to
`{X, ArmA, ArmB, perpCorner(R⁻¹ e_p)}`. -/
def isoCol (g : ℝ) (V : Vec4) : T × T → (T × T → ℂ)
  | (0, 0) => ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • topVec g V
  | (0, ⟨j + 1, hj⟩) => Pi.single (0, ⟨j + 1, hj⟩) 1
  | (⟨i + 1, hi⟩, 0) => Pi.single (⟨i + 1, hi⟩, 0) 1
  | (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) =>
      perpCorner g V (cornerRInv g V *ᵥ Pi.single (⟨i, by omega⟩, ⟨j, by omega⟩) 1)

def isoMat (g : ℝ) (V : Vec4) : Big :=
  Matrix.of fun p q => isoCol g V q p

theorem dot_liftCorner (z₁ z₂ : Vec4) :
    star (liftCorner z₁) ⬝ᵥ liftCorner z₂ = star z₁ ⬝ᵥ z₂ := by
  simp only [dotProduct, liftCorner, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp

theorem dot_topVec_topVec (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) :
    star (topVec g V) ⬝ᵥ topVec g V = ((1 + g ^ 2 : ℝ) : ℂ) := by
  have h1 : star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ liftCorner V = 0 := by
    simp [dotProduct, liftCorner, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h2 : star (liftCorner V) ⬝ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ) = 0 := by
    simp [dotProduct, liftCorner, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h3 : star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  dsimp only [topVec]
  rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    h1, h2, h3, dot_liftCorner, hV]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

theorem dot_topVec_perpCorner (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) (z : Vec4) :
    star (topVec g V) ⬝ᵥ perpCorner g V z = 0 := by
  have h1 : star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ liftCorner z = 0 := by
    simp [dotProduct, liftCorner, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h2 : star (liftCorner V) ⬝ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ) = 0 := by
    simp [dotProduct, liftCorner, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h3 : star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  dsimp only [topVec, perpCorner]
  rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    h1, h2, h3, dot_liftCorner]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, Complex.star_def,
    Complex.conj_ofReal]
  ring

theorem dot_perpCorner_perpCorner (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) (z₁ z₂ : Vec4) :
    star (perpCorner g V z₁) ⬝ᵥ perpCorner g V z₂ =
      star z₁ ⬝ᵥ ((cornerR g V * cornerR g V) *ᵥ z₂) := by
  have h1 : star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ liftCorner z₂ = 0 := by
    simp [dotProduct, liftCorner, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h2 : star (liftCorner z₁) ⬝ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ) = 0 := by
    simp [dotProduct, liftCorner, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h3 : star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  dsimp only [perpCorner]
  rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    h1, h2, h3, dot_liftCorner, cornerR_mul_self g hV, add_mulVec, one_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul]
  have hP : star z₁ ⬝ᵥ (vecMulVec V (star V) *ᵥ z₂) = (star z₁ ⬝ᵥ V) * (star V ⬝ᵥ z₂) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hconj : star (star V ⬝ᵥ z₁) = star z₁ ⬝ᵥ V := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hP]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, star_mul', star_neg,
    Complex.star_def, Complex.conj_ofReal, hconj]
  push_cast; ring

theorem isoMat_unitary (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) :
    (isoMat g V)ᴴ * isoMat g V = 1 := by
  have hR_herm : (cornerR g V).IsHermitian := by
    ext p q
    simp only [cornerR, conjTranspose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Pi.star_apply, star_star]
    by_cases hpq : p = q <;> simp [hpq, eq_comm, mul_comm]
  have hRi_herm : (cornerRInv g V).IsHermitian := by
    ext p q
    simp only [cornerRInv, conjTranspose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Pi.star_apply, star_star]
    by_cases hpq : p = q <;> simp [hpq, eq_comm, mul_comm]
  have hRRi := cornerR_mul_inv g hV
  have hRiR : cornerRInv g V * cornerR g V = 1 := mul_eq_one_comm.mp hRRi
  have hr_pos : 0 < Real.sqrt (1 + g ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : (Real.sqrt (1 + g ^ 2) : ℂ) ^ 2 = ((1 + g ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + g ^ 2)
  have hEntry (p q : T × T) : ((isoMat g V)ᴴ * isoMat g V) p q = star (isoCol g V p) ⬝ᵥ isoCol g V q := by
    simp [Matrix.mul_apply, isoMat, conjTranspose_apply, dotProduct]
  have hArmA_top (b : ℕ) (hb : b + 1 < 3) :
      star (Pi.single ((0 : T), (⟨b + 1, hb⟩ : T)) (1 : ℂ)) ⬝ᵥ topVec g V = 0 := by
    have hne : ((0 : T), (⟨b + 1, hb⟩ : T)) ≠ (0, 0) := by
      intro h; exact absurd (congrArg (fun x : T × T => x.2.val) h) (by simp)
    simp [dotProduct, topVec, liftCorner, Pi.single_apply, hne]
  have hArmB_top (a : ℕ) (ha : a + 1 < 3) :
      star (Pi.single ((⟨a + 1, ha⟩ : T), (0 : T)) (1 : ℂ)) ⬝ᵥ topVec g V = 0 := by
    have hne : ((⟨a + 1, ha⟩ : T), (0 : T)) ≠ (0, 0) := by
      intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp)
    simp [dotProduct, topVec, liftCorner, Pi.single_apply, hne]
  have hArmA_perp (b : ℕ) (hb : b + 1 < 3) (z : Vec4) :
      star (Pi.single ((0 : T), (⟨b + 1, hb⟩ : T)) (1 : ℂ)) ⬝ᵥ perpCorner g V z = 0 := by
    have hne : ((0 : T), (⟨b + 1, hb⟩ : T)) ≠ (0, 0) := by
      intro h; exact absurd (congrArg (fun x : T × T => x.2.val) h) (by simp)
    simp [dotProduct, perpCorner, liftCorner, Pi.single_apply, hne]
  have hArmB_perp (a : ℕ) (ha : a + 1 < 3) (z : Vec4) :
      star (Pi.single ((⟨a + 1, ha⟩ : T), (0 : T)) (1 : ℂ)) ⬝ᵥ perpCorner g V z = 0 := by
    have hne : ((⟨a + 1, ha⟩ : T), (0 : T)) ≠ (0, 0) := by
      intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp)
    simp [dotProduct, perpCorner, liftCorner, Pi.single_apply, hne]
  have hsymm : ∀ {a b : T × T → ℂ}, star a ⬝ᵥ b = 0 → star b ⬝ᵥ a = 0 := by
    intro a b h
    have hs := congrArg star h
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at hs
    rw [← hs]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [hEntry, Matrix.one_apply]
  rcases a₁ with ⟨_ | a₁, ha₁⟩ <;> rcases b₁ with ⟨_ | b₁, hb₁⟩ <;>
  rcases a₂ with ⟨_ | a₂, ha₂⟩ <;> rcases b₂ with ⟨_ | b₂, hb₂⟩
  · -- (0,0), (0,0)
    simp only [isoCol, star_smul, smul_dotProduct, dotProduct_smul, dot_topVec_topVec g hV,
      smul_eq_mul, ↓reduceIte]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← hr_sq]
    have hrne : (Real.sqrt (1 + g ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hrne]
  · -- (0,0), (0, b₂+1)
    simp only [isoCol, star_smul, smul_dotProduct, smul_eq_mul,
      hsymm (hArmA_top b₂ hb₂), mul_zero]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.2.val) h) (by simp))]
  · -- (0,0), (a₂+1, 0)
    simp only [isoCol, star_smul, smul_dotProduct, smul_eq_mul,
      hsymm (hArmB_top a₂ ha₂), mul_zero]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp))]
  · -- (0,0), corner
    simp only [isoCol, star_smul, smul_dotProduct, smul_eq_mul, dot_topVec_perpCorner g hV, mul_zero]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp))]
  · -- (0, b₁+1), (0,0)
    simp only [isoCol, dotProduct_smul, smul_eq_mul, hArmA_top b₁ hb₁, mul_zero]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.2.val) h) (by simp))]
  · -- (0, b₁+1), (0, b₂+1)
    simp only [isoCol, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : ((0 : T), (⟨b₁ + 1, hb₁⟩ : T)) = (0, ⟨b₂ + 1, hb₂⟩) <;> simp [h, eq_comm]
  · -- (0, b₁+1), (a₂+1, 0)
    simp only [isoCol, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hne : ((0 : T), (⟨b₁ + 1, hb₁⟩ : T)) ≠ (⟨a₂ + 1, ha₂⟩, 0) := by
      intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp)
    simp [hne, hne.symm]
  · -- (0, b₁+1), corner
    simp only [isoCol, hArmA_perp b₁ hb₁]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp))]
  · -- (a₁+1, 0), (0,0)
    simp only [isoCol, dotProduct_smul, smul_eq_mul, hArmB_top a₁ ha₁, mul_zero]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp))]
  · -- (a₁+1, 0), (0, b₂+1)
    simp only [isoCol, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hne : ((⟨a₁ + 1, ha₁⟩ : T), (0 : T)) ≠ (0, ⟨b₂ + 1, hb₂⟩) := by
      intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp)
    simp [hne, hne.symm]
  · -- (a₁+1, 0), (a₂+1, 0)
    simp only [isoCol, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : ((⟨a₁ + 1, ha₁⟩ : T), (0 : T)) = (⟨a₂ + 1, ha₂⟩, 0) <;> simp [h, eq_comm]
  · -- (a₁+1, 0), corner
    simp only [isoCol, hArmB_perp a₁ ha₁]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.2.val) h) (by simp))]
  · -- corner, (0,0)
    simp only [isoCol, dotProduct_smul, smul_eq_mul, hsymm (dot_topVec_perpCorner g hV _), mul_zero]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp))]
  · -- corner, (0, b₂+1)
    simp only [isoCol, hsymm (hArmA_perp b₂ hb₂ _)]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp))]
  · -- corner, (a₂+1, 0)
    simp only [isoCol, hsymm (hArmB_perp a₂ ha₂ _)]
    rw [if_neg (by intro h; exact absurd (congrArg (fun x : T × T => x.2.val) h) (by simp))]
  · -- corner, corner
    simp only [isoCol, dot_perpCorner_perpCorner g hV]
    rw [star_mulVec, hRi_herm.eq, mulVec_mulVec, Matrix.mul_assoc, hRRi,
      Matrix.mul_one, dotProduct_mulVec, Matrix.vecMul_vecMul, hRiR, Matrix.vecMul_one]
    simp only [dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hiff : ((⟨a₁, by omega⟩ : Fin 2), (⟨b₁, by omega⟩ : Fin 2)) =
        (⟨a₂, by omega⟩, ⟨b₂, by omega⟩) ↔
        ((⟨a₁ + 1, ha₁⟩ : T), (⟨b₁ + 1, hb₁⟩ : T)) = (⟨a₂ + 1, ha₂⟩, ⟨b₂ + 1, hb₂⟩) := by
      constructor <;> intro h <;>
        (rcases Prod.mk.inj h with ⟨h1, h2⟩;
         ext <;> simp only [Fin.mk.injEq] at h1 h2 ⊢ <;> omega)
    by_cases h : ((⟨a₁ + 1, ha₁⟩ : T), (⟨b₁ + 1, hb₁⟩ : T)) = (⟨a₂ + 1, ha₂⟩, ⟨b₂ + 1, hb₂⟩)
    · rw [if_pos h, if_pos (hiff.mpr h).symm]; simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'.symm))]; simp

/-! ### 3. Block Decomposition of `K` in `isoMat g V` Coordinates -/

theorem isoConj_entry (g : ℝ) (V : Vec4) (M : Big) (p q : T × T) :
    ((isoMat g V)ᴴ * M * isoMat g V) p q =
      star (isoCol g V p) ⬝ᵥ (M *ᵥ isoCol g V q) := by
  simp only [Matrix.mul_apply, isoMat, conjTranspose_apply, of_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem perpCorner_linear (g : ℝ) (V : Vec4) (z : Vec4) :
    perpCorner g V z = ∑ p : Fin 2 × Fin 2, z p • perpCorner g V (Pi.single p 1) := by
  ext ⟨a, b⟩
  simp only [perpCorner, liftCorner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases a with ⟨_ | a, ha⟩ <;> rcases b with ⟨_ | b, hb⟩
  · simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  · simp
  · simp
  · have hne : ((⟨a + 1, ha⟩ : T), (⟨b + 1, hb⟩ : T)) ≠ (0, 0) := by
      intro h; exact absurd (congrArg (fun x : T × T => x.1.val) h) (by simp)
    simp only [hne, ↓reduceIte, mul_zero, zero_add, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    have : ∑ x : Fin 2 × Fin 2, z x * (if (⟨a, by omega⟩, ⟨b, by omega⟩) = x then (1 : ℂ) else 0) =
        z (⟨a, by omega⟩, ⟨b, by omega⟩) := by simp
    exact this.symm

theorem isoConj_K_blocks (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1)
    {K : Big} (hK_herm : K.IsHermitian) (hK_ker : K *ᵥ topVec g V = 0) :
    let K' := (isoMat g V)ᴴ * K * isoMat g V
    (∀ q, K' (0, 0) q = 0) ∧
    (∀ p, K' p (0, 0) = 0) ∧
    (∀ j₁ j₂ : Fin 2, K' (0, j₁.succ) (0, j₂.succ) = blkA K j₁ j₂) ∧
    (∀ i₁ i₂ : Fin 2, K' (i₁.succ, 0) (i₂.succ, 0) = blkB K i₁ i₂) ∧
    (∀ i j : Fin 2, K' (i.succ, 0) (0, j.succ) = blkH K i j) ∧
    (∀ j : Fin 2, ∀ p : Fin 2 × Fin 2,
      K' (0, j.succ) (p.1.succ, p.2.succ) = (condJA' g V K * cornerRInv g V) j p) ∧
    (∀ i : Fin 2, ∀ p : Fin 2 × Fin 2,
      K' (i.succ, 0) (p.1.succ, p.2.succ) = (condJB' g V K * cornerRInv g V) i p) ∧
    (∀ p q : Fin 2 × Fin 2,
      K' (p.1.succ, p.2.succ) (q.1.succ, q.2.succ) = condCornerS g V K p q) := by
  intro K'
  have hRi_herm : (cornerRInv g V).IsHermitian := by
    ext p q
    simp only [cornerRInv, conjTranspose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Pi.star_apply, star_star]
    by_cases hpq : p = q <;> simp [hpq, eq_comm, mul_comm]
  have htop_col : ∀ p, K' p (0, 0) = 0 := by
    intro p; dsimp only [K']; rw [isoConj_entry]; simp [isoCol, mulVec_smul, hK_ker]
  have htop_row : ∀ q, K' (0, 0) q = 0 := by
    intro q
    have hK'_herm : K'.IsHermitian := by
      dsimp only [K', Matrix.IsHermitian]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hK_herm.eq, Matrix.mul_assoc]
    have h1 : star (K' (0, 0) q) = K' q (0, 0) := by
      simpa [conjTranspose_apply] using hK'_herm.apply q (0, 0)
    rw [htop_col q] at h1
    exact star_eq_zero.mp h1
  refine ⟨htop_row, htop_col, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂; dsimp only [K']; rw [isoConj_entry]
    rcases j₁ with ⟨j₁, hj₁⟩; rcases j₂ with ⟨j₂, hj₂⟩
    simp [isoCol, Fin.succ, blkA, dotProduct, mulVec, Pi.single_apply]
  · intro i₁ i₂; dsimp only [K']; rw [isoConj_entry]
    rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩
    simp [isoCol, Fin.succ, blkB, dotProduct, mulVec, Pi.single_apply]
  · intro i j; dsimp only [K']; rw [isoConj_entry]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    simp [isoCol, Fin.succ, blkH, dotProduct, mulVec, Pi.single_apply]
  · intro j p; dsimp only [K']; rw [isoConj_entry]
    rcases p with ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩; rcases j with ⟨j, hj⟩
    simp only [isoCol, Fin.succ]
    rw [perpCorner_linear, mulVec_sum, dotProduct_sum]
    simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mul_apply, condJA', of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : (cornerRInv g V *ᵥ Pi.single (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) 1) r =
        cornerRInv g V r (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hr, mul_comm]; rfl
  · intro i p; dsimp only [K']; rw [isoConj_entry]
    rcases p with ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩; rcases i with ⟨i, hi⟩
    simp only [isoCol, Fin.succ]
    rw [perpCorner_linear, mulVec_sum, dotProduct_sum]
    simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mul_apply, condJB', of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : (cornerRInv g V *ᵥ Pi.single (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) 1) r =
        cornerRInv g V r (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hr, mul_comm]; rfl
  · intro p q; dsimp only [K']; rw [isoConj_entry]
    rcases p with ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩; rcases q with ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
    simp only [isoCol, Fin.succ]
    rw [perpCorner_linear g V (cornerRInv g V *ᵥ Pi.single (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) 1),
      perpCorner_linear g V (cornerRInv g V *ᵥ Pi.single (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩) 1),
      mulVec_sum, star_sum, sum_dotProduct]
    simp_rw [dotProduct_sum, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    simp only [condCornerS, Matrix.mul_apply, condCornerC, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    have hp_val : star ((cornerRInv g V *ᵥ Pi.single (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) 1) t) =
        cornerRInv g V (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) t := by
      have h1 : (cornerRInv g V *ᵥ Pi.single (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) 1) t =
          cornerRInv g V t (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) := by
        simp [mulVec, dotProduct, Pi.single_apply]
      rw [h1]
      simpa [conjTranspose_apply] using hRi_herm.apply (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩) t
    have hq_val : (cornerRInv g V *ᵥ Pi.single (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩) 1) r =
        cornerRInv g V r (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩) := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hp_val, hq_val]; ring

private theorem sum_TT_split {α : Type} [AddCommMonoid α] (f : T × T → α) :
    ∑ p : T × T, f p =
      f (0, 0) + (∑ j : Fin 2, f (0, j.succ)) + (∑ i : Fin 2, f (i.succ, 0)) +
      (∑ p : Fin 2 × Fin 2, f (p.1.succ, p.2.succ)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  abel

theorem K_trace_re_eq (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1)
    {K : Big} (hK_herm : K.IsHermitian) (hK_ker : K *ᵥ topVec g V = 0) :
    K.trace.re = (blkA K).trace.re + (blkB K).trace.re + (condCornerS g V K).trace.re := by
  have hU := isoMat_unitary g hV
  have htr : K.trace.re = ((isoMat g V)ᴴ * K * isoMat g V).trace.re :=
    congrArg Complex.re (trace_unitary_conj hU).symm
  rw [htr]
  obtain ⟨h0r, _, hA, hB, _, _, _, hS⟩ := isoConj_K_blocks g hV hK_herm hK_ker
  simp only [Matrix.trace, diag_apply, Complex.re_sum]
  rw [sum_TT_split (fun p => (((isoMat g V)ᴴ * K * isoMat g V) p p).re)]
  simp only [h0r, Complex.zero_re, zero_add, hA, hB, hS]

theorem K_frobSq_eq (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1)
    {K : Big} (hK_herm : K.IsHermitian) (hK_ker : K *ᵥ topVec g V = 0) :
    frobSq K =
      frobSq (blkA K) + frobSq (blkB K) + 2 * frobSq (blkH K) +
      2 * (frobSqRect (condJA' g V K * cornerRInv g V) +
           frobSqRect (condJB' g V K * cornerRInv g V)) +
      frobSq (condCornerS g V K) := by
  have hU := isoMat_unitary g hV
  rw [← frobSq_unitary_conj hU]
  let K' := (isoMat g V)ᴴ * K * isoMat g V
  have hK'_herm : K'.IsHermitian := by
    dsimp only [K', Matrix.IsHermitian]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hK_herm.eq, Matrix.mul_assoc]
  have hnorm_symm (p q : T × T) : ‖K' q p‖ ^ 2 = ‖K' p q‖ ^ 2 := by
    have := hK'_herm.apply q p
    rw [Complex.star_def] at this
    rw [← this, Complex.norm_conj]
  obtain ⟨h0r, h0c, hA, hB, hH, hJA, hJB, hS⟩ := isoConj_K_blocks g hV hK_herm hK_ker
  rw [frobSq_eq_frobSqRect]
  dsimp only [frobSqRect]
  rw [sum_TT_split (fun p => ∑ q : T × T, ‖K' p q‖ ^ 2)]
  have hrow0 : ∑ q : T × T, ‖K' (0, 0) q‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun q _ => by dsimp only [K']; rw [h0r q]; simp
  have hrowA : ∑ j : Fin 2, ∑ q : T × T, ‖K' (0, j.succ) q‖ ^ 2 =
      frobSq (blkA K) + frobSq (blkH K) + frobSqRect (condJA' g V K * cornerRInv g V) := by
    have hsplit : ∀ j : Fin 2, ∑ q : T × T, ‖K' (0, j.succ) q‖ ^ 2 =
        (∑ j₂ : Fin 2, ‖blkA K j j₂‖ ^ 2) + (∑ i : Fin 2, ‖blkH K i j‖ ^ 2) +
        (∑ p : Fin 2 × Fin 2, ‖(condJA' g V K * cornerRInv g V) j p‖ ^ 2) := by
      intro j
      rw [sum_TT_split (fun q => ‖K' (0, j.succ) q‖ ^ 2)]
      simp only [K', h0c, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, hA, hJA]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by
        have := hnorm_symm (i.succ, 0) (0, j.succ)
        dsimp only [K'] at this; rw [this, hH]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [frobSq_eq_frobSqRect, frobSq_eq_frobSqRect]
    dsimp only [frobSqRect]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => ‖blkH K i j‖ ^ 2)]
  have hrowB : ∑ i : Fin 2, ∑ q : T × T, ‖K' (i.succ, 0) q‖ ^ 2 =
      frobSq (blkH K) + frobSq (blkB K) + frobSqRect (condJB' g V K * cornerRInv g V) := by
    have hsplit : ∀ i : Fin 2, ∑ q : T × T, ‖K' (i.succ, 0) q‖ ^ 2 =
        (∑ j : Fin 2, ‖blkH K i j‖ ^ 2) + (∑ i₂ : Fin 2, ‖blkB K i i₂‖ ^ 2) +
        (∑ p : Fin 2 × Fin 2, ‖(condJB' g V K * cornerRInv g V) i p‖ ^ 2) := by
      intro i
      rw [sum_TT_split (fun q => ‖K' (i.succ, 0) q‖ ^ 2)]
      simp only [K', h0c, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, hB, hH, hJB]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [frobSq_eq_frobSqRect, frobSq_eq_frobSqRect]
    rfl
  have hrowC : ∑ p : Fin 2 × Fin 2, ∑ q : T × T, ‖K' (p.1.succ, p.2.succ) q‖ ^ 2 =
      frobSqRect (condJA' g V K * cornerRInv g V) +
      frobSqRect (condJB' g V K * cornerRInv g V) +
      frobSq (condCornerS g V K) := by
    have hsplit : ∀ p : Fin 2 × Fin 2, ∑ q : T × T, ‖K' (p.1.succ, p.2.succ) q‖ ^ 2 =
        (∑ j : Fin 2, ‖(condJA' g V K * cornerRInv g V) j p‖ ^ 2) +
        (∑ i : Fin 2, ‖(condJB' g V K * cornerRInv g V) i p‖ ^ 2) +
        (∑ q : Fin 2 × Fin 2, ‖condCornerS g V K p q‖ ^ 2) := by
      intro p
      rw [sum_TT_split (fun q => ‖K' (p.1.succ, p.2.succ) q‖ ^ 2)]
      simp only [K', h0c, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, hS]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun j _ => by
          have := hnorm_symm (0, j.succ) (p.1.succ, p.2.succ)
          dsimp only [K'] at this; rw [this, hJA]
      · refine Finset.sum_congr rfl fun i _ => by
          have := hnorm_symm (i.succ, 0) (p.1.succ, p.2.succ)
          dsimp only [K'] at this; rw [this, hJB]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [frobSq_eq_frobSqRect]
    dsimp only [frobSqRect]
    rw [Finset.sum_comm (f := fun p j => ‖(condJA' g V K * cornerRInv g V) j p‖ ^ 2),
      Finset.sum_comm (f := fun p i => ‖(condJB' g V K * cornerRInv g V) i p‖ ^ 2)]
  rw [hrow0, hrowA, hrowB, hrowC]; dsimp only [frobSqRect]; ring

/-! ### 4. Key `R^2 + (1 + g^2) R^{-2} = (2 + g^2) I` Identity & Coupling Bounds -/

theorem cornerRInv_mul_self (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) :
    cornerRInv g V * cornerRInv g V =
      1 - ((g ^ 2 / (1 + g ^ 2) : ℝ) : ℂ) • vecMulVec V (star V) := by
  have hP2 : vecMulVec V (star V) * vecMulVec V (star V) = vecMulVec V (star V) := by
    ext p q; simp only [Matrix.mul_apply, vecMulVec_apply]
    calc ∑ r : Fin 2 × Fin 2, V p * star V r * (V r * star V q)
        = (V p * star V q) * (star V ⬝ᵥ V) := by
          simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = V p * star V q := by rw [hV, mul_one]
  set r := Real.sqrt (1 + g ^ 2)
  have hr2 : r ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  dsimp only [cornerRInv]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, hP2, smul_smul, add_assoc, ← add_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  have hreal : (r⁻¹ - 1) + ((r⁻¹ - 1) + (r⁻¹ - 1) * (r⁻¹ - 1)) = -(g ^ 2 / (1 + g ^ 2)) := by
    have h1 : (r⁻¹ - 1) + ((r⁻¹ - 1) + (r⁻¹ - 1) * (r⁻¹ - 1)) = (r ^ 2)⁻¹ - 1 := by
      field_simp [hr_pos.ne']; ring
    rw [h1, hr2]
    have h1g2 : (1 + g ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [h1g2]; ring
  have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal
  simpa [r, sub_eq_add_neg] using hcast

theorem cornerR_comb_identity (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) :
    cornerR g V * cornerR g V + ((1 + g ^ 2 : ℝ) : ℂ) • (cornerRInv g V * cornerRInv g V) =
      ((2 + g ^ 2 : ℝ) : ℂ) • (1 : Mat4) := by
  rw [cornerR_mul_self g hV, cornerRInv_mul_self g hV, smul_sub, smul_smul]
  have hcancel : ((1 + g ^ 2 : ℝ) : ℂ) * ((g ^ 2 / (1 + g ^ 2) : ℝ) : ℂ) = ((g ^ 2 : ℝ) : ℂ) := by
    have hne : (1 + g ^ 2 : ℝ) ≠ 0 := by positivity
    rw [← Complex.ofReal_mul, mul_div_cancel₀ (g ^ 2) hne]
  rw [hcancel]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; ring

theorem frobSqRect_mul_R_bounds (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1)
    {ι : Type} [Fintype ι] (J : Matrix ι (Fin 2 × Fin 2) ℂ) :
    let JR := J * cornerR g V
    let JR2 := J * (cornerR g V * cornerR g V)
    frobSqRect JR ≤ frobSqRect JR2 ∧
    frobSqRect JR ≤ (1 + g ^ 2) * frobSqRect J ∧
    (2 + g ^ 2) * frobSqRect JR = frobSqRect JR2 + (1 + g ^ 2) * frobSqRect J := by
  intro JR JR2
  have hR_herm : (cornerR g V).IsHermitian := by
    ext p q
    simp only [cornerR, conjTranspose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Pi.star_apply, star_star]
    by_cases hpq : p = q <;> simp [hpq, eq_comm, mul_comm]
  have hRRi := cornerR_mul_inv g hV
  have hRiR : cornerRInv g V * cornerR g V = 1 := mul_eq_one_comm.mp hRRi
  have hRi_herm : (cornerRInv g V).IsHermitian := by
    ext p q
    simp only [cornerRInv, conjTranspose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Pi.star_apply, star_star]
    by_cases hpq : p = q <;> simp [hpq, eq_comm, mul_comm]
  -- Write `frobSqRect (J * M)` for Hermitian `M` as `tr(J * M^2 * Jᴴ)`!
  have hquad (M : Mat4) (hM : M.IsHermitian) :
      frobSqRect (J * M) = (J * (M * M) * Jᴴ).trace.re := by
    rw [frobSqRect_eq_trace_re, conjTranspose_mul, hM.eq]
    simp only [Matrix.mul_assoc]
  have hJR_eq : frobSqRect JR = (J * (cornerR g V * cornerR g V) * Jᴴ).trace.re :=
    hquad (cornerR g V) hR_herm
  have hR2_herm : (cornerR g V * cornerR g V).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, hR_herm.eq]
  have hJR2_eq : frobSqRect JR2 =
      (J * ((cornerR g V * cornerR g V) * (cornerR g V * cornerR g V)) * Jᴴ).trace.re :=
    hquad (cornerR g V * cornerR g V) hR2_herm
  -- Evaluate `tr(J * P_V * Jᴴ) = ∑ i, ‖(J *ᵥ V) i‖^2 ≥ 0`!
  have hJP_eq : (J * vecMulVec V (star V) * Jᴴ).trace.re = ∑ i : ι, ‖(J *ᵥ V) i‖ ^ 2 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply,
      Complex.re_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ x : Fin 2 × Fin 2, (∑ y : Fin 2 × Fin 2, J i y * (V y * star V x)) * star (J i x) =
        (∑ y : Fin 2 × Fin 2, J i y * V y) * star (∑ x : Fin 2 × Fin 2, J i x * V x) := by
      simp only [star_sum, star_mul', Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [← Complex.re_sum, h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hJP_nn : 0 ≤ (J * vecMulVec V (star V) * Jᴴ).trace.re := by
    rw [hJP_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJP_le : (J * vecMulVec V (star V) * Jᴴ).trace.re ≤ frobSqRect J := by
    rw [hJP_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs : ‖∑ p : Fin 2 × Fin 2, J i p * V p‖ ^ 2 ≤
        (∑ p : Fin 2 × Fin 2, ‖J i p‖ ^ 2) * (∑ p : Fin 2 × Fin 2, ‖V p‖ ^ 2) := by
      have htri : ‖∑ p : Fin 2 × Fin 2, J i p * V p‖ ≤ ∑ p : Fin 2 × Fin 2, ‖J i p‖ * ‖V p‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul])
      have hsq : ‖∑ p : Fin 2 × Fin 2, J i p * V p‖ ^ 2 ≤ (∑ p : Fin 2 × Fin 2, ‖J i p‖ * ‖V p‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (∑ p, J i p * V p),
          Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => mul_nonneg (norm_nonneg (J i p)) (norm_nonneg (V p))]) htri
      exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖J i p‖) (fun p => ‖V p‖))
    have hV1 : ∑ p : Fin 2 × Fin 2, ‖V p‖ ^ 2 = 1 := by
      have := congrArg Complex.re hV
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at this
      exact this
    rw [hV1, mul_one] at hcs
    exact hcs
  have hP2 : vecMulVec V (star V) * vecMulVec V (star V) = vecMulVec V (star V) := by
    ext p q; simp only [Matrix.mul_apply, vecMulVec_apply]
    calc ∑ r : Fin 2 × Fin 2, V p * star V r * (V r * star V q)
        = (V p * star V q) * (star V ⬝ᵥ V) := by
          simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = V p * star V q := by rw [hV, mul_one]
  -- Exact closed forms for `frobSqRect JR` and `frobSqRect JR2` in terms of `frobSqRect J` and `‖J V‖^2`!
  have hJR_closed : frobSqRect JR = frobSqRect J + g ^ 2 * (J * vecMulVec V (star V) * Jᴴ).trace.re := by
    rw [hJR_eq, cornerR_mul_self g hV, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul, ← frobSqRect_eq_trace_re]
  have hJR2_closed : frobSqRect JR2 =
      frobSqRect J + (2 * g ^ 2 + g ^ 4) * (J * vecMulVec V (star V) * Jᴴ).trace.re := by
    rw [hJR2_eq, cornerR_mul_self g hV]
    have hR4 : (1 + ((g ^ 2 : ℝ) : ℂ) • vecMulVec V (star V)) *
        (1 + ((g ^ 2 : ℝ) : ℂ) • vecMulVec V (star V)) =
        1 + ((2 * g ^ 2 + g ^ 4 : ℝ) : ℂ) • vecMulVec V (star V) := by
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
        smul_add, hP2, smul_smul, add_assoc, ← add_smul]
      congr 2; push_cast; ring
    rw [hR4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      trace_add, trace_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul,
      ← frobSqRect_eq_trace_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [hJR_closed, hJR2_closed]; nlinarith [hJP_nn, sq_nonneg g, sq_nonneg (g ^ 2)]
  · rw [hJR_closed]; nlinarith [hJP_le, sq_nonneg g]
  · rw [hJR_closed, hJR2_closed]; ring

/-! ### 5. Exact Aligned Eigenvector Identities (`W *ᵥ topVec g V = topVec g V`) -/

/-- Construct `g ≥ 0` and unit `V : Vec4` from any unit Schmidt vector `s : T → ℝ` with `s 0 > 0`. -/
def schmidtG (s : T → ℝ) : ℝ := Real.sqrt ((1 - s 0 ^ 2) / s 0 ^ 2)

def schmidtV (s : T → ℝ) : Vec4 := fun ij =>
  if 1 - s 0 ^ 2 = 0 then (if ij = (0, 0) then 1 else 0)
  else if ij.1 = ij.2 then ((s ij.1.succ / Real.sqrt (1 - s 0 ^ 2) : ℝ) : ℂ) else 0

theorem schmidtGV_props {s : T → ℝ} (hs_nn : ∀ i : T, 0 ≤ s i)
    (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0) :
    let g := schmidtG s
    let V := schmidtV s
    0 ≤ g ∧
    star V ⬝ᵥ V = 1 ∧
    g ^ 2 = (1 - s 0 ^ 2) / s 0 ^ 2 ∧
    s 0 ^ 2 = 1 / (1 + g ^ 2) ∧
    1 - s 0 ^ 2 = g ^ 2 / (1 + g ^ 2) ∧
    (s 0 : ℂ) • topVec g V = schmidtVec s := by
  intro g V
  have hs12 : s 1 ^ 2 + s 2 ^ 2 = 1 - s 0 ^ 2 := by
    rw [Fin.sum_univ_three] at hs_unit; linarith
  have hq_nn : 0 ≤ 1 - s 0 ^ 2 := by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
  have hg_nn : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = (1 - s 0 ^ 2) / s 0 ^ 2 :=
    Real.sq_sqrt (div_nonneg hq_nn (sq_nonneg (s 0)))
  have hs0_sq_ne : s 0 ^ 2 ≠ 0 := (sq_pos_of_pos hs0).ne'
  have h1g2 : 1 + g ^ 2 = 1 / s 0 ^ 2 := by rw [hg2]; field_simp [hs0_sq_ne]; ring
  have hp_eq : s 0 ^ 2 = 1 / (1 + g ^ 2) := by rw [h1g2]; field_simp [hs0_sq_ne]
  have hq_eq : 1 - s 0 ^ 2 = g ^ 2 / (1 + g ^ 2) := by
    rw [h1g2, hg2]; field_simp [hs0_sq_ne]
  have hV1 : star V ⬝ᵥ V = 1 := by
    by_cases hq0 : 1 - s 0 ^ 2 = 0
    · simp [V, schmidtV, hq0, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    · have hq_pos : 0 < 1 - s 0 ^ 2 := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      simp only [V, schmidtV, hq0, ↓reduceIte, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.star_apply, show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
      simp only [Fin.reduceEq, ↓reduceIte, star_zero, mul_zero, add_zero, zero_add,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      have hreal : s 1 / Real.sqrt (1 - s 0 ^ 2) * (s 1 / Real.sqrt (1 - s 0 ^ 2)) +
          s 2 / Real.sqrt (1 - s 0 ^ 2) * (s 2 / Real.sqrt (1 - s 0 ^ 2)) = 1 := by
        have hsq : Real.sqrt (1 - s 0 ^ 2) ^ 2 = 1 - s 0 ^ 2 := Real.sq_sqrt hq_nn
        have hne : Real.sqrt (1 - s 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        field_simp [hne]; rw [hsq]; linarith
      rw [hreal, Complex.ofReal_one]
  have htop : (s 0 : ℂ) • topVec g V = schmidtVec s := by
    ext ⟨a, b⟩
    by_cases hq0 : 1 - s 0 ^ 2 = 0
    · have hs1_0 : s 1 = 0 := by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
      have hs2_0 : s 2 = 0 := by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
      have hg0 : g = 0 := by simp [g, schmidtG, hq0]
      fin_cases a <;> fin_cases b <;>
        simp [topVec, liftCorner, schmidtVec, hg0, hs1_0, hs2_0]
    · have hq_pos : 0 < 1 - s 0 ^ 2 := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hgs : s 0 * g = Real.sqrt (1 - s 0 ^ 2) := by
        dsimp only [g, schmidtG]
        rw [Real.sqrt_div hq_nn, Real.sqrt_sq hs0.le]
        exact mul_div_cancel₀ _ hs0.ne'
      have hrt_ne : Real.sqrt (1 - s 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      fin_cases a <;> fin_cases b <;>
        simp only [topVec, liftCorner, schmidtVec, schmidtV, V, hq0, ↓reduceIte,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
      · simp
      · simp
      · simp
      · simp
      · change (s 0 : ℂ) * ((0 : ℂ) + (g : ℂ) * ((s 1 / Real.sqrt (1 - s 0 ^ 2) : ℝ) : ℂ)) = (s 1 : ℂ)
        rw [zero_add, ← mul_assoc, ← Complex.ofReal_mul, hgs, ← Complex.ofReal_mul, mul_div_cancel₀ _ hrt_ne]
      · simp
      · simp
      · simp
      · change (s 0 : ℂ) * ((0 : ℂ) + (g : ℂ) * ((s 2 / Real.sqrt (1 - s 0 ^ 2) : ℝ) : ℂ)) = (s 2 : ℂ)
        rw [zero_add, ← mul_assoc, ← Complex.ofReal_mul, hgs, ← Complex.ofReal_mul, mul_div_cancel₀ _ hrt_ne]
  exact ⟨hg_nn, hV1, hg2, hp_eq, hq_eq, htop⟩

/-- Core block identities when `W` is block-positive with `W *ᵥ topVec g V = topVec g V`
and `W.trace.re = 1 + e`. -/
theorem aligned_identities {W : Big} (hW : BlockPositive W) {g e : ℝ} (hg : 0 ≤ g)
    {V : Vec4} (hV : star V ⬝ᵥ V = 1)
    (hW_top : W *ᵥ topVec g V = topVec g V) (htr : W.trace.re = 1 + e) :
    let X : T × T → ℂ := ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • topVec g V
    let K : Big := W - vecMulVec X (star X)
    let a := (W (0, 0) (0, 0)).re
    let Δ := 1 - a
    let b := (blkA W).trace.re + (blkB W).trace.re
    let c := (blkC W).trace.re
    let d := Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2)
    let q := g ^ 2 / (1 + g ^ 2)
    let S := condCornerS g V K
    let sVal := (star V ⬝ᵥ (S *ᵥ V)).re
    Conditional (topVec g V) K ∧
    K.trace.re = e ∧
    blkA K = blkA W ∧ blkB K = blkB W ∧ blkH K = blkH W ∧
    c = e + Δ - b ∧
    blkD W = (g : ℂ) • (V - blkC W *ᵥ V) ∧
    Δ = g ^ 2 * (1 - (star V ⬝ᵥ (blkC W *ᵥ V)).re) ∧
    Δ = q * (1 - sVal) ∧
    Δ ≤ d * g ∧
    Δ * (1 - (star V ⬝ᵥ (blkC W *ᵥ V)).re) ≤ d ^ 2 ∧
    (star V ⬝ᵥ (blkC W *ᵥ V)).re ≤ c ∧
    condJA' g V K = blkJA W * (cornerR g V * cornerR g V) ∧
    condJB' g V K = blkJB W * (cornerR g V * cornerR g V) := by
  intro X K a Δ b c d q S sVal
  have hr_pos : 0 < Real.sqrt (1 + g ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : (Real.sqrt (1 + g ^ 2) : ℂ) ^ 2 = ((1 + g ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + g ^ 2)
  have hr_ne : (Real.sqrt (1 + g ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hX_unit : star X ⬝ᵥ X = 1 := by
    dsimp only [X]
    rw [star_smul, smul_dotProduct, dotProduct_smul, dot_topVec_topVec g hV,
      Complex.star_def, map_inv₀, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← hr2]
    field_simp [hr_ne]
  have hPX_herm : (vecMulVec X (star X)).IsHermitian := by
    ext p q'; simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hK_herm : K.IsHermitian := hW.1.sub hPX_herm
  have hPX_top : vecMulVec X (star X) *ᵥ topVec g V = topVec g V := by
    ext p
    have hmul : vecMulVec X (star X) *ᵥ topVec g V = (star X ⬝ᵥ topVec g V) • X := by
      ext r; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hmul]; dsimp only [X]
    rw [star_smul, smul_dotProduct, dot_topVec_topVec g hV, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, smul_smul, smul_eq_mul, ← hr2]
    have : ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) * (Real.sqrt (1 + g ^ 2) : ℂ) ^ 2 *
        ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) = 1 := by field_simp [hr_ne]
    rw [this, one_smul]
  have hK_ker : K *ᵥ topVec g V = 0 := by
    dsimp only [K]; rw [sub_mulVec, hW_top, hPX_top, sub_self]
  have hK_cond : Conditional (topVec g V) K := by
    refine ⟨hK_herm, hK_ker, ?_⟩
    intro u v horth
    have hPX0 : star (ket u v) ⬝ᵥ (vecMulVec X (star X) *ᵥ ket u v) = 0 := by
      have h1 : star X ⬝ᵥ ket u v = 0 := by
        dsimp only [X]; rw [star_smul, smul_dotProduct, smul_eq_mul]
        have hsym : star (topVec g V) ⬝ᵥ ket u v = 0 := by
          have hs := congrArg star horth
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hsym, mul_zero]
      have h2 : vecMulVec X (star X) *ᵥ ket u v = (star X ⬝ᵥ ket u v) • X := by
        ext r; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h2, h1, zero_smul, dotProduct_zero]
    dsimp only [K]
    rw [sub_mulVec, dotProduct_sub, hPX0, sub_zero]
    exact hW.2 u v
  have hPX_tr : (vecMulVec X (star X)).trace = 1 := by
    simp only [Matrix.trace, diag_apply, vecMulVec_apply]
    have : ∑ p : T × T, X p * star X p = star X ⬝ᵥ X := by
      simp only [dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [this, hX_unit]
  have hK_tr : K.trace.re = e := by
    dsimp only [K]; rw [trace_sub, hPX_tr, Complex.sub_re, Complex.one_re, htr]; ring
  have hX_armA (j : Fin 2) : X (0, j.succ) = 0 := by
    fin_cases j <;> simp [X, topVec, liftCorner, Fin.succ]
  have hX_armB (i : Fin 2) : X (i.succ, 0) = 0 := by
    fin_cases i <;> simp [X, topVec, liftCorner, Fin.succ]
  have hblkA : blkA K = blkA W := by
    ext j₁ j₂; simp [K, blkA, vecMulVec_apply, hX_armA]
  have hblkB : blkB K = blkB W := by
    ext i₁ i₂; simp [K, blkB, vecMulVec_apply, hX_armB]
  have hblkH : blkH K = blkH W := by
    ext i j; simp [K, blkH, vecMulVec_apply, hX_armA, hX_armB]
  have htr_split : W.trace.re = a + b + c := by
    simp only [Matrix.trace, diag_apply, Complex.re_sum, a, b, c, blkA, blkB, blkC, of_apply]
    rw [sum_TT_split (fun p => (W p p).re)]; ring
  have hc_eq : c = e + Δ - b := by dsimp only [Δ]; linarith [htr, htr_split]
  -- Extract eigenvector equations `W *ᵥ topVec g V = topVec g V` on every sector!
  have hmulVec_top (p : T × T) :
      (W *ᵥ topVec g V) p = W p (0, 0) + (g : ℂ) * ∑ q' : Fin 2 × Fin 2, W p (q'.1.succ, q'.2.succ) * V q' := by
    simp only [mulVec, dotProduct, topVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_TT_split]
    have h00 : (Pi.single (0, 0) (1 : ℂ) : T × T → ℂ) (0, 0) + (g : ℂ) * liftCorner V (0, 0) = 1 := by
      simp [liftCorner]
    have hA0 : ∀ j : Fin 2, (Pi.single (0, 0) (1 : ℂ) : T × T → ℂ) (0, j.succ) + (g : ℂ) * liftCorner V (0, j.succ) = 0 := by
      intro j; fin_cases j <;> simp [liftCorner, Fin.succ]
    have hB0 : ∀ i : Fin 2, (Pi.single (0, 0) (1 : ℂ) : T × T → ℂ) (i.succ, 0) + (g : ℂ) * liftCorner V (i.succ, 0) = 0 := by
      intro i; fin_cases i <;> simp [liftCorner, Fin.succ]
    have hC0 : ∀ q' : Fin 2 × Fin 2,
        (Pi.single (0, 0) (1 : ℂ) : T × T → ℂ) (q'.1.succ, q'.2.succ) + (g : ℂ) * liftCorner V (q'.1.succ, q'.2.succ) =
        (g : ℂ) * V q' := by
      intro ⟨q₁, q₂⟩; fin_cases q₁ <;> fin_cases q₂ <;> simp [liftCorner, Fin.succ]
    simp only [h00, hA0, hB0, hC0, mul_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  -- (0,0) component of `W *ᵥ topVec g V = topVec g V`: `W (0,0) (0,0) + g * (star (blkD W) ⬝ᵥ V) = 1`
  have heig_00 : W (0, 0) (0, 0) + (g : ℂ) * (star (blkD W) ⬝ᵥ V) = 1 := by
    have h1 := congrFun hW_top (0, 0)
    rw [hmulVec_top] at h1
    have hrhs : topVec g V (0, 0) = 1 := by simp [topVec, liftCorner]
    rw [hrhs] at h1
    have hdot : ∑ q' : Fin 2 × Fin 2, W (0, 0) (q'.1.succ, q'.2.succ) * V q' = star (blkD W) ⬝ᵥ V := by
      simp only [dotProduct, Pi.star_apply, blkD]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have := hW.1.apply (0, 0) (q'.1.succ, q'.2.succ)
      rw [← this]
    rwa [hdot] at h1
  -- Corner component: `blkD W + g • (blkC W *ᵥ V) = g • V`!
  have hblkD_eq : blkD W = (g : ℂ) • (V - blkC W *ᵥ V) := by
    ext p
    have h1 := congrFun hW_top (p.1.succ, p.2.succ)
    rw [hmulVec_top] at h1
    have hrhs : topVec g V (p.1.succ, p.2.succ) = (g : ℂ) * V p := by
      rcases p with ⟨p₁, p₂⟩; fin_cases p₁ <;> fin_cases p₂ <;> simp [topVec, liftCorner, Fin.succ]
    rw [hrhs] at h1
    have hcv : (blkC W *ᵥ V) p = ∑ q' : Fin 2 × Fin 2, W (p.1.succ, p.2.succ) (q'.1.succ, q'.2.succ) * V q' := by
      simp [mulVec, dotProduct, blkC]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, blkD, hcv]
    linear_combination h1
  -- `Δ = g^2 * (1 - V† C V)`
  have hΔ_C : Δ = g ^ 2 * (1 - (star V ⬝ᵥ (blkC W *ᵥ V)).re) := by
    have hre := congrArg Complex.re heig_00
    have hdotD : star (blkD W) ⬝ᵥ V = ((g : ℂ) * (1 - star (blkC W *ᵥ V) ⬝ᵥ V)) := by
      rw [hblkD_eq, star_smul, smul_dotProduct, star_sub, sub_dotProduct, hV,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have hC_herm : (blkC W).IsHermitian := (blkC_blockPos22 hW).1
    have hCV_eq : star (blkC W *ᵥ V) ⬝ᵥ V = star V ⬝ᵥ (blkC W *ᵥ V) := by
      rw [dotProduct_mulVec, star_mulVec, hC_herm.eq]
    have hCV_im : (star V ⬝ᵥ (blkC W *ᵥ V)).im = 0 := by
      have := congrArg Complex.im (by
        have hs : star (star V ⬝ᵥ (blkC W *ᵥ V)) = star V ⬝ᵥ (blkC W *ᵥ V) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q' _ => ?_
          have h1 := hC_herm.apply p q'
          rw [h1]; ring
        exact hs)
      simp only [Complex.star_def, Complex.conj_im] at this; linarith
    rw [hdotD, hCV_eq] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re, Complex.one_re, Complex.one_im, Complex.sub_im, hCV_im] at hre
    dsimp only [Δ, a]; linarith
  -- `Δ = q * (1 - sVal)` where `sVal = (V† S V).re`!
  have hΔ_s : Δ = q * (1 - sVal) := by
    have hRiV : cornerRInv g V *ᵥ V = ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • V := by
      have h1 := congrArg (cornerRInv g V *ᵥ ·) (cornerR_mulVec_V g hV)
      rw [mulVec_mulVec, mul_eq_one_comm.mp (cornerR_mul_inv g hV), one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • ·) h1.symm
      rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul] at h2
      exact h2
    have hSV : star V ⬝ᵥ (S *ᵥ V) =
        ((1 + g ^ 2 : ℝ)⁻¹ : ℂ) * (star (perpCorner g V V) ⬝ᵥ (K *ᵥ perpCorner g V V)) := by
      dsimp only [S, condCornerS]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      have hRi_herm : (cornerRInv g V).IsHermitian := by
        ext p q'
        simp only [cornerRInv, conjTranspose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          smul_eq_mul, vecMulVec_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
          Pi.star_apply, star_star]
        by_cases hpq : p = q' <;> simp [hpq, eq_comm, mul_comm]
      have hstar_RiV : star V ᵥ* cornerRInv g V = star (cornerRInv g V *ᵥ V) := by
        rw [star_mulVec, hRi_herm.eq]
      rw [hstar_RiV, hRiV, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hCeval : star V ⬝ᵥ (condCornerC g V K *ᵥ V) =
          star (perpCorner g V V) ⬝ᵥ (K *ᵥ perpCorner g V V) := by
        rw [perpCorner_linear g V V, mulVec_sum, star_sum, sum_dotProduct]
        simp_rw [dotProduct_sum, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
        simp only [condCornerC, of_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q' _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hCeval]
      have hcoef : ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) * (((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) *
          (star (perpCorner g V V) ⬝ᵥ (K *ᵥ perpCorner g V V))) =
          ((1 + g ^ 2 : ℝ)⁻¹ : ℂ) * (star (perpCorner g V V) ⬝ᵥ (K *ᵥ perpCorner g V V)) := by
        rw [← mul_assoc, ← mul_inv, ← sq, hr2]
      exact hcoef
    -- Since `perpCorner g V V ⊥ X`, `K *ᵥ perpCorner g V V = W *ᵥ perpCorner g V V`!
    have hKperp : K *ᵥ perpCorner g V V = W *ᵥ perpCorner g V V := by
      dsimp only [K]; rw [sub_mulVec]
      have hPX0 : vecMulVec X (star X) *ᵥ perpCorner g V V = 0 := by
        have h1 : star X ⬝ᵥ perpCorner g V V = 0 := by
          dsimp only [X]; rw [star_smul, smul_dotProduct, dot_topVec_perpCorner g hV, smul_zero]
        ext r
        have : (vecMulVec X (star X) *ᵥ perpCorner g V V) r = (star X ⬝ᵥ perpCorner g V V) * X r := by
          simp only [mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, h1, zero_mul]; rfl
      rw [hPX0, sub_zero]
    -- Compute `(perpCorner g V V)† W (perpCorner g V V)` explicitly!
    have hWperp_re : (star (perpCorner g V V) ⬝ᵥ (W *ᵥ perpCorner g V V)).re =
        g ^ 2 * a - 2 * Δ + (star V ⬝ᵥ (blkC W *ᵥ V)).re := by
      have hperpV : perpCorner g V V = (-(g : ℂ)) • Pi.single (0, 0) 1 + liftCorner V := by
        simp [perpCorner, hV]
      rw [hperpV, mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct]
      have ht1 : star (Pi.single (0, 0) (1 : ℂ)) ⬝ᵥ (W *ᵥ Pi.single (0, 0) 1) = W (0, 0) (0, 0) := by
        simp [dotProduct, mulVec, Pi.single_apply]
      have ht2 : star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ (W *ᵥ liftCorner V) = star (blkD W) ⬝ᵥ V := by
        simp only [dotProduct, mulVec, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [sum_TT_split]
        have hC : ∀ q' : Fin 2 × Fin 2, W (0, 0) (q'.1.succ, q'.2.succ) * liftCorner V (q'.1.succ, q'.2.succ) =
            star (blkD W q') * V q' := by
          intro ⟨q₁, q₂⟩
          have hl : liftCorner V (q₁.succ, q₂.succ) = V (q₁, q₂) := by
            fin_cases q₁ <;> fin_cases q₂ <;> simp [liftCorner, Fin.succ]
          rw [hl, blkD, ← hW.1.apply (0, 0) (q₁.succ, q₂.succ)]
        have h00' : liftCorner V (0, 0) = 0 := by simp [liftCorner]
        have hA' : ∀ j : Fin 2, liftCorner V (0, j.succ) = 0 := by intro j; fin_cases j <;> simp [liftCorner, Fin.succ]
        have hB' : ∀ i : Fin 2, liftCorner V (i.succ, 0) = 0 := by intro i; fin_cases i <;> simp [liftCorner, Fin.succ]
        simp only [h00', hA', hB', hC, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
      have ht3 : star (liftCorner V) ⬝ᵥ (W *ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ)) = star V ⬝ᵥ blkD W := by
        have hsym : star (liftCorner V) ⬝ᵥ (W *ᵥ Pi.single ((0, 0) : T × T) (1 : ℂ)) =
            star (star (Pi.single ((0, 0) : T × T) (1 : ℂ)) ⬝ᵥ (W *ᵥ liftCorner V)) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          have h1 := hW.1.apply y x
          rw [h1]; ring
        rw [hsym, ht2]
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have ht4 : star (liftCorner V) ⬝ᵥ (W *ᵥ liftCorner V) = star V ⬝ᵥ (blkC W *ᵥ V) := by
        simp only [dotProduct, mulVec, Pi.star_apply]
        rw [sum_TT_split (fun p => star (liftCorner V p) * ∑ q' : T × T, W p q' * liftCorner V q')]
        have h00' : liftCorner V (0, 0) = 0 := by simp [liftCorner]
        have hA' : ∀ j : Fin 2, liftCorner V (0, j.succ) = 0 := by intro j; fin_cases j <;> simp [liftCorner, Fin.succ]
        have hB' : ∀ i : Fin 2, liftCorner V (i.succ, 0) = 0 := by intro i; fin_cases i <;> simp [liftCorner, Fin.succ]
        have hC_l : ∀ p : Fin 2 × Fin 2, liftCorner V (p.1.succ, p.2.succ) = V p := by
          intro ⟨p₁, p₂⟩; fin_cases p₁ <;> fin_cases p₂ <;> simp [liftCorner, Fin.succ]
        simp only [h00', hA', hB', star_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hC_l p]; congr 1
        rw [sum_TT_split (fun q' => W (p.1.succ, p.2.succ) q' * liftCorner V q')]
        simp only [h00', hA', hB', hC_l, mul_zero, Finset.sum_const_zero, zero_add, add_zero, blkC, of_apply]
      rw [ht1, ht2, ht3, ht4]
      have hre1 : ((g : ℂ) * (star (blkD W) ⬝ᵥ V)).re = Δ := by
        have := congrArg Complex.re heig_00
        simp only [Complex.add_re, Complex.one_re] at this; dsimp only [Δ, a]; linarith
      have hre2 : ((g : ℂ) * (star V ⬝ᵥ blkD W)).re = Δ := by
        have hconj : star ((g : ℂ) * (star (blkD W) ⬝ᵥ V)) = (g : ℂ) * (star V ⬝ᵥ blkD W) := by
          simp only [star_mul', dotProduct, Pi.star_apply, star_sum, Complex.star_def,
            Complex.conj_ofReal]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [starRingEnd_self_apply, mul_comm]
        rw [← hconj, Complex.star_def, Complex.conj_re]; exact hre1
      simp only [smul_eq_mul, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul, mul_neg,
        neg_neg, Complex.add_re, Complex.neg_re]
      have hga : ((g : ℂ) * ((g : ℂ) * W (0, 0) (0, 0))).re = g ^ 2 * a := by
        rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [hga, hre1, hre2]; ring
    have hs_val_eq : sVal = (1 + g ^ 2)⁻¹ * (g ^ 2 * a - 2 * Δ + (star V ⬝ᵥ (blkC W *ᵥ V)).re) := by
      dsimp only [sVal]; rw [hSV, hKperp, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hWperp_re]
    rw [hs_val_eq]
    by_cases hg0 : g = 0
    · subst hg0; dsimp only [q]; simp [hΔ_C]
    · have hg2_ne : g ^ 2 ≠ 0 := (sq_pos_of_pos (lt_of_le_of_ne hg (Ne.symm hg0))).ne'
      have h1g2_ne : (1 + g ^ 2 : ℝ) ≠ 0 := by positivity
      have hCV_from_Δ : (star V ⬝ᵥ (blkC W *ᵥ V)).re = 1 - Δ / g ^ 2 := by
        field_simp [hg2_ne]; linarith [hΔ_C]
      rw [hCV_from_Δ]
      have ha_eq : a = 1 - Δ := by dsimp only [Δ]; ring
      rw [ha_eq]
      dsimp only [q]
      field_simp [hg2_ne, h1g2_ne]; ring
  -- `Δ ≤ d * g` (Cauchy–Schwarz on `Δ = g * (star (blkD W) ⬝ᵥ V).re`)
  have hΔ_le_dg : Δ ≤ d * g := by
    have hre1 : g * (star (blkD W) ⬝ᵥ V).re = Δ := by
      have := congrArg Complex.re heig_00
      rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul] at this
      dsimp only [Δ, a]; linarith
    have hcs : (star (blkD W) ⬝ᵥ V).re ≤ d := by
      have h1 : (star (blkD W) ⬝ᵥ V).re ≤ ‖star (blkD W) ⬝ᵥ V‖ := Complex.re_le_norm _
      have h2 : ‖star (blkD W) ⬝ᵥ V‖ ≤ ∑ p : Fin 2 × Fin 2, ‖blkD W p‖ * ‖V p‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul, Pi.star_apply, Complex.star_def, Complex.norm_conj]
      have h3 : (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ * ‖V p‖) ^ 2 ≤ d ^ 2 := by
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖blkD W p‖) (fun p => ‖V p‖)
        have hV1 : ∑ p : Fin 2 × Fin 2, ‖V p‖ ^ 2 = 1 := by
          have := congrArg Complex.re hV
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at this
          exact this
        rw [hV1, mul_one] at hcs2
        have hd2 : d ^ 2 = ∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [hd2]; exact hcs2
      have h2' : ∑ p : Fin 2 × Fin 2, ‖blkD W p‖ * ‖V p‖ ≤ d := by
        have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
        nlinarith [h3, hd_nn, Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) =>
          mul_nonneg (norm_nonneg (blkD W p)) (norm_nonneg (V p))]
      exact h1.trans (h2.trans h2')
    rw [← hre1]; nlinarith [hcs, hg]
  -- `Δ * (1 - V† C V) ≤ d^2` and `V† C V ≤ c`!
  have hd2_ge : Δ * (1 - (star V ⬝ᵥ (blkC W *ᵥ V)).re) ≤ d ^ 2 := by
    by_cases hg0 : g = 0
    · subst hg0; simp [hΔ_C]; exact sq_nonneg d
    · have hg2_pos : 0 < g ^ 2 := sq_pos_of_pos (lt_of_le_of_ne hg (Ne.symm hg0))
      have hre1 : g * (star (blkD W) ⬝ᵥ V).re = Δ := by
        have := congrArg Complex.re heig_00
        rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul] at this
        dsimp only [Δ, a]; linarith
      have hcs_sq : ((star (blkD W) ⬝ᵥ V).re) ^ 2 ≤ d ^ 2 := by
        have h1 := Complex.abs_re_le_norm (star (blkD W) ⬝ᵥ V)
        have h2 : ‖star (blkD W) ⬝ᵥ V‖ ≤ ∑ p : Fin 2 × Fin 2, ‖blkD W p‖ * ‖V p‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [norm_mul, Pi.star_apply, Complex.star_def, Complex.norm_conj]
        have h3 : (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ * ‖V p‖) ^ 2 ≤ d ^ 2 := by
          have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖blkD W p‖) (fun p => ‖V p‖)
          have hV1 : ∑ p : Fin 2 × Fin 2, ‖V p‖ ^ 2 = 1 := by
            have := congrArg Complex.re hV
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at this
            exact this
          rw [hV1, mul_one] at hcs2
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact hcs2
        have h2' : ∑ p : Fin 2 × Fin 2, ‖blkD W p‖ * ‖V p‖ ≤ d := by
          nlinarith [h3, Real.sqrt_nonneg (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2),
            Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) =>
              mul_nonneg (norm_nonneg (blkD W p)) (norm_nonneg (V p))]
        have habs : |((star (blkD W) ⬝ᵥ V).re)| ≤ d := h1.trans (h2.trans h2')
        have : (|((star (blkD W) ⬝ᵥ V).re)|) ^ 2 ≤ d ^ 2 := by
          nlinarith [habs, abs_nonneg ((star (blkD W) ⬝ᵥ V).re),
            Real.sqrt_nonneg (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2)]
        rwa [sq_abs] at this
      have hΔ2 : Δ ^ 2 ≤ g ^ 2 * d ^ 2 := by
        rw [← hre1, mul_pow]; exact mul_le_mul_of_nonneg_left hcs_sq hg2_pos.le
      have hΔ2_eq : Δ ^ 2 = g ^ 2 * (Δ * (1 - (star V ⬝ᵥ (blkC W *ᵥ V)).re)) := by
        rw [sq, hΔ_C]; ring
      rw [hΔ2_eq] at hΔ2
      nlinarith [hΔ2, hg2_pos]
  have hCV_le_c : (star V ⬝ᵥ (blkC W *ᵥ V)).re ≤ c := by
    have hC_bp := blkC_blockPos22 hW
    have hc_nn : 0 ≤ c := blockPos22_trace_nonneg hC_bp
    have hfrob_le : frobSq (blkC W) ≤ c ^ 2 := blockPos22_purity_le hC_bp
    have hcs : ((star V ⬝ᵥ (blkC W *ᵥ V)).re) ^ 2 ≤ frobSq (blkC W) := by
      have h1 : |(star V ⬝ᵥ (blkC W *ᵥ V)).re| ≤ ∑ p : Fin 2 × Fin 2, ∑ q' : Fin 2 × Fin 2,
          ‖blkC W p q'‖ * (‖V p‖ * ‖V q'‖) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q' _ => ?_)
        rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]; linarith
      have hsum_sq : (∑ p : Fin 2 × Fin 2, ∑ q' : Fin 2 × Fin 2, ‖blkC W p q'‖ * (‖V p‖ * ‖V q'‖)) ^ 2 ≤
          frobSq (blkC W) := by
        have hpair := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
          (fun pq => ‖blkC W pq.1 pq.2‖) (fun pq => ‖V pq.1‖ * ‖V pq.2‖)
        have hsplit (f : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ) :
            ∑ pq, f pq = ∑ p : Fin 2 × Fin 2, ∑ q' : Fin 2 × Fin 2, f (p, q') := Fintype.sum_prod_type f
        rw [hsplit, hsplit, hsplit] at hpair
        dsimp only at hpair
        have hV1 : ∑ p : Fin 2 × Fin 2, ‖V p‖ ^ 2 = 1 := by
          have := congrArg Complex.re hV
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at this
          exact this
        have hV2 : ∑ p : Fin 2 × Fin 2, ∑ q' : Fin 2 × Fin 2, (‖V p‖ * ‖V q'‖) ^ 2 = 1 := by
          simp_rw [mul_pow, ← Finset.mul_sum, hV1, mul_one]; exact hV1
        rw [hV2, mul_one] at hpair
        exact hpair.trans_eq (frobSq_eq_frobSqRect (blkC W)).symm
      have hnn : 0 ≤ ∑ p : Fin 2 × Fin 2, ∑ q' : Fin 2 × Fin 2, ‖blkC W p q'‖ * (‖V p‖ * ‖V q'‖) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have : (|(star V ⬝ᵥ (blkC W *ᵥ V)).re|) ^ 2 ≤ frobSq (blkC W) :=
        (by nlinarith [h1, hnn, abs_nonneg ((star V ⬝ᵥ (blkC W *ᵥ V)).re)] :
          (|(star V ⬝ᵥ (blkC W *ᵥ V)).re|) ^ 2 ≤ _ ^ 2).trans hsum_sq
      rwa [sq_abs] at this
    nlinarith [hcs, hfrob_le, hc_nn]
  -- Wait: let's also finish `condJA' g V K = blkJA W * R^2` and `condJB' g V K = blkJB W * R^2`!
  have hg0A : ∀ j : Fin 2, W (0, j.succ) (0, 0) + (g : ℂ) * (blkJA W *ᵥ V) j = 0 := by
    intro j
    have h1 := congrFun hW_top (0, j.succ)
    rw [hmulVec_top] at h1
    have hrhs : topVec g V (0, j.succ) = 0 := by fin_cases j <;> simp [topVec, liftCorner, Fin.succ]
    rw [hrhs] at h1
    simpa [mulVec, dotProduct, blkJA] using h1
  have hg0B : ∀ i : Fin 2, W (i.succ, 0) (0, 0) + (g : ℂ) * (blkJB W *ᵥ V) i = 0 := by
    intro i
    have h1 := congrFun hW_top (i.succ, 0)
    rw [hmulVec_top] at h1
    have hrhs : topVec g V (i.succ, 0) = 0 := by fin_cases i <;> simp [topVec, liftCorner, Fin.succ]
    rw [hrhs] at h1
    simpa [mulVec, dotProduct, blkJB] using h1
  have hcondJA : condJA' g V K = blkJA W * (cornerR g V * cornerR g V) := by
    ext j p
    rw [cornerR_mul_self g hV, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    simp only [condJA', of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, vecMulVec_apply, K, sub_mulVec, dotProduct_sub]
    have hPX0 : star (Pi.single (0, j.succ) (1 : ℂ)) ⬝ᵥ
        (vecMulVec X (star X) *ᵥ perpCorner g V (Pi.single p 1)) = 0 := by
      simp [dotProduct, mulVec, vecMulVec_apply, Pi.single_apply, hX_armA j]
    rw [hPX0, sub_zero]
    simp only [dotProduct, mulVec, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, perpCorner, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [sum_TT_split]
    have h00' : liftCorner (Pi.single p (1 : ℂ)) (0, 0) = 0 := by simp [liftCorner]
    have hA' : ∀ j' : Fin 2, liftCorner (Pi.single p (1 : ℂ)) (0, j'.succ) = 0 := by
      intro j'; fin_cases j' <;> simp [liftCorner, Fin.succ]
    have hB' : ∀ i' : Fin 2, liftCorner (Pi.single p (1 : ℂ)) (i'.succ, 0) = 0 := by
      intro i'; fin_cases i' <;> simp [liftCorner, Fin.succ]
    have hC' : ∀ q' : Fin 2 × Fin 2,
        liftCorner (Pi.single p (1 : ℂ)) (q'.1.succ, q'.2.succ) = (Pi.single p (1 : ℂ) : Fin 2 × Fin 2 → ℂ) q' := by
      intro ⟨q₁, q₂⟩; fin_cases q₁ <;> fin_cases q₂ <;> simp [liftCorner, Fin.succ]
    have hneA : ∀ j' : Fin 2, ((0 : T), j'.succ) ≠ (0, 0) := by
      intro j'; fin_cases j' <;> decide
    have hneB : ∀ i' : Fin 2, (i'.succ, (0 : T)) ≠ (0, 0) := by
      intro i'; fin_cases i' <;> decide
    have hneC : ∀ q' : Fin 2 × Fin 2, (q'.1.succ, q'.2.succ) ≠ (0, 0) := by
      intro ⟨q₁, q₂⟩; fin_cases q₁ <;> fin_cases q₂ <;> decide
    simp only [h00', hA', hB', hC', hneA, hneB, hneC, Pi.single_apply, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, Finset.sum_const_zero, mul_ite, Finset.sum_ite_eq',
      Finset.mem_univ]
    have hW00 : W (0, j.succ) (0, 0) = -(g : ℂ) * (blkJA W *ᵥ V) j := by
      linear_combination hg0A j
    rw [hW00]
    have hsum : ∑ r : Fin 2 × Fin 2, blkJA W j r * (V r * star (V p)) = (blkJA W *ᵥ V) j * star (V p) := by
      simp only [mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; dsimp only [blkJA, of_apply]; push_cast; ring
  have hcondJB : condJB' g V K = blkJB W * (cornerR g V * cornerR g V) := by
    ext i p
    rw [cornerR_mul_self g hV, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    simp only [condJB', of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, vecMulVec_apply, K, sub_mulVec, dotProduct_sub]
    have hPX0 : star (Pi.single (i.succ, 0) (1 : ℂ)) ⬝ᵥ
        (vecMulVec X (star X) *ᵥ perpCorner g V (Pi.single p 1)) = 0 := by
      simp [dotProduct, mulVec, vecMulVec_apply, Pi.single_apply, hX_armB i]
    rw [hPX0, sub_zero]
    simp only [dotProduct, mulVec, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, perpCorner, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [sum_TT_split]
    have h00' : liftCorner (Pi.single p (1 : ℂ)) (0, 0) = 0 := by simp [liftCorner]
    have hA' : ∀ j' : Fin 2, liftCorner (Pi.single p (1 : ℂ)) (0, j'.succ) = 0 := by
      intro j'; fin_cases j' <;> simp [liftCorner, Fin.succ]
    have hB' : ∀ i' : Fin 2, liftCorner (Pi.single p (1 : ℂ)) (i'.succ, 0) = 0 := by
      intro i'; fin_cases i' <;> simp [liftCorner, Fin.succ]
    have hC' : ∀ q' : Fin 2 × Fin 2,
        liftCorner (Pi.single p (1 : ℂ)) (q'.1.succ, q'.2.succ) = (Pi.single p (1 : ℂ) : Fin 2 × Fin 2 → ℂ) q' := by
      intro ⟨q₁, q₂⟩; fin_cases q₁ <;> fin_cases q₂ <;> simp [liftCorner, Fin.succ]
    have hneA : ∀ j' : Fin 2, ((0 : T), j'.succ) ≠ (0, 0) := by
      intro j'; fin_cases j' <;> decide
    have hneB : ∀ i' : Fin 2, (i'.succ, (0 : T)) ≠ (0, 0) := by
      intro i'; fin_cases i' <;> decide
    have hneC : ∀ q' : Fin 2 × Fin 2, (q'.1.succ, q'.2.succ) ≠ (0, 0) := by
      intro ⟨q₁, q₂⟩; fin_cases q₁ <;> fin_cases q₂ <;> decide
    simp only [h00', hA', hB', hC', hneA, hneB, hneC, Pi.single_apply, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, Finset.sum_const_zero, mul_ite, Finset.sum_ite_eq',
      Finset.mem_univ]
    have hW00 : W (i.succ, 0) (0, 0) = -(g : ℂ) * (blkJB W *ᵥ V) i := by
      linear_combination hg0B i
    rw [hW00]
    have hsum : ∑ r : Fin 2 × Fin 2, blkJB W i r * (V r * star (V p)) = (blkJB W *ᵥ V) i * star (V p) := by
      simp only [mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; dsimp only [blkJB, of_apply]; push_cast; ring
  exact ⟨hK_cond, hK_tr, hblkA, hblkB, hblkH, hc_eq, hblkD_eq, hΔ_C, hΔ_s, hΔ_le_dg,
    hd2_ge, hCV_le_c, hcondJA, hcondJB⟩

/-! ### 6. Unconditional Construction of `ExtHyp`, `P_X`-Interpolation, and All Purity Bounds -/

/-- Interpolation with `P_X`: if `W = P_X + ε • K₁` is block-positive with `W X = X`, `tr W = 1 + ε`,
and `0 < e ≤ ε`, then `W_e = P_X + e • K₁` is also block-positive with `W_e X = X`, `tr W_e = 1 + e`! -/
theorem blockPos_interp {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε e : ℝ}
    (hs_unit : ∑ i : T, s i ^ 2 = 1) (hε : 0 < ε) (he : 0 < e) (heε : e ≤ ε)
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let PX := vecMulVec (schmidtVec s) (star (schmidtVec s))
    let K := W - PX
    let We := PX + ((e / ε : ℝ) : ℂ) • K
    BlockPositive We ∧ We *ᵥ schmidtVec s = schmidtVec s ∧ We.trace.re = 1 + e ∧
      We - PX = ((e / ε : ℝ) : ℂ) • K := by
  intro PX K We
  have hX1 : star (schmidtVec s) ⬝ᵥ schmidtVec s = 1 := by
    simp only [dotProduct, schmidtVec, Pi.star_apply, Fintype.sum_prod_type]
    have h1 : ∑ i : T, ∑ j : T,
        star (if i = j then (s i : ℂ) else 0) * (if i = j then (s i : ℂ) else 0) =
        ∑ i : T, ((s i ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Complex.star_def, Complex.conj_ofReal, sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, ← Complex.ofReal_sum, hs_unit, Complex.ofReal_one]
  have hPX_herm : PX.IsHermitian := by
    ext p q; simp [PX, conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hPX_bp : BlockPositive PX := by
    refine ⟨hPX_herm, fun u v => ?_⟩
    have h1 : star (ket u v) ⬝ᵥ (PX *ᵥ ket u v) =
        ((‖star (schmidtVec s) ⬝ᵥ ket u v‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : PX *ᵥ ket u v = (star (schmidtVec s) ⬝ᵥ ket u v) • schmidtVec s := by
        ext p; simp only [PX, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have hconj : star (ket u v) ⬝ᵥ schmidtVec s = star (star (schmidtVec s) ⬝ᵥ ket u v) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hconj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h1, Complex.ofReal_re]; exact sq_nonneg _
  have hWe_conv : We = ((1 - e / ε : ℝ) : ℂ) • PX + ((e / ε : ℝ) : ℂ) • W := by
    dsimp only [We, K]; ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hlam0 : 0 ≤ e / ε := div_nonneg he.le hε.le
  have h1lam0 : 0 ≤ 1 - e / ε := by rw [sub_nonneg, div_le_one hε]; exact heε
  have hWe_bp : BlockPositive We := by
    rw [hWe_conv]
    refine ⟨?_, fun u v => ?_⟩
    · ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, star_add,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      have h1 := hPX_herm.apply p q; have h2 := hW.1.apply p q
      simp only [conjTranspose_apply, Complex.star_def] at h1 h2
      rw [h1, h2]
    · rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact add_nonneg (mul_nonneg h1lam0 (hPX_bp.2 u v)) (mul_nonneg hlam0 (hW.2 u v))
  have hPX_eig : PX *ᵥ schmidtVec s = schmidtVec s := by
    have hmul : PX *ᵥ schmidtVec s = (star (schmidtVec s) ⬝ᵥ schmidtVec s) • schmidtVec s := by
      ext p; simp only [PX, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, hX1, one_smul]
  have hWe_eig : We *ᵥ schmidtVec s = schmidtVec s := by
    rw [hWe_conv, add_mulVec, smul_mulVec, smul_mulVec, hPX_eig, heig, ← add_smul]
    have : ((1 - e / ε : ℝ) : ℂ) + ((e / ε : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [this, one_smul]
  have hPX_tr : PX.trace.re = 1 := by
    have h1 : PX.trace = 1 := by
      simp only [Matrix.trace, diag_apply, PX, vecMulVec_apply, Pi.star_apply]
      have : ∑ p : T × T, schmidtVec s p * star (schmidtVec s p) =
          star (schmidtVec s) ⬝ᵥ schmidtVec s := by
        simp only [dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this, hX1]
    rw [h1, Complex.one_re]
  have hWe_tr : We.trace.re = 1 + e := by
    rw [hWe_conv, trace_add, trace_smul, trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hPX_tr, htr]
    field_simp [hε.ne']; ring
  have hsub : We - PX = ((e / ε : ℝ) : ℂ) • K := by
    dsimp only [We]; ext p q; simp
  exact ⟨hWe_bp, hWe_eig, hWe_tr, hsub⟩

set_option maxHeartbeats 800000 in
/-- Construct `ExtHyp g e (frobSq K / e^2)` from any aligned block-positive operator `W`
with `W *ᵥ schmidtVec s = schmidtVec s`, `W.trace.re = 1 + e`, `0 < e`, `e ≤ 1`, `0 < g`. -/
def mkExtHyp {W : Big} (hW : BlockPositive W) {s : T → ℝ} {e : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0)
    (he : 0 < e) (he_le1 : e ≤ 1) (hg_pos : 0 < schmidtG s)
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + e) :
    ExtHyp (schmidtG s) e (frobSq (W - vecMulVec (schmidtVec s) (star (schmidtVec s))) / e ^ 2) := by
  let PX := vecMulVec (schmidtVec s) (star (schmidtVec s))
  let K := W - PX
  let g := schmidtG s
  let V := schmidtV s
  obtain ⟨hg_nn, hV1, hg2, hp_eq, hq_eq, htop_eq⟩ := schmidtGV_props hs_nn hs_unit hs0
  have hW_top : W *ᵥ topVec g V = topVec g V := by
    have h1 : (s 0 : ℂ) • (W *ᵥ topVec g V) = (s 0 : ℂ) • topVec g V := by
      rw [← mulVec_smul, htop_eq, heig]
    have hs0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    ext p; exact mul_left_cancel₀ hs0c (congrFun h1 p)
  have hX_eq : ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • topVec g V = schmidtVec s := by
    have hrt : (Real.sqrt (1 + g ^ 2))⁻¹ = s 0 := by
      have h1 : (1 + g ^ 2)⁻¹ = s 0 ^ 2 := by rw [hp_eq, one_div]
      rw [← Real.sqrt_inv, h1, Real.sqrt_sq hs0.le]
    rw [← Complex.ofReal_inv, hrt]; exact htop_eq
  have hPX_eq : vecMulVec (((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • topVec g V)
      (star (((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • topVec g V)) = PX := by
    rw [hX_eq]
  obtain ⟨hK_cond, hK_tr, hblkA, hblkB, hblkH, hc_eq, _, _, hΔ_s, hΔ_le_dg, _, _, hcondJA, hcondJB⟩ :=
    aligned_identities hW hg_nn hV1 hW_top htr
  rw [hPX_eq] at hK_cond hK_tr hblkA hblkB hblkH hΔ_s hcondJA hcondJB
  -- Rescaled conditional operator `K1 := e⁻¹ • K` has `tr K1 = 1`!
  have he_ne : e ≠ 0 := he.ne'
  have hA_psd : (blkA W).PosSemidef := blkA_psd hW
  have hB_psd : (blkB W).PosSemidef := blkB_psd hW
  have htrA_nn : 0 ≤ (blkA W).trace.re := by
    have h0 := (Complex.nonneg_iff.mp (hA_psd.diag_nonneg (i := 0))).1
    have h1 := (Complex.nonneg_iff.mp (hA_psd.diag_nonneg (i := 1))).1
    simp [Matrix.trace, diag_apply, Fin.sum_univ_two]; linarith
  have htrB_nn : 0 ≤ (blkB W).trace.re := by
    have h0 := (Complex.nonneg_iff.mp (hB_psd.diag_nonneg (i := 0))).1
    have h1 := (Complex.nonneg_iff.mp (hB_psd.diag_nonneg (i := 1))).1
    simp [Matrix.trace, diag_apply, Fin.sum_univ_two]; linarith
  have hphys := lem_physical_diagonal hW hs_nn hs_unit heig htr
  dsimp only at hphys
  obtain ⟨hbW_le, _, _, ha_diff⟩ := hphys
  have hblocks := lem_blocks hg_nn hV1 hK_cond
  dsimp only at hblocks
  obtain ⟨_, _, hz_nn, hz_le, hs_le_cS, h2gh_W, hJ'_W, hS2_W⟩ := hblocks
  have htr_S : (condCornerS g V K).trace.re = e - ((blkA W).trace.re + (blkB W).trace.re) := by
    have h1 := K_trace_re_eq g hV1 hK_cond.1 hK_cond.2.1
    rw [hK_tr, hblkA, hblkB] at h1; linarith
  -- Define rescaled scalar parameters (`b = b_W / e`, `s = s_W / e`, `U0 = U0_W / e`, `h = h_W / e`,
  -- `JK2 = JK2_W / e^2`, `S2 = S2_W / e^2`)!
  let bW := (blkA W).trace.re + (blkB W).trace.re
  let sW := (star V ⬝ᵥ (condCornerS g V K *ᵥ V)).re
  let U0W := Real.sqrt ((blkA W).trace.re * (blkB W).trace.re)
  let hW_val := Real.sqrt (frobSq (blkH W))
  let JKA := condJA' g V K * cornerRInv g V
  let JKB := condJB' g V K * cornerRInv g V
  let JK2W := frobSqRect JKA + frobSqRect JKB
  let S2W := frobSq (condCornerS g V K)
  have hJKA_eq : JKA = blkJA W * cornerR g V := by
    dsimp only [JKA]; rw [hcondJA, Matrix.mul_assoc, Matrix.mul_assoc, cornerR_mul_inv g hV1, Matrix.mul_one]
  have hJKB_eq : JKB = blkJB W * cornerR g V := by
    dsimp only [JKB]; rw [hcondJB, Matrix.mul_assoc, Matrix.mul_assoc, cornerR_mul_inv g hV1, Matrix.mul_one]
  have hRA := frobSqRect_mul_R_bounds g hV1 (blkJA W)
  have hRB := frobSqRect_mul_R_bounds g hV1 (blkJB W)
  dsimp only at hRA hRB
  have hJ_phys_W : frobSqRect (blkJA W) + frobSqRect (blkJB W) ≤ bW * (blkC W).trace.re :=
    blkJ_frobSq_le hW
  have hJK_blocks_W : JK2W ≤ bW * ((e - bW) + g ^ 2 * sW + 2 * g * U0W + 2 * g * hW_val) := by
    have h1 : JK2W ≤ frobSqRect (condJA' g V K) + frobSqRect (condJB' g V K) := by
      dsimp only [JK2W]; rw [hJKA_eq, hJKB_eq, hcondJA, hcondJB]; linarith [hRA.1, hRB.1]
    have h2 : frobSqRect (condJA' g V K) + frobSqRect (condJB' g V K) ≤
        bW * ((e - bW) + g ^ 2 * sW + 2 * g * U0W + 2 * g * hW_val) := by
      rw [hblkA, hblkB, hblkH, htr_S] at hJ'_W; exact hJ'_W
    exact h1.trans h2
  have hJK_phys_W : JK2W ≤ bW * (1 + g ^ 2) * (blkC W).trace.re := by
    have h1 : JK2W ≤ (1 + g ^ 2) * (frobSqRect (blkJA W) + frobSqRect (blkJB W)) := by
      dsimp only [JK2W]; rw [hJKA_eq, hJKB_eq]; linarith [hRA.2.1, hRB.2.1]
    have h2 : (1 + g ^ 2) * (frobSqRect (blkJA W) + frobSqRect (blkJB W)) ≤
        (1 + g ^ 2) * (bW * (blkC W).trace.re) :=
      mul_le_mul_of_nonneg_left hJ_phys_W (by positivity)
    linarith [h1.trans h2]
  have hJK_comb_W : (2 + g ^ 2) * JK2W ≤
      bW * ((e - bW) + g ^ 2 * sW + 2 * g * U0W + 2 * g * hW_val) +
      bW * (1 + g ^ 2) * (blkC W).trace.re := by
    have heq : (2 + g ^ 2) * JK2W =
        (frobSqRect (condJA' g V K) + frobSqRect (condJB' g V K)) +
        (1 + g ^ 2) * (frobSqRect (blkJA W) + frobSqRect (blkJB W)) := by
      dsimp only [JK2W]; rw [hJKA_eq, hJKB_eq, hcondJA, hcondJB]; linarith [hRA.2.2, hRB.2.2]
    have h1 : frobSqRect (condJA' g V K) + frobSqRect (condJB' g V K) ≤
        bW * ((e - bW) + g ^ 2 * sW + 2 * g * U0W + 2 * g * hW_val) := by
      rw [hblkA, hblkB, hblkH, htr_S] at hJ'_W; exact hJ'_W
    have h2 : (1 + g ^ 2) * (frobSqRect (blkJA W) + frobSqRect (blkJB W)) ≤
        bW * (1 + g ^ 2) * (blkC W).trace.re := by
      have := mul_le_mul_of_nonneg_left hJ_phys_W (by positivity : (0 : ℝ) ≤ 1 + g ^ 2)
      linarith
    linarith
  have hq_pos : 0 < g ^ 2 / (1 + g ^ 2) := by positivity
  have hsW_abs : -e ≤ sW ∧ sW ≤ e := by
    have h1 : |1 - (W (0, 0) (0, 0)).re - g ^ 2 / (1 + g ^ 2)| ≤ g ^ 2 / (1 + g ^ 2) * e := by
      rw [← hq_eq]
      have : 1 - (W (0, 0) (0, 0)).re - (1 - s 0 ^ 2) = -((W (0, 0) (0, 0)).re - s 0 ^ 2) := by ring
      rw [this, abs_neg]; exact ha_diff
    rw [hΔ_s] at h1
    have h2 : g ^ 2 / (1 + g ^ 2) * (1 - sW) - g ^ 2 / (1 + g ^ 2) = -(g ^ 2 / (1 + g ^ 2)) * sW := by ring
    rw [h2, abs_mul, abs_neg, abs_of_pos hq_pos] at h1
    have h3 : |sW| ≤ e := le_of_mul_le_mul_left h1 hq_pos
    exact abs_le.mp h3
  have hcW_nn : 0 ≤ (blkC W).trace.re := blockPos22_trace_nonneg (blkC_blockPos22 hW)
  have hcW_eq : (blkC W).trace.re = e + g ^ 2 / (1 + g ^ 2) * (1 - sW) - bW := by
    rw [hc_eq, hΔ_s]
  have haW_eq : (W (0, 0) (0, 0)).re = 1 - g ^ 2 / (1 + g ^ 2) * (1 - sW) := by linarith only [hΔ_s]
  have hdh_W : Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) + hW_val ≤
      Real.sqrt ((W (0, 0) (0, 0)).re * (blkC W).trace.re) + U0W := blkD_add_blkH_le hW
  have hK2_W : frobSq K ≤ bW ^ 2 + 2 * (hW_val ^ 2 - U0W ^ 2) + 2 * JK2W + S2W := by
    have h1 := K_frobSq_eq g hV1 hK_cond.1 hK_cond.2.1
    rw [hblkA, hblkB, hblkH] at h1
    have hfA := psd2_frobSq_le hA_psd
    have hfB := psd2_frobSq_le hB_psd
    have hU0sq : U0W ^ 2 = (blkA W).trace.re * (blkB W).trace.re :=
      Real.sq_sqrt (mul_nonneg htrA_nn htrB_nn)
    have hhsq : hW_val ^ 2 = frobSq (blkH W) := Real.sq_sqrt (frobSq_nonneg _)
    have hsqAB : (blkA W).trace.re ^ 2 + (blkB W).trace.re ^ 2 = bW ^ 2 - 2 * U0W ^ 2 := by
      have hid : ((blkA W).trace.re + (blkB W).trace.re) ^ 2 =
          (blkA W).trace.re ^ 2 + (blkB W).trace.re ^ 2 + 2 * ((blkA W).trace.re * (blkB W).trace.re) := by ring
      change (blkA W).trace.re ^ 2 + (blkB W).trace.re ^ 2 =
          ((blkA W).trace.re + (blkB W).trace.re) ^ 2 - 2 * U0W ^ 2
      linarith only [hid, hU0sq]
    change frobSq K ≤ bW ^ 2 + 2 * (hW_val ^ 2 - U0W ^ 2) +
        2 * (frobSqRect (condJA' g V K * cornerRInv g V) + frobSqRect (condJB' g V K * cornerRInv g V)) +
        frobSq (condCornerS g V K)
    linarith only [h1, hfA, hfB, hsqAB, hhsq]
  refine
    { b := bW / e
      s := sW / e
      U0 := U0W / e
      h := hW_val / e
      JK2 := JK2W / e ^ 2
      S2 := S2W / e ^ 2
      hb0 := div_nonneg (add_nonneg htrA_nn htrB_nn) he.le
      hb2 := by rw [div_le_iff₀ he]; linarith only [hbW_le]
      hs_lo := by rw [le_div_iff₀ he]; linarith only [hsW_abs.1]
      hs_hi := by rw [div_le_iff₀ he]; linarith only [hsW_abs.2]
      hs_c := by
        have h1 : sW ≤ e - bW := by rw [← htr_S]; exact hs_le_cS
        rw [le_sub_iff_add_le, ← add_div, div_le_one he]; linarith only [h1]
      hU0_nn := div_nonneg (Real.sqrt_nonneg _) he.le
      hU0_le := by
        have h2U0 : 2 * U0W ≤ bW := by
          have h1 : g * (2 * U0W) ≤ g * bW := by
            have : 2 * g * U0W ≤ g * bW := by simpa only [hblkA, hblkB] using hz_le
            linarith only [this]
          exact le_of_mul_le_mul_left h1 hg_pos
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h2U0 he.le
      hh_nn := div_nonneg (Real.sqrt_nonneg _) he.le
      hΔ_nn := by
        rw [mul_div_cancel₀ _ he_ne]
        exact mul_nonneg hq_pos.le (by linarith only [hsW_abs.2, he_le1])
      hΔ_le1 := by
        have haW_nn : 0 ≤ (W (0, 0) (0, 0)).re := by
          have := hW.2 (Pi.single 0 1) (Pi.single 0 1)
          have hket : ket (Pi.single (0 : T) (1 : ℂ)) (Pi.single (0 : T) (1 : ℂ)) =
              Pi.single ((0, 0) : T × T) (1 : ℂ) := by
            ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [ket, Pi.single_apply]
          rw [hket] at this
          simpa [dotProduct, mulVec, Pi.single_apply] using this
        rw [mul_div_cancel₀ _ he_ne, ← hΔ_s]
        linarith only [haW_nn]
      hc'_nn := by
        have h1 : (1 - bW / e) + g ^ 2 / (1 + g ^ 2) * (1 - e * (sW / e)) / e =
            (blkC W).trace.re / e := by
          rw [hcW_eq]; field_simp [he_ne]; ring
        rw [h1]; exact div_nonneg hcW_nn he.le
      h2gh := by
        have h1 : 2 * g * hW_val ≤ (e - bW) + g ^ 2 * sW + 2 * g * U0W := by
          dsimp only [g, V, K, bW, sW, U0W, hW_val] at htr_S ⊢
          simpa only [hblkA, hblkB, hblkH, htr_S] using h2gh_W
        have h2 : 2 * g * (hW_val / e) = (2 * g * hW_val) / e := by ring
        have h3 : (1 - bW / e) + g ^ 2 * (sW / e) + 2 * g * (U0W / e) =
            ((e - bW) + g ^ 2 * sW + 2 * g * U0W) / e := by field_simp [he_ne]
        rw [h2, h3]; exact div_le_div_of_nonneg_right h1 he.le
      hh_phys := by
        have h1 : g ^ 2 / (1 + g ^ 2) * (1 - e * (sW / e)) / g + e * (hW_val / e) =
            (1 - (W (0, 0) (0, 0)).re) / g + hW_val := by
          dsimp only [g, V, K, sW] at hΔ_s ⊢
          rw [hΔ_s]; field_simp [he_ne, hg_pos.ne']
        have h2 : (1 - (W (0, 0) (0, 0)).re) / g ≤ Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) := by
          rw [div_le_iff₀ hg_pos]; exact hΔ_le_dg
        have h3 : e * ((1 - bW / e) + g ^ 2 / (1 + g ^ 2) * (1 - e * (sW / e)) / e) =
            (blkC W).trace.re := by
          rw [hcW_eq]; field_simp [he_ne]; ring
        have h4 : 1 - g ^ 2 / (1 + g ^ 2) * (1 - e * (sW / e)) = (W (0, 0) (0, 0)).re := by
          rw [haW_eq]; field_simp [he_ne]
        have h5 : e * (U0W / e) = U0W := mul_div_cancel₀ _ he_ne
        rw [h1, h3, h4, h5]; linarith only [h2, hdh_W]
      hJK_blocks := by
        rw [div_le_iff₀ (sq_pos_of_pos he)]
        have h1 : bW / e * ((1 - bW / e) + g ^ 2 * (sW / e) + 2 * g * (U0W / e) + 2 * g * (hW_val / e)) * e ^ 2 =
            bW * ((e - bW) + g ^ 2 * sW + 2 * g * U0W + 2 * g * hW_val) := by
          field_simp [he_ne]
        rw [h1]; exact hJK_blocks_W
      hJK_phys := by
        rw [div_le_iff₀ (sq_pos_of_pos he)]
        have h1 : bW / e * (1 + g ^ 2) * ((1 - bW / e) + g ^ 2 / (1 + g ^ 2) * (1 - e * (sW / e)) / e) * e ^ 2 =
            bW * (1 + g ^ 2) * (blkC W).trace.re := by
          rw [hcW_eq]; field_simp [he_ne]; ring
        rw [h1]; exact hJK_phys_W
      hJK_comb := by
        have h1 : (2 + g ^ 2) * (JK2W / e ^ 2) = ((2 + g ^ 2) * JK2W) / e ^ 2 := by ring
        have h2 : bW / e * ((1 - bW / e) + g ^ 2 * (sW / e) + 2 * g * (U0W / e) + 2 * g * (hW_val / e)) +
            bW / e * (1 + g ^ 2) * ((1 - bW / e) + g ^ 2 / (1 + g ^ 2) * (1 - e * (sW / e)) / e) =
            (bW * ((e - bW) + g ^ 2 * sW + 2 * g * U0W + 2 * g * hW_val) +
              bW * (1 + g ^ 2) * (blkC W).trace.re) / e ^ 2 := by
          rw [hcW_eq]; field_simp [he_ne]; ring
        rw [h1, h2]; exact div_le_div_of_nonneg_right hJK_comb_W (sq_nonneg e)
      hS2 := by
        have h1 : S2W ≤ ((e - bW) + g ^ 2 * sW + 2 * g * U0W) ^ 2 -
            2 * g * U0W * (1 + g ^ 2) * sW - g ^ 2 * (2 + g ^ 2) * sW ^ 2 := by
          dsimp only [g, V, K, S2W, bW, sW, U0W] at htr_S ⊢
          simpa only [hblkA, hblkB, htr_S] using hS2_W
        have h2 : ((1 - bW / e) + g ^ 2 * (sW / e) + 2 * g * (U0W / e)) ^ 2 -
            2 * g * (U0W / e) * (1 + g ^ 2) * (sW / e) - g ^ 2 * (2 + g ^ 2) * (sW / e) ^ 2 =
            (((e - bW) + g ^ 2 * sW + 2 * g * U0W) ^ 2 -
              2 * g * U0W * (1 + g ^ 2) * sW - g ^ 2 * (2 + g ^ 2) * sW ^ 2) / e ^ 2 := by
          field_simp [he_ne]
        rw [h2]; exact div_le_div_of_nonneg_right h1 (sq_nonneg e)
      hK2 := by
        have h1 : (bW / e) ^ 2 + 2 * ((hW_val / e) ^ 2 - (U0W / e) ^ 2) + 2 * (JK2W / e ^ 2) + S2W / e ^ 2 =
            (bW ^ 2 + 2 * (hW_val ^ 2 - U0W ^ 2) + 2 * JK2W + S2W) / e ^ 2 := by
          field_simp [he_ne]
        rw [h1]; exact div_le_div_of_nonneg_right hK2_W (sq_nonneg e) }

/-- **UNCONDITIONAL `lem:extensions` FOR ROW 3**:
For any aligned block-positive `W` with `0.38 ≤ g ≤ 0.715` and `0.15 ≤ ε`, `frobSq K ≤ 4.74 * ε^2`! -/
theorem lem_extensions_tilt_150 {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0)
    (hε_lo : (0.15 : ℝ) ≤ ε)
    (hg_lo : (0.38 : ℝ) ≤ schmidtG s) (hg_hi : schmidtG s ≤ (0.715 : ℝ))
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let K := W - vecMulVec (schmidtVec s) (star (schmidtVec s))
    frobSq K ≤ 4.74 * ε ^ 2 := by
  intro K
  have hε_pos : 0 < ε := by linarith
  have he_pos : (0 : ℝ) < 0.15 := by norm_num
  have hinterp := blockPos_interp hW hs_unit hε_pos he_pos hε_lo heig htr
  dsimp only at hinterp
  obtain ⟨hWe_bp, hWe_eig, hWe_tr, hWe_sub⟩ := hinterp
  have hExt := mkExtHyp hWe_bp hs_nn hs_unit hs0 he_pos (by norm_num) (by linarith) hWe_eig hWe_tr
  have hcert := Qutrit.ConditionalSoundness.checkRow_sound
    (gLo := 38000000) (gHi := 71500000) (e := 15000000) (k := 474000000)
    (t := Qutrit.ConditionalCertTilt.tree_380_715_150_4740) (g := schmidtG s)
    (by decide) (by decide) (by decide) (by decide)
    Qutrit.ConditionalCertTilt.ok_380_715_150_4740
    (by dsimp [SR, S]; norm_num; linarith [hg_lo])
    (by dsimp [SR, S]; norm_num; linarith [hg_hi])
    (by convert hExt using 1; dsimp [SR, S]; norm_num)
  have hK_rel : frobSq (vecMulVec (schmidtVec s) (star (schmidtVec s)) + ((0.15 / ε : ℝ) : ℂ) • (W - vecMulVec (schmidtVec s) (star (schmidtVec s))) -
      vecMulVec (schmidtVec s) (star (schmidtVec s))) / (0.15 : ℝ) ^ 2 = frobSq K / ε ^ 2 := by
    rw [hWe_sub, frobSq_scale]
    dsimp only [K]
    have : (0.15 : ℝ) ^ 2 ≠ 0 := by norm_num
    field_simp [this, hε_pos.ne']
  rw [hK_rel] at hcert
  have h474 : ((474000000 : Int) : ℝ) / SR = 4.74 := by dsimp [SR, S]; norm_num
  rw [h474, div_le_iff₀ (sq_pos_of_pos hε_pos)] at hcert
  exact hcert

/-- **UNCONDITIONAL `lem:extensions` FOR ROW 4**:
For any aligned block-positive `W` with `0.38 ≤ g ≤ 0.715` and `0.21 ≤ ε`, `frobSq K ≤ 4.45 * ε^2`! -/
theorem lem_extensions_tilt_210 {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0)
    (hε_lo : (0.21 : ℝ) ≤ ε)
    (hg_lo : (0.38 : ℝ) ≤ schmidtG s) (hg_hi : schmidtG s ≤ (0.715 : ℝ))
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let K := W - vecMulVec (schmidtVec s) (star (schmidtVec s))
    frobSq K ≤ 4.45 * ε ^ 2 := by
  intro K
  have hε_pos : 0 < ε := by linarith
  have he_pos : (0 : ℝ) < 0.21 := by norm_num
  have hinterp := blockPos_interp hW hs_unit hε_pos he_pos hε_lo heig htr
  dsimp only at hinterp
  obtain ⟨hWe_bp, hWe_eig, hWe_tr, hWe_sub⟩ := hinterp
  have hExt := mkExtHyp hWe_bp hs_nn hs_unit hs0 he_pos (by norm_num) (by linarith) hWe_eig hWe_tr
  have hcert := Qutrit.ConditionalSoundness.checkRow_sound
    (gLo := 38000000) (gHi := 71500000) (e := 21000000) (k := 445000000)
    (t := Qutrit.ConditionalCertTilt2.tree_380_715_210_4450) (g := schmidtG s)
    (by decide) (by decide) (by decide) (by decide)
    Qutrit.ConditionalCertTilt2.ok_380_715_210_4450
    (by dsimp [SR, S]; norm_num; linarith [hg_lo])
    (by dsimp [SR, S]; norm_num; linarith [hg_hi])
    (by convert hExt using 1; dsimp [SR, S]; norm_num)
  have hK_rel : frobSq (vecMulVec (schmidtVec s) (star (schmidtVec s)) + ((0.21 / ε : ℝ) : ℂ) • (W - vecMulVec (schmidtVec s) (star (schmidtVec s))) -
      vecMulVec (schmidtVec s) (star (schmidtVec s))) / (0.21 : ℝ) ^ 2 = frobSq K / ε ^ 2 := by
    rw [hWe_sub, frobSq_scale]
    dsimp only [K]
    have : (0.21 : ℝ) ^ 2 ≠ 0 := by norm_num
    field_simp [this, hε_pos.ne']
  rw [hK_rel] at hcert
  have h445 : ((445000000 : Int) : ℝ) / SR = 4.45 := by dsimp [SR, S]; norm_num
  rw [h445, div_le_iff₀ (sq_pos_of_pos hε_pos)] at hcert
  exact hcert

/-- **UNCONDITIONAL `lem:elementary` ON `[0.42, 0.715]`**:
For any aligned block-positive `W` with `0.42 ≤ g ≤ 0.715`, `frobSq K ≤ 4.93 * ε^2`! -/
theorem lem_elementary_493_aligned {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0)
    (hε_pos : 0 < ε)
    (hg_lo : (0.42 : ℝ) ≤ schmidtG s) (hg_hi : schmidtG s ≤ (0.715 : ℝ))
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let K := W - vecMulVec (schmidtVec s) (star (schmidtVec s))
    frobSq K ≤ 4.93 * ε ^ 2 := by
  intro K
  let g := schmidtG s
  let e := min ε 1
  have he_pos : 0 < e := lt_min hε_pos zero_lt_one
  have he_le1 : e ≤ 1 := min_le_right ε 1
  have he_leε : e ≤ ε := min_le_left ε 1
  have hg_nn : 0 ≤ g := by linarith
  have hinterp := blockPos_interp hW hs_unit hε_pos he_pos he_leε heig htr
  dsimp only at hinterp
  obtain ⟨hWe_bp, hWe_eig, hWe_tr, hWe_sub⟩ := hinterp
  have hExt := mkExtHyp hWe_bp hs_nn hs_unit hs0 he_pos he_le1 (by linarith) hWe_eig hWe_tr
  have hK_rel : frobSq (vecMulVec (schmidtVec s) (star (schmidtVec s)) + ((e / ε : ℝ) : ℂ) • (W - vecMulVec (schmidtVec s) (star (schmidtVec s))) -
      vecMulVec (schmidtVec s) (star (schmidtVec s))) / e ^ 2 = frobSq K / ε ^ 2 := by
    rw [hWe_sub, frobSq_scale]
    dsimp only [K]
    field_simp [he_pos.ne', hε_pos.ne']
  have h_elem := lem_elementary_scalar
    (g := g) (b := hExt.b) (c := 1 - hExt.b) (s := hExt.s) (z := 2 * g * hExt.U0)
    (h := hExt.h) (τ := (1 - hExt.b) + g ^ 2 * hExt.s + 2 * g * hExt.U0) (K2 := frobSq K / ε ^ 2)
    (by linarith) (by linarith) hExt.hb0 (by ring)
    (by nlinarith [hExt.hU0_nn, hg_nn]) (by nlinarith [hExt.hU0_le, hg_nn]) hExt.hs_c
    hExt.hh_nn hExt.h2gh rfl
    (by
      have hK2' : frobSq K / ε ^ 2 ≤ hExt.b ^ 2 + 2 * (hExt.h ^ 2 - hExt.U0 ^ 2) + 2 * hExt.JK2 + hExt.S2 := by
        rw [← hK_rel]; exact hExt.hK2
      have hU0_id : (2 * g * hExt.U0) ^ 2 / (2 * g ^ 2) = 2 * hExt.U0 ^ 2 := by
        have hgne : g ≠ 0 := by linarith
        field_simp [hgne]
      linarith only [hK2', hExt.hJK_blocks, hExt.hS2, hU0_id])
  have h493 := elementary_493 hg_lo hg_hi
  have hle : frobSq K / ε ^ 2 ≤ 4.93 := h_elem.trans h493
  rwa [div_le_iff₀ (sq_pos_of_pos hε_pos)] at hle

/-- **UNCONDITIONAL `lem:norm-cert` ON `g ≥ 0.715`** (discharged via `BernsteinBridge.lem_norm_cert`!):
For any aligned block-positive `W` with sorted Schmidt coefficients `s 0 ≥ s 1 ≥ s 2 ≥ 0`
and `0.715 ≤ g`, `frobSq K ≤ 4.02 * ε^2`! -/
theorem lem_norm_cert_aligned {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1)
    (hs21 : s 2 ≤ s 1) (hs10 : s 1 ≤ s 0) (hs0 : 0 < s 0)
    (hg_lo : (0.715 : ℝ) ≤ schmidtG s)
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let K := W - vecMulVec (schmidtVec s) (star (schmidtVec s))
    frobSq K ≤ 4.02 * ε ^ 2 := by
  intro K
  let g := schmidtG s
  let V := schmidtV s
  obtain ⟨hg_nn, hV1, hg2, hp_eq, _, htop_eq⟩ := schmidtGV_props hs_nn hs_unit hs0
  have hW_top : W *ᵥ topVec g V = topVec g V := by
    have h1 : (s 0 : ℂ) • (W *ᵥ topVec g V) = (s 0 : ℂ) • topVec g V := by
      rw [← mulVec_smul, htop_eq, heig]
    have hs0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    ext p; exact mul_left_cancel₀ hs0c (congrFun h1 p)
  have hX_eq : ((Real.sqrt (1 + g ^ 2))⁻¹ : ℂ) • topVec g V = schmidtVec s := by
    have hrt : (Real.sqrt (1 + g ^ 2))⁻¹ = s 0 := by
      have h1 : (1 + g ^ 2)⁻¹ = s 0 ^ 2 := by rw [hp_eq, one_div]
      rw [← Real.sqrt_inv, h1, Real.sqrt_sq hs0.le]
    rw [← Complex.ofReal_inv, hrt]; exact htop_eq
  obtain ⟨hK_cond, hK_tr, _⟩ := aligned_identities hW hg_nn hV1 hW_top htr
  rw [hX_eq] at hK_cond hK_tr
  let s' : T → ℝ := fun i => s i / s 0
  have hs'0 : s' 0 = 1 := div_self hs0.ne'
  have hs'2_nn : 0 ≤ s' 2 := div_nonneg (hs_nn 2) hs0.le
  have hs'21 : s' 2 ≤ s' 1 := div_le_div_of_nonneg_right hs21 hs0.le
  have hs'11 : s' 1 ≤ 1 := (div_le_one hs0).mpr hs10
  have hsch_eq : schmidtVec s' = ((s 0)⁻¹ : ℂ) • schmidtVec s := by
    ext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp [schmidtVec, s', div_eq_inv_mul]
    · simp [schmidtVec, hab]
  have hK_at : ConditionalAt s' K := by
    refine ⟨hK_cond.1, ?_, ?_⟩
    · rw [hsch_eq, mulVec_smul, ← htop_eq, mulVec_smul, hK_cond.2.1, smul_zero, smul_zero]
    · intro u v horth
      apply hK_cond.2.2 u v
      have h1 : ((s 0)⁻¹ : ℂ) * ((s 0 : ℂ) * (star (ket u v) ⬝ᵥ topVec g V)) = 0 := by
        rw [← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, htop_eq, ← dotProduct_smul, ← hsch_eq]
        exact horth
      have hs0c : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hs0c, one_mul] at h1
      exact h1
  have hsum_s' : s' 1 ^ 2 + s' 2 ^ 2 = g ^ 2 := by
    have hs12 : s 1 ^ 2 + s 2 ^ 2 = 1 - s 0 ^ 2 := by
      rw [Fin.sum_univ_three] at hs_unit; linarith
    dsimp only [s']; rw [hg2, div_pow, div_pow, ← add_div, hs12]
  have hg2_lo : (0.51 : ℝ) ≤ s' 1 ^ 2 + s' 2 ^ 2 := by
    rw [hsum_s']; nlinarith [hg_lo]
  have hcert := Qutrit.BernsteinBridge.lem_norm_cert s' K hs'0 hs'2_nn hs'21 hs'11 hK_at
  rw [hK_tr] at hcert
  by_cases h71 : (0.71 : ℝ) ≤ s' 1 ^ 2 + s' 2 ^ 2
  · have h368 := hcert.1 h71
    nlinarith [sq_nonneg ε]
  · exact hcert.2 hg2_lo (le_of_not_ge h71)

#print axioms isoMat_unitary
#print axioms K_frobSq_eq
#print axioms aligned_identities
#print axioms mkExtHyp
#print axioms lem_extensions_tilt_150
#print axioms lem_extensions_tilt_210
#print axioms lem_elementary_493_aligned
#print axioms lem_norm_cert_aligned

end Qutrit.ConditionalMatrixBridge
