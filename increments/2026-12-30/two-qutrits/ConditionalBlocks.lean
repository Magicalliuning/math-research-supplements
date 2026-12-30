import RowBounds
import TwoPhaseBlock
import SixForms

/-! Formalization of `a22886/low-dim-ASEP-APPT` Section 5:
- `lem_physical` (`lem:physical`, `eq:physical`): block bounds at a top eigenvector `X` of a
  block-positive Hermitian operator `W` with `W X = X`, `tr W = 1 + e`.
- `lem_blocks` (`lem:blocks`, `eq:blocks`): conditional block bounds (`2 g h ≤ τ`,
  `‖J'‖_F^2 ≤ b (τ + 2 g h)`, `‖S‖_F^2 ≤ τ^2 - z (1 + g^2) s - g^2 (2 + g^2) s^2`)
  for any conditional form `K` at `X = (e_{00} + g V) / √(1 + g^2)`.
- `lem_elementary` (`lem:elementary`, `eq:elementary`): elementary purity upper bounds
  `tr K^2 ≤ max {3, A_*, B_*, L_*}`, `4.93` on `g ∈ [0.42, 0.715]`, and conditional
  interface `NormCertHyp` for `g ≥ 0.715`. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real Kronecker ComplexConjugate BigOperators
namespace Qutrit.ConditionalBlocks
open Qutrit Qutrit.Wick Qutrit.Fourth Qutrit.Six Qutrit.RowBounds Qutrit.Three Qutrit.U711

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev Vec2 := Fin 2 → ℂ
abbrev Vec4 := Fin 2 × Fin 2 → ℂ

private theorem frobSq_eq_sum_norm {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobSq A = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  rw [frobSq_eq_sum]
  simp_rw [Complex.normSq_eq_norm_sq]

private theorem dot_star_symm {ι : Type} [Fintype ι] {a b : ι → ℂ} (h : star a ⬝ᵥ b = 0) :
    star b ⬝ᵥ a = 0 := by
  have hs := congrArg star h
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem ket_single (i j : T) :
    ket (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = Pi.single (i, j) 1 := by
  ext ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ket, ha, hb]

private theorem star_dot_herm_mulVec {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (x y : ι → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec, hA.eq]

/-! ### 1. `2 × 2` Block-positivity via `RowBounds.decomposable_two_three` -/

def ket22 (u v : Vec2) : Vec4 := fun p => u p.1 * v p.2

def BlockPos22 (M : Mat4) : Prop :=
  M.IsHermitian ∧ ∀ u v : Vec2, 0 ≤ (star (ket22 u v) ⬝ᵥ (M *ᵥ ket22 u v)).re

def pt1_22 (B : Mat4) : Mat4 := Matrix.of fun p q => B (q.1, p.2) (p.1, q.2)

private def embed22 (M : Mat4) : Two :=
  Matrix.of fun p q =>
    if h1 : p.2.val < 2 then
      if h2 : q.2.val < 2 then M (p.1, ⟨p.2.val, h1⟩) (q.1, ⟨q.2.val, h2⟩) else 0
    else 0

private def restrict22 (M : Two) : Mat4 :=
  Matrix.of fun p q => M (p.1, p.2.castSucc) (q.1, q.2.castSucc)

private theorem restrict22_psd {A : Two} (hA : A.PosSemidef) :
    (restrict22 A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext ⟨i, j⟩ ⟨k, l⟩
    simpa [restrict22, conjTranspose_apply] using hA.1.apply (i, j.castSucc) (k, l.castSucc)
  · intro x
    let y : Fin 2 × Fin 3 → ℂ := fun p => if h : p.2.val < 2 then x (p.1, ⟨p.2.val, h⟩) else 0
    have heq : star x ⬝ᵥ (restrict22 A *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
      simp only [dotProduct, mulVec, restrict22, of_apply, Pi.star_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two, y]
      simp [Fin.castSucc]
    rw [heq]
    exact hA.dotProduct_mulVec_nonneg y

theorem decomposable_two_two {M : Mat4} (hM : BlockPos22 M) :
    ∃ A B : Mat4, A.PosSemidef ∧ B.PosSemidef ∧ M = A + pt1_22 B := by
  have hE : BlockPos23 (embed22 M) := by
    refine ⟨?_, ?_⟩
    · ext ⟨i, j⟩ ⟨k, l⟩
      simp only [conjTranspose_apply, embed22, of_apply]
      split_ifs with h1 h2
      · simpa [conjTranspose_apply] using hM.1.apply (i, ⟨j.val, h2⟩) (k, ⟨l.val, h1⟩)
      · simp
      · simp
      · simp
    · intro x y
      let y2 : Vec2 := fun j => y j.castSucc
      have heq : (star (fun p : Fin 2 × Fin 3 => x p.1 * y p.2) ⬝ᵥ
          (embed22 M *ᵥ fun p => x p.1 * y p.2)).re =
          (star (ket22 x y2) ⬝ᵥ (M *ᵥ ket22 x y2)).re := by
        congr 1
        simp only [dotProduct, mulVec, embed22, of_apply, ket22, y2, Pi.star_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
        simp [Fin.castSucc]
      change 0 ≤ (star (fun p : Fin 2 × Fin 3 => x p.1 * y p.2) ⬝ᵥ
        (embed22 M *ᵥ fun p => x p.1 * y p.2)).re
      rw [heq]
      exact hM.2 x y2
  obtain ⟨A3, B3, hA3, hB3, hEq⟩ := decomposable_two_three hE
  refine ⟨restrict22 A3, restrict22 B3, restrict22_psd hA3, restrict22_psd hB3, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  have h := congrFun (congrFun hEq (i, j.castSucc)) (k, l.castSucc)
  have hj : j.castSucc.val < 2 := j.isLt
  have hl : l.castSucc.val < 2 := l.isLt
  have hrev : rev B3 (i, j.castSucc) (k, l.castSucc) = B3 (k, j.castSucc) (i, l.castSucc) := rfl
  simp only [embed22, of_apply, hj, hl, ↓reduceDIte, Matrix.add_apply, hrev] at h
  simpa [restrict22, pt1_22] using h

private theorem psd_entry_sq_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (p q : ι) :
    ‖P p q‖ ^ 2 ≤ (P p p).re * (P q q).re := by
  have hdiag (r : ι) : 0 ≤ (P r r).re := by
    have h := (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg (Pi.single r 1))).1
    simpa [dotProduct, mulVec, Pi.single_apply] using h
  have hqp : P q p = star (P p q) := by
    have := hP.1.apply q p; simpa [conjTranspose_apply] using this.symm
  by_cases hp0 : ‖P p q‖ = 0
  · rw [hp0]; simpa using mul_nonneg (hdiag p) (hdiag q)
  · let ω : ℂ := star (P p q) / (‖P p q‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      simp [ω, Complex.norm_real, div_self hp0]
    have hω_mul : (ω * P p q).re = ‖P p q‖ := by
      have h1 : star (P p q) * P p q = ((‖P p q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h2 : ω * P p q = (‖P p q‖ : ℂ) := by
        dsimp only [ω]
        rw [div_mul_eq_mul_div, h1, sq, Complex.ofReal_mul,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp0)]
      rw [h2, Complex.ofReal_re]
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * (P p p).re - 2 * t * ‖P p q‖ + (P q q).re := by
      let v : ι → ℂ := (t : ℂ) • Pi.single p 1 - ω • Pi.single q 1
      have hv := (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg v)).1
      by_cases hpq : p = q
      · subst hpq
        have hre : (P p p).im = 0 := by
          have := congrArg Complex.im (hP.1.apply p p)
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        have hnorm_eq : ‖P p p‖ = (P p p).re := by
          rw [Complex.norm_eq_sqrt_sq_add_sq, hre]; simp [Real.sqrt_sq (hdiag p)]
        rw [hnorm_eq]; nlinarith [sq_nonneg (t - 1), hdiag p]
      · have hexp : (star v ⬝ᵥ (P *ᵥ v)).re =
            t ^ 2 * (P p p).re - 2 * t * ‖P p q‖ + (P q q).re := by
          have hdot_single (a b : ι) : star (Pi.single a (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single b 1) = P a b := by
            simp [dotProduct, mulVec, Pi.single_apply]
          have hdot : star v ⬝ᵥ (P *ᵥ v) =
              ((t : ℂ) ^ 2) * P p p - (t : ℂ) * (ω * P p q + star ω * P q p) +
              (star ω * ω) * P q q := by
            dsimp only [v]
            rw [mulVec_sub, mulVec_smul, mulVec_smul, star_sub, star_smul, star_smul,
              sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
              smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
              dotProduct_smul, hdot_single, hdot_single, hdot_single, hdot_single]
            simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
            ring
          have hω2 : star ω * ω = 1 := by
            rw [Complex.star_def, Complex.conj_mul', hω_norm]; norm_num
          have hcross : (ω * P p q + star ω * P q p).re = 2 * ‖P p q‖ := by
            rw [hqp, ← star_mul', Complex.add_re, Complex.star_def, Complex.conj_re, hω_mul]; ring
          rw [hdot, hω2, one_mul, Complex.add_re, Complex.sub_re,
            show ((t : ℂ) ^ 2 * P p p).re = t ^ 2 * (P p p).re by
              rw [← Complex.ofReal_pow, Complex.re_ofReal_mul],
            Complex.re_ofReal_mul, hcross]
          ring
        linarith only [hv, hexp]
    by_cases ha : (P p p).re = 0
    · have hp_pos : 0 < ‖P p q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
      have h1 := hquad (((P q q).re + 1) / (2 * ‖P p q‖))
      rw [ha] at h1 ⊢
      have h2 : 2 * (((P q q).re + 1) / (2 * ‖P p q‖)) * ‖P p q‖ = (P q q).re + 1 := by
        field_simp [hp_pos.ne']
      simp only [mul_zero, zero_sub, zero_mul] at h1 ⊢
      linarith only [h1, h2]
    · have ha_pos : 0 < (P p p).re := lt_of_le_of_ne (hdiag p) (Ne.symm ha)
      have h1 := hquad (‖P p q‖ / (P p p).re)
      have h2 : (P p p).re * ((‖P p q‖ / (P p p).re) ^ 2 * (P p p).re -
          2 * (‖P p q‖ / (P p p).re) * ‖P p q‖ + (P q q).re) =
          (P p p).re * (P q q).re - ‖P p q‖ ^ 2 := by
        field_simp [ha_pos.ne']; ring
      nlinarith only [h1, h2, ha_pos]

private theorem psd_frobSq_le_trace_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    frobSq P ≤ (P.trace.re) ^ 2 := by
  rw [frobSq_eq_sum_norm]
  calc ∑ p : ι, ∑ q : ι, ‖P p q‖ ^ 2
      ≤ ∑ p : ι, ∑ q : ι, (P p p).re * (P q q).re :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => psd_entry_sq_le hP p q
    _ = (∑ p : ι, (P p p).re) * (∑ q : ι, (P q q).re) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
    _ = (P.trace.re) ^ 2 := by simp [Matrix.trace, Complex.re_sum, sq]

private theorem frobSq_pt1_22 (B : Mat4) : frobSq (pt1_22 B) = frobSq B := by
  rw [frobSq_eq_sum_norm, frobSq_eq_sum_norm]
  simp only [Fintype.sum_prod_type, pt1_22, of_apply, Fin.sum_univ_two]; ring

private theorem trace_pt1_22 (B : Mat4) : (pt1_22 B).trace = B.trace := by
  simp [Matrix.trace, diag_apply, Fintype.sum_prod_type, pt1_22]

private theorem sqrt_sum_sq_add_le {ι : Type} [Fintype ι] (f g : ι → ℂ) :
    Real.sqrt (∑ i : ι, ‖f i + g i‖ ^ 2) ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
  have hf : 0 ≤ ∑ i : ι, ‖f i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg : 0 ≤ ∑ i : ι, ‖g i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (∑ i : ι, ‖f i‖ * ‖g i‖) ^ 2 ≤ (∑ i : ι, ‖f i‖ ^ 2) * (∑ i : ι, ‖g i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hcs_rt : ∑ i : ι, ‖f i‖ * ‖g i‖ ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
    rw [← Real.sqrt_mul hf]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum : ∑ i : ι, ‖f i + g i‖ ^ 2 ≤
      (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2 := by
    calc ∑ i : ι, ‖f i + g i‖ ^ 2
        ≤ ∑ i : ι, (‖f i‖ + ‖g i‖) ^ 2 := Finset.sum_le_sum fun i _ => by
          have h := norm_add_le (f i) (g i)
          nlinarith [norm_nonneg (f i + g i), norm_nonneg (f i), norm_nonneg (g i)]
      _ = (∑ i : ι, ‖f i‖ ^ 2) + 2 * (∑ i : ι, ‖f i‖ * ‖g i‖) + (∑ i : ι, ‖g i‖ ^ 2) := by
          simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      _ ≤ (∑ i : ι, ‖f i‖ ^ 2) +
          2 * (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) +
          (∑ i : ι, ‖g i‖ ^ 2) := by linarith
      _ = (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

theorem blockPos22_trace_nonneg {M : Mat4} (hM : BlockPos22 M) : 0 ≤ M.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun ⟨i, j⟩ _ => ?_
  have h := hM.2 (Pi.single i 1) (Pi.single j 1)
  fin_cases i <;> fin_cases j <;>
    simpa [ket22, dotProduct, mulVec, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two] using h

theorem blockPos22_purity_le {M : Mat4} (hM : BlockPos22 M) :
    frobSq M ≤ (M.trace.re) ^ 2 := by
  obtain ⟨A, B, hA, hB, rfl⟩ := decomposable_two_two hM
  have htrA : 0 ≤ A.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun p _ => by
      have h := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (Pi.single p 1))).1
      simpa [dotProduct, mulVec, Pi.single_apply] using h
  have htrB : 0 ≤ B.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun p _ => by
      have h := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (Pi.single p 1))).1
      simpa [dotProduct, mulVec, Pi.single_apply] using h
  have htri : Real.sqrt (frobSq (A + pt1_22 B)) ≤
      Real.sqrt (frobSq A) + Real.sqrt (frobSq (pt1_22 B)) := by
    simp only [frobSq_eq_sum_norm, Matrix.add_apply, ← Fintype.sum_prod_type']
    exact sqrt_sum_sq_add_le (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => A p.1 p.2)
      (fun p => pt1_22 B p.1 p.2)
  have h1 : Real.sqrt (frobSq A) ≤ A.trace.re :=
    Real.sqrt_le_iff.mpr ⟨htrA, psd_frobSq_le_trace_sq hA⟩
  have h2 : Real.sqrt (frobSq (pt1_22 B)) ≤ B.trace.re := by
    rw [frobSq_pt1_22]
    exact Real.sqrt_le_iff.mpr ⟨htrB, psd_frobSq_le_trace_sq hB⟩
  have htr : (A + pt1_22 B).trace.re = A.trace.re + B.trace.re := by
    rw [trace_add, trace_pt1_22, Complex.add_re]
  rw [htr]
  have hrt : Real.sqrt (frobSq (A + pt1_22 B)) ≤ A.trace.re + B.trace.re := by linarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hrt
  rwa [Real.mul_self_sqrt (frobSq_nonneg _), ← sq] at hsq

theorem blockPos22_offdiag_frobSq {M : Mat4} (hM : BlockPos22 M) :
    ∑ j : Fin 2, ∑ k : Fin 2, ‖M (0, j) (1, k)‖ ^ 2 ≤
      (∑ j : Fin 2, (M (0, j) (0, j)).re) * (∑ k : Fin 2, (M (1, k) (1, k)).re) := by
  obtain ⟨A, B, hA, hB, rfl⟩ := decomposable_two_two hM
  let a0 := ∑ j : Fin 2, (A (0, j) (0, j)).re
  let a1 := ∑ k : Fin 2, (A (1, k) (1, k)).re
  let b0 := ∑ j : Fin 2, (B (0, j) (0, j)).re
  let b1 := ∑ k : Fin 2, (B (1, k) (1, k)).re
  have hdiagA (p : Fin 2 × Fin 2) : 0 ≤ (A p p).re := by
    have h := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (Pi.single p 1))).1
    simpa [dotProduct, mulVec, Pi.single_apply] using h
  have hdiagB (p : Fin 2 × Fin 2) : 0 ≤ (B p p).re := by
    have h := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (Pi.single p 1))).1
    simpa [dotProduct, mulVec, Pi.single_apply] using h
  have ha0 : 0 ≤ a0 := Finset.sum_nonneg fun _ _ => hdiagA _
  have ha1 : 0 ≤ a1 := Finset.sum_nonneg fun _ _ => hdiagA _
  have hb0 : 0 ≤ b0 := Finset.sum_nonneg fun _ _ => hdiagB _
  have hb1 : 0 ≤ b1 := Finset.sum_nonneg fun _ _ => hdiagB _
  have hA_off : ∑ j : Fin 2, ∑ k : Fin 2, ‖A (0, j) (1, k)‖ ^ 2 ≤ a0 * a1 := by
    calc ∑ j : Fin 2, ∑ k : Fin 2, ‖A (0, j) (1, k)‖ ^ 2
        ≤ ∑ j : Fin 2, ∑ k : Fin 2, (A (0, j) (0, j)).re * (A (1, k) (1, k)).re :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => psd_entry_sq_le hA (0, j) (1, k)
      _ = a0 * a1 := by
          dsimp only [a0, a1]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
  have hB_off : ∑ j : Fin 2, ∑ k : Fin 2, ‖(pt1_22 B) (0, j) (1, k)‖ ^ 2 ≤ b0 * b1 := by
    calc ∑ j : Fin 2, ∑ k : Fin 2, ‖B (1, j) (0, k)‖ ^ 2
        ≤ ∑ j : Fin 2, ∑ k : Fin 2, (B (1, j) (1, j)).re * (B (0, k) (0, k)).re :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => psd_entry_sq_le hB (1, j) (0, k)
      _ = b1 * b0 := by
          dsimp only [b0, b1]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      _ = b0 * b1 := mul_comm _ _
  have htri : Real.sqrt (∑ j : Fin 2, ∑ k : Fin 2, ‖(A + pt1_22 B) (0, j) (1, k)‖ ^ 2) ≤
      Real.sqrt (∑ j : Fin 2, ∑ k : Fin 2, ‖A (0, j) (1, k)‖ ^ 2) +
      Real.sqrt (∑ j : Fin 2, ∑ k : Fin 2, ‖(pt1_22 B) (0, j) (1, k)‖ ^ 2) := by
    simp only [Matrix.add_apply, ← Fintype.sum_prod_type']
    exact sqrt_sum_sq_add_le (fun p : Fin 2 × Fin 2 => A (0, p.1) (1, p.2))
      (fun p => pt1_22 B (0, p.1) (1, p.2))
  have hrt : Real.sqrt (∑ j : Fin 2, ∑ k : Fin 2, ‖(A + pt1_22 B) (0, j) (1, k)‖ ^ 2) ≤
      Real.sqrt (a0 * a1) + Real.sqrt (b0 * b1) := by
    linarith [htri, Real.sqrt_le_sqrt hA_off, Real.sqrt_le_sqrt hB_off]
  have hcs : (Real.sqrt (a0 * a1) + Real.sqrt (b0 * b1)) ^ 2 ≤ (a0 + b0) * (a1 + b1) := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg ha0 ha1), Real.sq_sqrt (mul_nonneg hb0 hb1)]
    have h2 : 2 * (Real.sqrt (a0 * a1) * Real.sqrt (b0 * b1)) ≤ a0 * b1 + b0 * a1 := by
      have hsq : (Real.sqrt (a0 * b1) - Real.sqrt (b0 * a1)) ^ 2 ≥ 0 := sq_nonneg _
      have heq : Real.sqrt (a0 * a1) * Real.sqrt (b0 * b1) =
          Real.sqrt (a0 * b1) * Real.sqrt (b0 * a1) := by
        rw [← Real.sqrt_mul (mul_nonneg ha0 ha1), ← Real.sqrt_mul (mul_nonneg ha0 hb1)]
        congr 1; ring
      rw [heq]
      nlinarith [hsq, Real.sq_sqrt (mul_nonneg ha0 hb1), Real.sq_sqrt (mul_nonneg hb0 ha1)]
    linarith
  have hsum_nn : 0 ≤ ∑ j : Fin 2, ∑ k : Fin 2, ‖(A + pt1_22 B) (0, j) (1, k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : ∑ j : Fin 2, ∑ k : Fin 2, ‖(A + pt1_22 B) (0, j) (1, k)‖ ^ 2 ≤
      (a0 + b0) * (a1 + b1) := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hrt
    rw [Real.mul_self_sqrt hsum_nn, ← sq] at h1
    exact h1.trans hcs
  have h0_eq : ∑ j : Fin 2, ((A + pt1_22 B) (0, j) (0, j)).re = a0 + b0 := by
    simp [a0, b0, pt1_22, Finset.sum_add_distrib]
  have h1_eq : ∑ k : Fin 2, ((A + pt1_22 B) (1, k) (1, k)).re = a1 + b1 := by
    simp [a1, b1, pt1_22, Finset.sum_add_distrib]
  rwa [h0_eq, h1_eq]

theorem blockPos22_pair_kron_nonneg {E : Mat4} (hE : BlockPos22 E)
    {B A : Mat2} (hB : B.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (E * (B ⊗ₖ A)).trace.re := by
  let eB := hB.1.eigenvalues
  let UB : Mat2 := hB.1.eigenvectorUnitary
  let eA := hA.1.eigenvalues
  let UA : Mat2 := hA.1.eigenvectorUnitary
  have hB_eq : B = ∑ i : Fin 2, (eB i : ℂ) • vecMulVec (UB.col i) (star (UB.col i)) := by
    have hspec := hB.1.spectral_theorem
    ext p q
    have h := congrFun (congrFun hspec p) q
    simpa [eB, UB, Matrix.mul_apply, Unitary.conjStarAlgAut_apply, diagonal_apply,
      conjTranspose_apply, Matrix.sum_apply, vecMulVec_apply, col_apply, mul_comm,
      mul_left_comm, mul_assoc] using h
  have hA_eq : A = ∑ j : Fin 2, (eA j : ℂ) • vecMulVec (UA.col j) (star (UA.col j)) := by
    have hspec := hA.1.spectral_theorem
    ext p q
    have h := congrFun (congrFun hspec p) q
    simpa [eA, UA, Matrix.mul_apply, Unitary.conjStarAlgAut_apply, diagonal_apply,
      conjTranspose_apply, Matrix.sum_apply, vecMulVec_apply, col_apply, mul_comm,
      mul_left_comm, mul_assoc] using h
  have hBA : B ⊗ₖ A = ∑ i : Fin 2, ∑ j : Fin 2,
      ((eB i * eA j : ℝ) : ℂ) • vecMulVec (ket22 (UB.col i) (UA.col j))
        (star (ket22 (UB.col i) (UA.col j))) := by
    rw [hB_eq, hA_eq]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      ket22, Pi.star_apply, smul_eq_mul, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hBA, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have htr_v : (E * vecMulVec (ket22 (UB.col i) (UA.col j))
      (star (ket22 (UB.col i) (UA.col j)))).trace =
      star (ket22 (UB.col i) (UA.col j)) ⬝ᵥ (E *ᵥ ket22 (UB.col i) (UA.col j)) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [htr_v]
  exact mul_nonneg (mul_nonneg (hB.eigenvalues_nonneg i) (hA.eigenvalues_nonneg j))
    (hE.2 (UB.col i) (UA.col j))

/-! ### 2. Simultaneous `2 × 2` Hermitian Equalizer (`balance2`) via Bloch Sphere Cross Product -/

private def rcross (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private theorem exists_unit_orth_two_r3 (x y : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℝ,
      n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 ∧
      n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = 0 ∧
      n 0 * y 0 + n 1 * y 1 + n 2 * y 2 = 0 := by
  let c := rcross x y
  by_cases hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 > 0
  · let r := Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hc
    refine ⟨fun i => c i / r, ?_, ?_, ?_⟩
    · have hsq : r ^ 2 = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := Real.sq_sqrt hc.le
      field_simp [hr_pos.ne']; linarith
    · field_simp [hr_pos.ne']; simp [c, rcross]; ring
    · field_simp [hr_pos.ne']; simp [c, rcross]; ring
  · have hc0 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      have h1 : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ 0 := not_lt.mp hc
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    -- `c = x × y = 0`, so `x` and `y` are linearly dependent; find a unit vector orthogonal to both!
    have hxy_orth (n : Fin 3 → ℝ) (hx : n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = 0)
        (hxne : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 > 0) :
        n 0 * y 0 + n 1 * y 1 + n 2 * y 2 = 0 := by
      have h01 : x 0 * y 1 = x 1 * y 0 := by linarith [hc0.2.2, show c 2 = x 0 * y 1 - x 1 * y 0 from rfl]
      have h02 : x 0 * y 2 = x 2 * y 0 := by linarith [hc0.2.1, show c 1 = x 2 * y 0 - x 0 * y 2 from rfl]
      have h12 : x 1 * y 2 = x 2 * y 1 := by linarith [hc0.1, show c 0 = x 1 * y 2 - x 2 * y 1 from rfl]
      have hmul : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (n 0 * y 0 + n 1 * y 1 + n 2 * y 2) = 0 := by
        linear_combination (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * hx -
          (n 0 * x 1 - n 1 * x 0) * h01 - (n 0 * x 2 - n 2 * x 0) * h02 -
          (n 1 * x 2 - n 2 * x 1) * h12
      exact (mul_eq_zero.mp hmul).resolve_left hxne.ne'
    have exists_orth_one (z : Fin 3 → ℝ) :
        ∃ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 ∧ n 0 * z 0 + n 1 * z 1 + n 2 * z 2 = 0 := by
      by_cases h01 : z 0 ^ 2 + z 1 ^ 2 > 0
      · let r := Real.sqrt (z 0 ^ 2 + z 1 ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr h01
        refine ⟨![-z 1 / r, z 0 / r, 0], ?_, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hsq : r ^ 2 = z 0 ^ 2 + z 1 ^ 2 := Real.sq_sqrt h01.le
          field_simp [hr_pos.ne']; linarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hr_pos.ne']; ring
      · have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
        refine ⟨![1, 0, 0], by change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1; norm_num,
          by change (1 : ℝ) * z 0 + 0 * z 1 + 0 * z 2 = 0; simp [hz0]⟩
    by_cases hxne : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 > 0
    · obtain ⟨n, hn1, hnx⟩ := exists_orth_one x
      exact ⟨n, hn1, hnx, hxy_orth n hnx hxne⟩
    · have hx0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
        have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 0 := not_lt.mp hxne
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      obtain ⟨n, hn1, hny⟩ := exists_orth_one y
      exact ⟨n, hn1, by simp [hx0.1, hx0.2.1, hx0.2.2], hny⟩

theorem exists_unit_balance2 (M₁ M₂ : Mat2) (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian) :
    ∃ v₀ v₁ : Vec2,
      star v₀ ⬝ᵥ v₀ = 1 ∧ star v₁ ⬝ᵥ v₁ = 1 ∧ star v₀ ⬝ᵥ v₁ = 0 ∧
      (star v₀ ⬝ᵥ (M₁ *ᵥ v₀)).re = M₁.trace.re / 2 ∧
      (star v₁ ⬝ᵥ (M₁ *ᵥ v₁)).re = M₁.trace.re / 2 ∧
      (star v₀ ⬝ᵥ (M₂ *ᵥ v₀)).re = M₂.trace.re / 2 ∧
      (star v₁ ⬝ᵥ (M₂ *ᵥ v₁)).re = M₂.trace.re / 2 := by
  let x : Fin 3 → ℝ := ![(M₁ 0 1).re, -(M₁ 0 1).im, ((M₁ 0 0).re - (M₁ 1 1).re) / 2]
  let y : Fin 3 → ℝ := ![(M₂ 0 1).re, -(M₂ 0 1).im, ((M₂ 0 0).re - (M₂ 1 1).re) / 2]
  obtain ⟨n, hn1, hnx, hny⟩ := exists_unit_orth_two_r3 x y
  -- Lift `n ∈ S²` to a unit vector `v₀ ∈ ℂ²` with Bloch vector `n`!
  have hv0_ex : ∃ v₀ : Vec2, star v₀ ⬝ᵥ v₀ = 1 ∧
      2 * (star (v₀ 0) * v₀ 1).re = n 0 ∧
      2 * (star (v₀ 0) * v₀ 1).im = n 1 ∧
      ‖v₀ 0‖ ^ 2 - ‖v₀ 1‖ ^ 2 = n 2 := by
    by_cases hbot : n 2 = -1
    · have hn01 : n 0 = 0 ∧ n 1 = 0 := by
        have h : n 0 ^ 2 + n 1 ^ 2 = 0 := by rw [hbot] at hn1; linarith
        exact ⟨by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)],
               by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]⟩
      refine ⟨![0, 1], by simp [dotProduct, Fin.sum_univ_two],
        by simp [hn01.1], by simp [hn01.2], by simp [hbot]⟩
    · have hp_pos : 0 < 1 + n 2 := by
        have hge : -1 ≤ n 2 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
        exact lt_of_le_of_ne (by linarith) (by intro h; apply hbot; linarith)
      let a : ℝ := Real.sqrt ((1 + n 2) / 2)
      let d : ℝ := Real.sqrt (2 * (1 + n 2))
      have ha_sq : a ^ 2 = (1 + n 2) / 2 := Real.sq_sqrt (by positivity)
      have hd_sq : d ^ 2 = 2 * (1 + n 2) := Real.sq_sqrt (by positivity)
      have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
      have had : 2 * a / d = 1 := by
        have hpos : 0 < 2 * a / d := by positivity
        have hsq : (2 * a / d) ^ 2 = 1 := by
          rw [div_pow, mul_pow, ha_sq, hd_sq]; field_simp [hp_pos.ne']
        nlinarith [sq_nonneg (2 * a / d - 1)]
      let v₀ : Vec2 := ![(a : ℂ), ((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) / (d : ℂ)]
      have hnorm0 : ‖v₀ 0‖ ^ 2 = (1 + n 2) / 2 := by
        simp [v₀, Complex.norm_real, sq_abs, ha_sq]
      have hnorm1 : ‖v₀ 1‖ ^ 2 = (1 - n 2) / 2 := by
        have hnum : ‖(n 0 : ℂ) + (n 1 : ℂ) * Complex.I‖ ^ 2 = 1 - n 2 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          linarith only [hn1]
        simp only [v₀, Matrix.cons_val_one, Matrix.cons_val_zero, norm_div, div_pow, hnum,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, hd_sq]
        field_simp [hp_pos.ne']; ring
      have hunit : star v₀ ⬝ᵥ v₀ = 1 := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add]
        rw [hnorm0, hnorm1, show (1 + n 2) / 2 + (1 - n 2) / 2 = 1 by ring, Complex.ofReal_one]
      have hprod : star (v₀ 0) * v₀ 1 =
          (((n 0 / 2 : ℝ) : ℂ) + ((n 1 / 2 : ℝ) : ℂ) * Complex.I) := by
        simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
          Complex.conj_ofReal]
        have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
        have h2ad : (a : ℂ) / (d : ℂ) = (1 / 2 : ℂ) := by
          have : (2 : ℂ) * ((a : ℂ) / (d : ℂ)) = 1 := by
            have := congrArg (fun t : ℝ => (t : ℂ)) had
            simpa [mul_div_assoc] using this
          linear_combination (1 / 2 : ℂ) * this
        calc (a : ℂ) * (((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) / (d : ℂ))
            = ((a : ℂ) / (d : ℂ)) * ((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) := by ring
          _ = (1 / 2 : ℂ) * ((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) := by rw [h2ad]
          _ = ((n 0 / 2 : ℝ) : ℂ) + ((n 1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      refine ⟨v₀, hunit, ?_, ?_, ?_⟩
      · rw [hprod]; simp; ring
      · rw [hprod]; simp; ring
      · rw [hnorm0, hnorm1]; ring
  obtain ⟨v₀, hv0_unit, hb0, hb1, hb2⟩ := hv0_ex
  let v₁ : Vec2 := ![-star (v₀ 1), star (v₀ 0)]
  have hv1_unit : star v₁ ⬝ᵥ v₁ = 1 := by
    have h := hv0_unit
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, v₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star, neg_mul, mul_neg, neg_neg] at h ⊢
    linear_combination h
  have hv01 : star v₀ ⬝ᵥ v₁ = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, v₁, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have heval (M : Mat2) (hM : M.IsHermitian)
      (horth : n 0 * (M 0 1).re + n 1 * (-(M 0 1).im) + n 2 * (((M 0 0).re - (M 1 1).re) / 2) = 0) :
      (star v₀ ⬝ᵥ (M *ᵥ v₀)).re = M.trace.re / 2 ∧
      (star v₁ ⬝ᵥ (M *ᵥ v₁)).re = M.trace.re / 2 := by
    have h10 : M 1 0 = star (M 0 1) := by
      have := hM.apply 1 0; simpa [conjTranspose_apply] using this.symm
    have h00_im : (M 0 0).im = 0 := by
      have := congrArg Complex.im (hM.apply 0 0)
      simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have h11_im : (M 1 1).im = 0 := by
      have := congrArg Complex.im (hM.apply 1 1)
      simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have hsum_norm : ‖v₀ 0‖ ^ 2 + ‖v₀ 1‖ ^ 2 = 1 := by
      have := congrArg Complex.re hv0_unit
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re,
        Complex.one_re] at this
      exact this
    have hv0_eq : (star v₀ ⬝ᵥ (M *ᵥ v₀)).re = M.trace.re / 2 := by
      have hdot : (star v₀ ⬝ᵥ (M *ᵥ v₀)).re =
          ‖v₀ 0‖ ^ 2 * (M 0 0).re + ‖v₀ 1‖ ^ 2 * (M 1 1).re +
          2 * (star (v₀ 0) * v₀ 1 * M 0 1).re := by
        have hcross : (star (v₀ 0) * (M 0 1 * v₀ 1) + star (v₀ 1) * (M 1 0 * v₀ 0)).re =
            2 * (star (v₀ 0) * v₀ 1 * M 0 1).re := by
          have hs : star (v₀ 1) * (M 1 0 * v₀ 0) = star (star (v₀ 0) * (M 0 1 * v₀ 1)) := by
            rw [h10, star_mul', star_mul', star_star]; ring
          rw [hs, Complex.add_re, Complex.star_def, Complex.conj_re]
          have : star (v₀ 0) * (M 0 1 * v₀ 1) = star (v₀ 0) * v₀ 1 * M 0 1 := by ring
          simp only [Complex.star_def] at this
          rw [this]; ring
        have hd0 : (star (v₀ 0) * (M 0 0 * v₀ 0)).re = ‖v₀ 0‖ ^ 2 * (M 0 0).re := by
          rw [show star (v₀ 0) * (M 0 0 * v₀ 0) = (star (v₀ 0) * v₀ 0) * M 0 0 by ring,
            Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        have hd1 : (star (v₀ 1) * (M 1 1 * v₀ 1)).re = ‖v₀ 1‖ ^ 2 * (M 1 1).re := by
          rw [show star (v₀ 1) * (M 1 1 * v₀ 1) = (star (v₀ 1) * v₀ 1) * M 1 1 by ring,
            Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        have hre : star v₀ ⬝ᵥ (M *ᵥ v₀) =
            star (v₀ 0) * (M 0 0 * v₀ 0) + star (v₀ 1) * (M 1 1 * v₀ 1) +
            (star (v₀ 0) * (M 0 1 * v₀ 1) + star (v₀ 1) * (M 1 0 * v₀ 0)) := by
          simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply]; ring
        rw [hre, Complex.add_re, Complex.add_re, hd0, hd1, hcross]
      rw [hdot, Complex.mul_re]
      have htr : M.trace.re = (M 0 0).re + (M 1 1).re := by
        simp [Matrix.trace, Fin.sum_univ_two]
      rw [htr]
      linear_combination horth +
        (M 0 1).re * hb0 - (M 0 1).im * hb1 +
        (((M 0 0).re - (M 1 1).re) / 2) * hb2 +
        (((M 0 0).re + (M 1 1).re) / 2) * hsum_norm
    have hsum_tr : (star v₀ ⬝ᵥ (M *ᵥ v₀)).re + (star v₁ ⬝ᵥ (M *ᵥ v₁)).re = M.trace.re := by
      let U : Mat2 := Matrix.of fun i j => if j = 0 then v₀ i else v₁ i
      have hU1 : Uᴴ * U = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, one_apply,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq]
        · simpa [dotProduct, Pi.star_apply] using hv0_unit
        · simpa [dotProduct, Pi.star_apply] using hv01
        · have h10' : star v₁ ⬝ᵥ v₀ = 0 := by
            have := congrArg star hv01
            simpa [dotProduct, star_mul', mul_comm] using this
          simpa [dotProduct, Pi.star_apply] using h10'
        · simpa [dotProduct, Pi.star_apply] using hv1_unit
      have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
      have htr : (Uᴴ * M * U).trace.re = M.trace.re := by
        rw [trace_mul_cycle, hU2, Matrix.one_mul]
      rw [← htr]
      simp only [Matrix.trace, diag_apply, Fin.sum_univ_two, Complex.add_re]
      congr 1
      · congr 1
        simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, dotProduct, mulVec,
          Pi.star_apply, Fin.sum_univ_two, ↓reduceIte]; ring
      · congr 1
        simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, dotProduct, mulVec,
          Pi.star_apply, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]; ring
    exact ⟨hv0_eq, by linarith⟩
  have ⟨h10, h11⟩ := heval M₁ h1 (by simpa [x] using hnx)
  have ⟨h20, h21⟩ := heval M₂ h2 (by simpa [y] using hny)
  exact ⟨v₀, v₁, hv0_unit, hv1_unit, hv01, h10, h11, h20, h21⟩

/-! ### 3. Block Extraction and `a22886` Lemma `lem:physical` (`eq:physical`) -/

def liftArmA (v : Vec2) : T × T → ℂ := fun p =>
  if p.1 = 0 then if h : 0 < p.2.val then v ⟨p.2.val - 1, by omega⟩ else 0 else 0

def liftArmB (u : Vec2) : T × T → ℂ := fun p =>
  if p.2 = 0 then if h : 0 < p.1.val then u ⟨p.1.val - 1, by omega⟩ else 0 else 0

def liftCorner (z : Vec4) : T × T → ℂ := fun p =>
  if h1 : 0 < p.1.val then
    if h2 : 0 < p.2.val then z (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩) else 0
  else 0

def liftVec2 (u : Vec2) : Wick.C := fun i =>
  if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ else 0

def blkA (W : Big) : Mat2 := Matrix.of fun j₁ j₂ => W (0, j₁.succ) (0, j₂.succ)
def blkB (W : Big) : Mat2 := Matrix.of fun i₁ i₂ => W (i₁.succ, 0) (i₂.succ, 0)
def blkH (W : Big) : Mat2 := Matrix.of fun i j => W (i.succ, 0) (0, j.succ)
def blkD (W : Big) : Vec4 := fun p => W (p.1.succ, p.2.succ) (0, 0)
def blkJA (W : Big) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun j p => W (0, j.succ) (p.1.succ, p.2.succ)
def blkJB (W : Big) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i p => W (i.succ, 0) (p.1.succ, p.2.succ)
def blkC (W : Big) : Mat4 :=
  Matrix.of fun p q => W (p.1.succ, p.2.succ) (q.1.succ, q.2.succ)

theorem blkA_psd {W : Big} (hW : BlockPositive W) : (blkA W).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext j₁ j₂; simpa [blkA, conjTranspose_apply] using hW.1.apply (0, j₁.succ) (0, j₂.succ)
  · intro v
    have hre := hW.2 (Pi.single 0 1) (liftVec2 v)
    have heq : star v ⬝ᵥ (blkA W *ᵥ v) =
        star (ket (Pi.single 0 1) (liftVec2 v)) ⬝ᵥ (W *ᵥ ket (Pi.single 0 1) (liftVec2 v)) := by
      simp only [dotProduct, mulVec, blkA, of_apply, ket, liftVec2, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
      simp [Fin.succ]
    rw [heq]
    exact Complex.nonneg_iff.mpr ⟨hre, (herm_eval_im_zero hW.1 _).symm⟩

theorem blkB_psd {W : Big} (hW : BlockPositive W) : (blkB W).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i₁ i₂; simpa [blkB, conjTranspose_apply] using hW.1.apply (i₁.succ, 0) (i₂.succ, 0)
  · intro u
    have hre := hW.2 (liftVec2 u) (Pi.single 0 1)
    have heq : star u ⬝ᵥ (blkB W *ᵥ u) =
        star (ket (liftVec2 u) (Pi.single 0 1)) ⬝ᵥ (W *ᵥ ket (liftVec2 u) (Pi.single 0 1)) := by
      simp only [dotProduct, mulVec, blkB, of_apply, ket, liftVec2, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
      simp [Fin.succ]
    rw [heq]
    exact Complex.nonneg_iff.mpr ⟨hre, (herm_eval_im_zero hW.1 _).symm⟩

theorem blkC_blockPos22 {W : Big} (hW : BlockPositive W) : BlockPos22 (blkC W) := by
  refine ⟨?_, ?_⟩
  · ext p q; simpa [blkC, conjTranspose_apply] using hW.1.apply (p.1.succ, p.2.succ) (q.1.succ, q.2.succ)
  · intro u v
    have hre := hW.2 (liftVec2 u) (liftVec2 v)
    have heq : star (ket22 u v) ⬝ᵥ (blkC W *ᵥ ket22 u v) =
        star (ket (liftVec2 u) (liftVec2 v)) ⬝ᵥ (W *ᵥ ket (liftVec2 u) (liftVec2 v)) := by
      simp only [dotProduct, mulVec, blkC, of_apply, ket, ket22, liftVec2, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Fin.succ]
    rw [heq]; exact hre

/-- Arm-to-corner Hilbert-Schmidt bound: `‖J_A‖_F^2 + ‖J_B‖_F^2 ≤ (tr A + tr B) * tr C`. -/
theorem blkJ_frobSq_le {W : Big} (hW : BlockPositive W) :
    (∑ j : Fin 2, ∑ p : Fin 2 × Fin 2, ‖blkJA W j p‖ ^ 2) +
    (∑ i : Fin 2, ∑ p : Fin 2 × Fin 2, ‖blkJB W i p‖ ^ 2) ≤
      ((blkA W).trace.re + (blkB W).trace.re) * (blkC W).trace.re := by
  -- For each `i ∈ Fin 2`, compress `W` to `span{e_0, e_{i.succ}} ⊗ span{e_1, e_2}` (`BlockPos22`)!
  have hJA_slice (i : Fin 2) :
      ∑ j : Fin 2, ∑ k : Fin 2, ‖blkJA W j (i, k)‖ ^ 2 ≤
        (blkA W).trace.re * ∑ k : Fin 2, (W (i.succ, k.succ) (i.succ, k.succ)).re := by
    let idx1 (a : Fin 2) : T := if a = 0 then 0 else i.succ
    let M : Mat4 := Matrix.of fun p q => W (idx1 p.1, p.2.succ) (idx1 q.1, q.2.succ)
    have hM : BlockPos22 M := by
      refine ⟨?_, ?_⟩
      · ext p q; simpa [M, conjTranspose_apply] using hW.1.apply (idx1 p.1, p.2.succ) (idx1 q.1, q.2.succ)
      · intro u v
        let u3 : Wick.C := u 0 • Pi.single 0 1 + u 1 • Pi.single i.succ 1
        have hre := hW.2 u3 (liftVec2 v)
        have heq : star (ket22 u v) ⬝ᵥ (M *ᵥ ket22 u v) =
            star (ket u3 (liftVec2 v)) ⬝ᵥ (W *ᵥ ket u3 (liftVec2 v)) := by
          fin_cases i <;>
            (simp only [dotProduct, mulVec, M, of_apply, idx1, ket, ket22, u3, liftVec2,
              Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two];
             simp [Fin.succ])
        rw [heq]; exact hre
    have hoff := blockPos22_offdiag_frobSq hM
    simpa [M, idx1, blkJA, blkA, Matrix.trace, Fin.sum_univ_two] using hoff
  have hJB_slice (j : Fin 2) :
      ∑ i : Fin 2, ∑ k : Fin 2, ‖blkJB W i (k, j)‖ ^ 2 ≤
        (blkB W).trace.re * ∑ k : Fin 2, (W (k.succ, j.succ) (k.succ, j.succ)).re := by
    let idx2 (a : Fin 2) : T := if a = 0 then 0 else j.succ
    let M : Mat4 := Matrix.of fun p q => W (p.2.succ, idx2 p.1) (q.2.succ, idx2 q.1)
    have hM : BlockPos22 M := by
      refine ⟨?_, ?_⟩
      · ext p q; simpa [M, conjTranspose_apply] using hW.1.apply (p.2.succ, idx2 p.1) (q.2.succ, idx2 q.1)
      · intro u v
        let v3 : Wick.C := u 0 • Pi.single 0 1 + u 1 • Pi.single j.succ 1
        have hre := hW.2 (liftVec2 v) v3
        have heq : star (ket22 u v) ⬝ᵥ (M *ᵥ ket22 u v) =
            star (ket (liftVec2 v) v3) ⬝ᵥ (W *ᵥ ket (liftVec2 v) v3) := by
          fin_cases j <;>
            (simp only [dotProduct, mulVec, M, of_apply, idx2, ket, ket22, v3, liftVec2,
              Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two];
             simp [Fin.succ]; ring)
        rw [heq]; exact hre
    have hoff := blockPos22_offdiag_frobSq hM
    simpa [M, idx2, blkJB, blkB, Matrix.trace, Fin.sum_univ_two] using hoff
  have hJA : ∑ j : Fin 2, ∑ p : Fin 2 × Fin 2, ‖blkJA W j p‖ ^ 2 ≤
      (blkA W).trace.re * (blkC W).trace.re := by
    have hsum := add_le_add (hJA_slice 0) (hJA_slice 1)
    have hlhs : (∑ j : Fin 2, ∑ k : Fin 2, ‖blkJA W j (0, k)‖ ^ 2) +
        (∑ j : Fin 2, ∑ k : Fin 2, ‖blkJA W j (1, k)‖ ^ 2) =
        ∑ j : Fin 2, ∑ p : Fin 2 × Fin 2, ‖blkJA W j p‖ ^ 2 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    have hrhs : (blkA W).trace.re * (∑ k : Fin 2, (W (1, k.succ) (1, k.succ)).re) +
        (blkA W).trace.re * (∑ k : Fin 2, (W (2, k.succ) (2, k.succ)).re) =
        (blkA W).trace.re * (blkC W).trace.re := by
      simp [blkC, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.succ]; ring
    have h0s : (0 : Fin 2).succ = 1 := rfl
    have h1s : (1 : Fin 2).succ = 2 := rfl
    rw [h0s, h1s] at hsum
    linarith only [hsum, hlhs, hrhs]
  have hJB : ∑ i : Fin 2, ∑ p : Fin 2 × Fin 2, ‖blkJB W i p‖ ^ 2 ≤
      (blkB W).trace.re * (blkC W).trace.re := by
    have hsum := add_le_add (hJB_slice 0) (hJB_slice 1)
    have hlhs : (∑ i : Fin 2, ∑ k : Fin 2, ‖blkJB W i (k, 0)‖ ^ 2) +
        (∑ i : Fin 2, ∑ k : Fin 2, ‖blkJB W i (k, 1)‖ ^ 2) =
        ∑ i : Fin 2, ∑ p : Fin 2 × Fin 2, ‖blkJB W i p‖ ^ 2 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    have hrhs : (blkB W).trace.re * (∑ k : Fin 2, (W (k.succ, 1) (k.succ, 1)).re) +
        (blkB W).trace.re * (∑ k : Fin 2, (W (k.succ, 2) (k.succ, 2)).re) =
        (blkB W).trace.re * (blkC W).trace.re := by
      simp [blkC, Matrix.trace, Fin.sum_univ_two, Fintype.sum_prod_type, Fin.succ]; ring
    have h0s : (0 : Fin 2).succ = 1 := rfl
    have h1s : (1 : Fin 2).succ = 2 := rfl
    rw [h0s, h1s] at hsum
    linarith only [hsum, hlhs, hrhs]
  linarith

/-- Second bound of `eq:physical`: `‖D‖ + ‖H‖_F ≤ √(a c) + √(tr A * tr B)` for any
block-positive Hermitian `W` (`a22886` `lem:physical`). -/
theorem blkD_add_blkH_le {W : Big} (hW : BlockPositive W) :
    Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) + Real.sqrt (frobSq (blkH W)) ≤
      Real.sqrt ((W (0, 0) (0, 0)).re * (blkC W).trace.re) +
      Real.sqrt ((blkA W).trace.re * (blkB W).trace.re) := by
  have hpos : PositiveOnProducts (pairing W) := by
    intro a b
    rw [← qenergy_eq_pairing]
    exact hW.2 a b
  -- Define `Dmat i j = W (i.succ, j.succ) (0, 0)` and balance `Hᴴ H` against `(Dmatᴴ Dmat)ᵀ`!
  let H : Mat2 := blkH W
  let Dmat : Mat2 := Matrix.of fun i j => blkD W (i, j)
  let M1 : Mat2 := Hᴴ * H
  let M2 : Mat2 := (Dmatᴴ * Dmat)ᵀ
  have hM1 : M1.IsHermitian := by
    ext i j; simp [M1, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hM2 : M2.IsHermitian := by
    ext i j; simp [M2, Matrix.mul_apply, transpose_apply, conjTranspose_apply, star_sum, star_mul', mul_comm]
  obtain ⟨v0, v1, hv0, hv1, hv01, h10, h11, h20, h21⟩ := exists_unit_balance2 M1 M2 hM1 hM2
  let v : Fin 2 → Vec2 := fun j => if j = 0 then v0 else v1
  have hv_unit (j : Fin 2) : star (v j) ⬝ᵥ v j = 1 := by fin_cases j <;> assumption
  have htrM1 : M1.trace.re = frobSq H := by
    rw [frobSq_eq_sum_norm]
    simp only [M1, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]
    ring
  have htrM2 : M2.trace.re = ∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2 := by
    simp only [M2, Matrix.trace, diag_apply, transpose_apply, Matrix.mul_apply, conjTranspose_apply,
      Dmat, of_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]
    ring
  -- For each `j`, equalize the two vectors `wH j = H *ᵥ (v j)` and `wD j = Dmat *ᵥ (star (v j))`!
  have hstep (j : Fin 2) :
      ∃ u0 u1 : Vec2,
        star u0 ⬝ᵥ u0 = 1 ∧ star u1 ⬝ᵥ u1 = 1 ∧ star u0 ⬝ᵥ u1 = 0 ∧
        ‖star u0 ⬝ᵥ (H *ᵥ v j)‖ ^ 2 = frobSq H / 4 ∧
        ‖star u1 ⬝ᵥ (H *ᵥ v j)‖ ^ 2 = frobSq H / 4 ∧
        ‖star u0 ⬝ᵥ (Dmat *ᵥ star (v j))‖ ^ 2 = (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) / 4 ∧
        ‖star u1 ⬝ᵥ (Dmat *ᵥ star (v j))‖ ^ 2 = (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) / 4 := by
    let wH : Vec2 := H *ᵥ v j
    let wD : Vec2 := Dmat *ᵥ star (v j)
    let N1 : Mat2 := vecMulVec wH (star wH)
    let N2 : Mat2 := vecMulVec wD (star wD)
    have hN1 : N1.IsHermitian := by
      ext a b; simp [N1, conjTranspose_apply, vecMulVec_apply, star_mul', mul_comm]
    have hN2 : N2.IsHermitian := by
      ext a b; simp [N2, conjTranspose_apply, vecMulVec_apply, star_mul', mul_comm]
    obtain ⟨u0, u1, hu0, hu1, hu01, hn10, hn11, hn20, hn21⟩ := exists_unit_balance2 N1 N2 hN1 hN2
    have hq_norm (w u : Vec2) : (star u ⬝ᵥ (vecMulVec w (star w) *ᵥ u)).re = ‖star u ⬝ᵥ w‖ ^ 2 := by
      have h1 : star u ⬝ᵥ (vecMulVec w (star w) *ᵥ u) = (star u ⬝ᵥ w) * star (star u ⬝ᵥ w) := by
        simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two,
          star_add, star_mul', star_star]; ring
      rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have htrN1 : N1.trace.re = frobSq H / 2 := by
      have h1 : N1.trace.re = (star (v j) ⬝ᵥ (M1 *ᵥ v j)).re := by
        congr 1
        simp only [N1, wH, M1, Matrix.trace, diag_apply, vecMulVec_apply, dotProduct, mulVec,
          Matrix.mul_apply, conjTranspose_apply, Pi.star_apply, Fin.sum_univ_two,
          star_add, star_mul']; ring
      rw [h1, ← htrM1]; fin_cases j <;> assumption
    have htrN2 : N2.trace.re = (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) / 2 := by
      have h1 : N2.trace.re = (star (v j) ⬝ᵥ (M2 *ᵥ v j)).re := by
        congr 1
        simp only [N2, wD, M2, Matrix.trace, diag_apply, vecMulVec_apply, dotProduct, mulVec,
          Matrix.mul_apply, transpose_apply, conjTranspose_apply, Pi.star_apply, Fin.sum_univ_two,
          star_add, star_mul', star_star]; ring
      rw [h1, ← htrM2]; fin_cases j <;> assumption
    refine ⟨u0, u1, hu0, hu1, hu01, ?_, ?_, ?_, ?_⟩
    · rw [← hq_norm]; linarith
    · rw [← hq_norm]; linarith
    · rw [← hq_norm]; linarith
    · rw [← hq_norm]; linarith
  choose u0 u1 hu0 hu1 hu01 hH0 hH1 hD0 hD1 using hstep
  let u : Fin 2 → Fin 2 → Vec2 := fun j k => if k = 0 then u0 j else u1 j
  -- Apply `two_phase_product_test` to each of the 4 orthonormal product vectors `u j k ⊗ v j`!
  let a := (W (0, 0) (0, 0)).re
  let A_val (j : Fin 2) : ℝ := (star (v j) ⬝ᵥ (blkA W *ᵥ v j)).re
  let B_val (j k : Fin 2) : ℝ := (star (u j k) ⬝ᵥ (blkB W *ᵥ u j k)).re
  let C_val (j k : Fin 2) : ℝ := (star (ket22 (u j k) (v j)) ⬝ᵥ (blkC W *ᵥ ket22 (u j k) (v j))).re
  have hpt (j k : Fin 2) :
      (Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) + Real.sqrt (frobSq H)) / 2 ≤
        Real.sqrt (a * C_val j k) + Real.sqrt (A_val j * B_val j k) := by
    have ht := two_phase_product_test hW.1 hpos (Pi.single 0 1) (Pi.single 0 1)
      (liftVec2 (u j k)) (liftVec2 (v j))
    have hq00 : qenergy W (productVec (Pi.single 0 1) (Pi.single 0 1)) = a := by
      simp [qenergy, Three.qform, productVec, dotProduct, mulVec, Fintype.sum_prod_type,
        Fin.sum_univ_three, Pi.single_apply, a]
    have hq01 : qenergy W (productVec (Pi.single 0 1) (liftVec2 (v j))) = A_val j := by
      simp only [qenergy, Three.qform, productVec, A_val, blkA, of_apply, liftVec2, dotProduct, mulVec,
        Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
      congr 1; simp [Fin.succ]
    have hq10 : qenergy W (productVec (liftVec2 (u j k)) (Pi.single 0 1)) = B_val j k := by
      simp only [qenergy, Three.qform, productVec, B_val, blkB, of_apply, liftVec2, dotProduct, mulVec,
        Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
      congr 1; simp [Fin.succ]
    have hq11 : qenergy W (productVec (liftVec2 (u j k)) (liftVec2 (v j))) = C_val j k := by
      simp only [qenergy, Three.qform, productVec, C_val, blkC, of_apply, ket22, liftVec2, dotProduct,
        mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      congr 1; simp [Fin.succ]
    have hqH : ‖Three.qform W (productVec (liftVec2 (u j k)) (Pi.single 0 1))
        (productVec (Pi.single 0 1) (liftVec2 (v j)))‖ =
        ‖star (u j k) ⬝ᵥ (H *ᵥ v j)‖ := by
      congr 1
      simp only [Three.qform, productVec, H, blkH, of_apply, liftVec2, dotProduct, mulVec,
        Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
      simp [Fin.succ]
    have hqD : ‖Three.qform W (productVec (Pi.single 0 1) (Pi.single 0 1))
        (productVec (liftVec2 (u j k)) (liftVec2 (v j)))‖ =
        ‖star (u j k) ⬝ᵥ (Dmat *ᵥ star (v j))‖ := by
      have hconj : star (Three.qform W (productVec (Pi.single 0 1) (Pi.single 0 1))
          (productVec (liftVec2 (u j k)) (liftVec2 (v j)))) =
          Three.qform W (productVec (liftVec2 (u j k)) (liftVec2 (v j)))
            (productVec (Pi.single 0 1) (Pi.single 0 1)) := by
        rw [qform_herm hW.1, star_star]
      rw [← Complex.norm_conj, ← Complex.star_def, hconj]
      congr 1
      simp only [Three.qform, productVec, Dmat, blkD, of_apply, liftVec2, dotProduct, mulVec,
        Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        Pi.single_apply, star_mul']
      simp [Fin.succ]; ring
    have hHn : ‖star (u j k) ⬝ᵥ (H *ᵥ v j)‖ = Real.sqrt (frobSq H) / 2 := by
      have hsq : ‖star (u j k) ⬝ᵥ (H *ᵥ v j)‖ ^ 2 = frobSq H / 4 := by
        fin_cases k
        · simpa [u] using hH0 j
        · simpa [u] using hH1 j
      have h1 : Real.sqrt (‖star (u j k) ⬝ᵥ (H *ᵥ v j)‖ ^ 2) = Real.sqrt (frobSq H / 4) :=
        congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (frobSq_nonneg _),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    have hDn : ‖star (u j k) ⬝ᵥ (Dmat *ᵥ star (v j))‖ =
        Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) / 2 := by
      have hsq : ‖star (u j k) ⬝ᵥ (Dmat *ᵥ star (v j))‖ ^ 2 =
          (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) / 4 := by
        fin_cases k
        · simpa [u] using hD0 j
        · simpa [u] using hD1 j
      have h1 := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    rw [hq00, hq01, hq10, hq11, hqH, hqD, hHn, hDn] at ht
    linarith
  -- Sum squares via triangle inequality on `Fin 2 × Fin 2`!
  have htr_pair (M : Mat2) (w0 w1 : Vec2) (hw0 : star w0 ⬝ᵥ w0 = 1) (hw1 : star w1 ⬝ᵥ w1 = 1)
      (hw01 : star w0 ⬝ᵥ w1 = 0) :
      (star w0 ⬝ᵥ (M *ᵥ w0)).re + (star w1 ⬝ᵥ (M *ᵥ w1)).re = M.trace.re := by
    let U : Mat2 := Matrix.of fun i j => if j = 0 then w0 i else w1 i
    have hU1 : Uᴴ * U = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, one_apply,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq]
      · simpa [dotProduct, Pi.star_apply] using hw0
      · simpa [dotProduct, Pi.star_apply] using hw01
      · have h10' : star w1 ⬝ᵥ w0 = 0 := by
          have := congrArg star hw01; simpa [dotProduct, star_mul', mul_comm] using this
        simpa [dotProduct, Pi.star_apply] using h10'
      · simpa [dotProduct, Pi.star_apply] using hw1
    have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
    have htr : (Uᴴ * M * U).trace.re = M.trace.re := by
      rw [trace_mul_cycle, hU2, Matrix.one_mul]
    rw [← htr]
    simp only [Matrix.trace, diag_apply, Fin.sum_univ_two, Complex.add_re]
    congr 1
    · congr 1
      simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, dotProduct, mulVec,
        Pi.star_apply, Fin.sum_univ_two, ↓reduceIte]; ring
    · congr 1
      simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, dotProduct, mulVec,
        Pi.star_apply, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]; ring
  have hsumA : ∑ j : Fin 2, A_val j = (blkA W).trace.re := by
    simpa [Fin.sum_univ_two, A_val, v] using htr_pair (blkA W) v0 v1 hv0 hv1 hv01
  have hsumB (j : Fin 2) : ∑ k : Fin 2, B_val j k = (blkB W).trace.re := by
    simpa [Fin.sum_univ_two, B_val, u] using htr_pair (blkB W) (u0 j) (u1 j) (hu0 j) (hu1 j) (hu01 j)
  have hsumC : ∑ j : Fin 2, ∑ k : Fin 2, C_val j k = (blkC W).trace.re := by
    -- `{ket22 (u j k) (v j)}` is an orthonormal basis of `ℂ² ⊗ ℂ²`!
    let U4 : Mat4 := Matrix.of fun p q => ket22 (u q.1 q.2) (v q.1) p
    have hU4_1 : U4ᴴ * U4 = 1 := by
      ext ⟨j1, k1⟩ ⟨j2, k2⟩
      simp only [U4, Matrix.mul_apply, conjTranspose_apply, of_apply, ket22, Fintype.sum_prod_type,
        star_mul', one_apply]
      have hfact : ∑ x : Fin 2, ∑ y : Fin 2,
          star (u j1 k1 x) * star (v j1 y) * (u j2 k2 x * v j2 y) =
          (star (u j1 k1) ⬝ᵥ u j2 k2) * (star (v j1) ⬝ᵥ v j2) := by
        simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfact]
      by_cases hj : j1 = j2
      · subst hj
        rw [hv_unit j1, mul_one]
        have hu_dot : star (u j1 k1) ⬝ᵥ u j1 k2 = if k1 = k2 then 1 else 0 := by
          fin_cases k1 <;> fin_cases k2 <;> simp only [u, ↓reduceIte, Fin.reduceEq]
          · exact hu0 j1
          · exact hu01 j1
          · have := congrArg star (hu01 j1); simpa [dotProduct, star_mul', mul_comm] using this
          · exact hu1 j1
        rw [hu_dot]; by_cases hk : k1 = k2 <;> simp [hk]
      · have hv_dot : star (v j1) ⬝ᵥ v j2 = 0 := by
          fin_cases j1 <;> fin_cases j2 <;> try contradiction
          · exact hv01
          · exact dot_star_symm hv01
        rw [hv_dot, mul_zero, if_neg (by intro h; exact hj (congrArg Prod.fst h))]
    have hU4_2 : U4 * U4ᴴ = 1 := mul_eq_one_comm.mp hU4_1
    have htr : (U4ᴴ * blkC W * U4).trace.re = (blkC W).trace.re := by
      rw [trace_mul_cycle, hU4_2, Matrix.one_mul]
    rw [← htr, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only [C_val]
    congr 1
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, U4, of_apply, dotProduct, mulVec,
      Pi.star_apply, Finset.mul_sum, mul_assoc]
  have ha_nn : 0 ≤ a := by
    have := hW.2 (Pi.single 0 1) (Pi.single 0 1)
    rw [ket_single] at this
    simpa [dotProduct, mulVec, Pi.single_apply, a] using this
  have hA_nn (j : Fin 2) : 0 ≤ A_val j := by
    have := (Complex.nonneg_iff.mp ((blkA_psd hW).dotProduct_mulVec_nonneg (v j))).1
    exact this
  have hB_nn (j k : Fin 2) : 0 ≤ B_val j k := by
    have := (Complex.nonneg_iff.mp ((blkB_psd hW).dotProduct_mulVec_nonneg (u j k))).1
    exact this
  have hC_nn (j k : Fin 2) : 0 ≤ C_val j k := (blkC_blockPos22 hW).2 (u j k) (v j)
  -- Real L2 triangle inequality over `Fin 2 × Fin 2`!
  let f : Fin 2 × Fin 2 → ℂ := fun p => (Real.sqrt (a * C_val p.1 p.2) : ℂ)
  let g : Fin 2 × Fin 2 → ℂ := fun p => (Real.sqrt (A_val p.1 * B_val p.1 p.2) : ℂ)
  have htri := sqrt_sum_sq_add_le f g
  have hf_sum : ∑ p : Fin 2 × Fin 2, ‖f p‖ ^ 2 = a * (blkC W).trace.re := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg ha_nn (hC_nn _ _)),
      Fintype.sum_prod_type, ← Finset.mul_sum, hsumC]
  have hg_sum : ∑ p : Fin 2 × Fin 2, ‖g p‖ ^ 2 = (blkA W).trace.re * (blkB W).trace.re := by
    simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg (hA_nn _) (hB_nn _ _)),
      Fintype.sum_prod_type, ← Finset.mul_sum, hsumB, ← Finset.sum_mul, hsumA]
  have hfg_ge : (Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) + Real.sqrt (frobSq H)) ^ 2 ≤
      ∑ p : Fin 2 × Fin 2, ‖f p + g p‖ ^ 2 := by
    let S := (Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) + Real.sqrt (frobSq H)) / 2
    have hS_nn : 0 ≤ S := by positivity
    have h4 : ∑ _ : Fin 2 × Fin 2, S ^ 2 ≤ ∑ p : Fin 2 × Fin 2, ‖f p + g p‖ ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hp := hpt p.1 p.2
      have hfg_eq : ‖f p + g p‖ =
          Real.sqrt (a * C_val p.1 p.2) + Real.sqrt (A_val p.1 * B_val p.1 p.2) := by
        dsimp only [f, g]
        rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hfg_eq]
      simpa [sq] using mul_self_le_mul_self hS_nn hp
    have hlhs : ∑ _ : Fin 2 × Fin 2, S ^ 2 =
        (Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) + Real.sqrt (frobSq H)) ^ 2 := by
      simp [S, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    linarith
  have hsq_rt : Real.sqrt (∑ p : Fin 2 × Fin 2, ‖blkD W p‖ ^ 2) + Real.sqrt (frobSq H) ≤
      Real.sqrt (∑ p : Fin 2 × Fin 2, ‖f p + g p‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hfg_ge
  rw [hf_sum, hg_sum] at htri
  exact hsq_rt.trans htri

set_option maxHeartbeats 800000 in
/-- Diagonal sector phase-averaging bound and `b ≤ 2e`, `|a - p| ≤ q e` (`lem:physical`). -/
theorem lem_physical_diagonal {W : Big} (hW : BlockPositive W) {s : T → ℝ} {e : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1)
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + e) :
    let b := (blkA W).trace.re + (blkB W).trace.re
    let W0 : Small := Matrix.of fun i j => W (i, i) (j, j)
    let Z : Small := diagonal fun i =>
      (((∑ j : T, if j ≠ i then (W (i, j) (i, j)).re + (W (j, i) (j, i)).re else 0) / 2 : ℝ) : ℂ)
    b ≤ 2 * e ∧
    (W0 + Z).PosSemidef ∧
    (∀ y : Wick.C, star y ⬝ᵥ y = 1 → (∑ i : T, star (y i) * (s i : ℂ)) = 0 →
      -e ≤ (star y ⬝ᵥ (W0 *ᵥ y)).re ∧ (star y ⬝ᵥ (W0 *ᵥ y)).re ≤ e) ∧
    |(W (0, 0) (0, 0)).re - s 0 ^ 2| ≤ (1 - s 0 ^ 2) * e := by
  intro b W0 Z
  have hpos : PositiveOnProducts (pairing W) := by
    intro u v
    rw [← qenergy_eq_pairing]
    exact hW.2 u v
  have hdiag_nn (i j : T) : 0 ≤ (W (i, j) (i, j)).re := by
    have := hW.2 (Pi.single i 1) (Pi.single j 1)
    rw [ket_single] at this
    simpa [dotProduct, mulVec, Pi.single_apply] using this
  -- 1. `W0 + Z ≥ 0` by 4th-root phase averaging on diagonal vectors!
  have hW0Z_herm : (W0 + Z).IsHermitian := by
    ext i j
    simp only [Matrix.add_apply, conjTranspose_apply, W0, Z, of_apply, diagonal_apply, star_add]
    have h1 : star (W (j, j) (i, i)) = W (i, i) (j, j) := by
      simpa [conjTranspose_apply] using hW.1.apply (i, i) (j, j)
    by_cases hij : i = j
    · subst hij; simpa [Complex.star_def] using h1
    · simp [hij, Ne.symm hij, h1]
  have hW0Z_psd : (W0 + Z).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hW0Z_herm fun z => ?_
    refine Complex.nonneg_iff.mpr ⟨?_, (qform_im_zero hW0Z_herm z).symm⟩
    -- Phase average over `ω : T → Fin 4` (4th roots of unity) of product vectors!
    let r (i : T) : ℝ := Real.sqrt ‖z i‖
    let ph (i : T) : ℂ := if z i = 0 then 1 else z i / (‖z i‖ : ℂ)
    have hph_norm (i : T) : ‖ph i‖ = 1 := by
      by_cases hz : z i = 0
      · simp [ph, hz]
      · simp [ph, hz, norm_div, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hz)]
    have hph_sq (i : T) : ((r i : ℂ) ^ 2) * ph i = z i := by
      dsimp only [r, ph]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
      by_cases hz : z i = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
    let w4 (k : Fin 4) : ℂ := match k with | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I
    have hw4_norm (k : Fin 4) : star (w4 k) * w4 k = 1 := by
      fin_cases k <;> simp [w4, Complex.star_def, Complex.I_mul_I]
    have havg : (∑ ω : T → Fin 4,
        (star (ket (fun i => (r i : ℂ) * ph i * w4 (ω i)) (fun j => (r j : ℂ) * star (w4 (ω j)))) ⬝ᵥ
          (W *ᵥ ket (fun i => (r i : ℂ) * ph i * w4 (ω i)) (fun j => (r j : ℂ) * star (w4 (ω j)))))).re =
        64 * ((star z ⬝ᵥ (W0 *ᵥ z)).re +
          ∑ i : T, ∑ j : T, if i ≠ j then ‖z i‖ * ‖z j‖ * (W (i, j) (i, j)).re else 0) := by
      -- Every term `(a, b), (c, d)` has phase factor `star(w4(ω a)) * w4(ω b) * w4(ω c) * star(w4(ω d))`,
      -- whose sum over `ω : T → Fin 4` is `64` if `(a=b ∧ c=d) ∨ (a=c ∧ b=d)` and `0` otherwise!
      have hphase_sum (a b c d : T) :
          ∑ ω : T → Fin 4, star (w4 (ω a)) * w4 (ω b) * w4 (ω c) * star (w4 (ω d)) =
            if (a = b ∧ c = d) ∨ (a = c ∧ b = d) then 64 else 0 := by
        -- Evaluate by splitting over all `3^4 = 81` cases? Even faster: factor over `t ∈ T`!
        have h1 (t : T) :
            ∑ k : Fin 4, (if a = t then star (w4 k) else 1) * (if b = t then w4 k else 1) *
              (if c = t then w4 k else 1) * (if d = t then star (w4 k) else 1) =
              if (if a = t then (1 : ℤ) else 0) + (if d = t then 1 else 0) =
                 (if b = t then 1 else 0) + (if c = t then 1 else 0) then 4 else 0 := by
          by_cases ha : a = t <;> by_cases hb : b = t <;> by_cases hc : c = t <;> by_cases hd : d = t <;>
            simp [ha, hb, hc, hd, Fin.sum_univ_four, w4, Complex.star_def, Complex.I_mul_I] <;> ring
        have hprod : (∑ ω : T → Fin 4, star (w4 (ω a)) * w4 (ω b) * w4 (ω c) * star (w4 (ω d))) =
            ∏ t : T, ∑ k : Fin 4, (if a = t then star (w4 k) else 1) * (if b = t then w4 k else 1) *
              (if c = t then w4 k else 1) * (if d = t then star (w4 k) else 1) := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hprod]
        simp_rw [h1]
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          simp [Fin.prod_univ_three] <;> norm_num
      rw [Complex.re_sum]
      -- Swap `∑ ω` inside the double sum over `(a, b), (c, d)`!
      have hswap : ∑ ω : T → Fin 4,
          star (ket (fun i => (r i : ℂ) * ph i * w4 (ω i)) (fun j => (r j : ℂ) * star (w4 (ω j)))) ⬝ᵥ
            (W *ᵥ ket (fun i => (r i : ℂ) * ph i * w4 (ω i)) (fun j => (r j : ℂ) * star (w4 (ω j)))) =
          ∑ p : T × T, ∑ q : T × T,
            (star ((r p.1 : ℂ) * ph p.1 * (r p.2 : ℂ)) * ((r q.1 : ℂ) * ph q.1 * (r q.2 : ℂ)) * W p q) *
              ∑ ω : T → Fin 4, star (w4 (ω p.1)) * w4 (ω p.2) * w4 (ω q.1) * star (w4 (ω q.2)) := by
        simp only [dotProduct, mulVec, ket, Pi.star_apply, Finset.mul_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [← Complex.re_sum, hswap]
      simp_rw [hphase_sum]
      -- Split into `p.1 = p.2 ∧ q.1 = q.2` (gives `z† W0 z`) and `p = q ∧ p.1 ≠ p.2` (gives off-diagonal)!
      have hsplit : (∑ p : T × T, ∑ q : T × T,
          (star ((r p.1 : ℂ) * ph p.1 * (r p.2 : ℂ)) * ((r q.1 : ℂ) * ph q.1 * (r q.2 : ℂ)) * W p q) *
            if (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) then (64 : ℂ) else 0) =
          64 * (star z ⬝ᵥ (W0 *ᵥ z) +
            ∑ i : T, ∑ j : T, if i ≠ j then ((‖z i‖ * ‖z j‖ : ℝ) : ℂ) * W (i, j) (i, j) else 0) := by
        have hdiag_coeff (i : T) : (r i : ℂ) * ph i * (r i : ℂ) = z i := by
          calc (r i : ℂ) * ph i * (r i : ℂ) = ((r i : ℂ) ^ 2) * ph i := by ring
            _ = z i := hph_sq i
        have hoff_coeff (i j : T) :
            star ((r i : ℂ) * ph i * (r j : ℂ)) * ((r i : ℂ) * ph i * (r j : ℂ)) =
              ((‖z i‖ * ‖z j‖ : ℝ) : ℂ) := by
          have hph1 : star (ph i) * ph i = 1 := by
            rw [Complex.star_def, Complex.conj_mul', hph_norm]; norm_num
          have hri : star (r i : ℂ) * (r i : ℂ) = (‖z i‖ : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
              Real.sq_sqrt (norm_nonneg _)]
          have hrj : star (r j : ℂ) * (r j : ℂ) = (‖z j‖ : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
              Real.sq_sqrt (norm_nonneg _)]
          calc star ((r i : ℂ) * ph i * (r j : ℂ)) * ((r i : ℂ) * ph i * (r j : ℂ))
              = (star (r i : ℂ) * (r i : ℂ)) * (star (r j : ℂ) * (r j : ℂ)) * (star (ph i) * ph i) := by
                simp only [star_mul']; ring
            _ = ((‖z i‖ * ‖z j‖ : ℝ) : ℂ) := by rw [hri, hrj, hph1, mul_one, Complex.ofReal_mul]
        simp only [Fintype.sum_prod_type, dotProduct, mulVec, W0, of_apply, Pi.star_apply,
          Fin.sum_univ_three, hdiag_coeff]
        simp only [hoff_coeff, ite_mul, zero_mul, mul_ite, mul_zero, Fin.isValue,
          Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
          not_true_eq_false, not_false_eq_true, ↓reduceIte, ne_eq, add_zero, zero_add]
        ring
      rw [hsplit]
      have hre64 : (64 * (star z ⬝ᵥ (W0 *ᵥ z) +
          ∑ i : T, ∑ j : T, if i ≠ j then ((‖z i‖ * ‖z j‖ : ℝ) : ℂ) * W (i, j) (i, j) else 0)).re =
          64 * ((star z ⬝ᵥ (W0 *ᵥ z)).re +
            ∑ i : T, ∑ j : T, if i ≠ j then ‖z i‖ * ‖z j‖ * (W (i, j) (i, j)).re else 0) := by
        rw [show (64 : ℂ) = ((64 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]
        congr 2
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [Complex.re_ofReal_mul]
      exact hre64
    have hsum_nn : 0 ≤ (∑ ω : T → Fin 4,
        (star (ket (fun i => (r i : ℂ) * ph i * w4 (ω i)) (fun j => (r j : ℂ) * star (w4 (ω j)))) ⬝ᵥ
          (W *ᵥ ket (fun i => (r i : ℂ) * ph i * w4 (ω i)) (fun j => (r j : ℂ) * star (w4 (ω j)))))).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun ω _ => hW.2 _ _
    have hZ_ge : ∑ i : T, ∑ j : T, (if i ≠ j then ‖z i‖ * ‖z j‖ * (W (i, j) (i, j)).re else 0) ≤
        (star z ⬝ᵥ (Z *ᵥ z)).re := by
      have hZ_eq : (star z ⬝ᵥ (Z *ᵥ z)).re =
          ∑ i : T, ‖z i‖ ^ 2 *
            ((∑ j : T, if j ≠ i then (W (i, j) (i, j)).re + (W (j, i) (j, i)).re else 0) / 2) := by
        simp only [dotProduct, mulVec, Z, diagonal_apply, Pi.star_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show star (z i) * (((_ : ℝ) : ℂ) * z i) = (star (z i) * z i) * ((_ : ℝ) : ℂ) by ring,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hZ_eq]
      have hsym : ∑ i : T, ‖z i‖ ^ 2 *
          ((∑ j : T, if j ≠ i then (W (i, j) (i, j)).re + (W (j, i) (j, i)).re else 0) / 2) =
          ∑ i : T, ∑ j : T, if i ≠ j then ((‖z i‖ ^ 2 + ‖z j‖ ^ 2) / 2) * (W (i, j) (i, j)).re else 0 := by
        simp [Fin.sum_univ_three]; ring
      rw [hsym]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · have ham : ‖z i‖ * ‖z j‖ ≤ (‖z i‖ ^ 2 + ‖z j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)]
        exact mul_le_mul_of_nonneg_right ham (hdiag_nn i j)
      · exact le_rfl
    have hadd_eq : (star z ⬝ᵥ ((W0 + Z) *ᵥ z)).re =
        (star z ⬝ᵥ (W0 *ᵥ z)).re + (star z ⬝ᵥ (Z *ᵥ z)).re := by
      rw [add_mulVec, dotProduct_add, Complex.add_re]
    rw [hadd_eq]
    linarith only [hsum_nn, havg, hZ_ge]
  -- 2. Trace identity `tr W0 + tr Z = tr W = 1 + e` and `1 ≤ tr W0 + tr Z / 2`!
  have htr_Z : Z.trace.re = ∑ i : T, ∑ j : T, if i ≠ j then (W (i, j) (i, j)).re else 0 := by
    simp [Matrix.trace, Z, Fin.sum_univ_three]; ring
  have htr_sum : W0.trace.re + Z.trace.re = 1 + e := by
    rw [← htr, htr_Z]
    simp [Matrix.trace, W0, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
  have hb_le_trZ : b ≤ Z.trace.re := by
    rw [htr_Z]
    have h12 := hdiag_nn 1 2
    have h21 := hdiag_nn 2 1
    have h0s : (0 : Fin 2).succ = 1 := rfl
    have h1s : (1 : Fin 2).succ = 2 := rfl
    simp only [b, blkA, blkB, Matrix.trace, diag_apply, of_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, h0s, h1s, Complex.add_re, ne_eq, Fin.isValue, Fin.reduceEq,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add]
    linarith
  have h1_le : 1 ≤ W0.trace.re + Z.trace.re / 2 := by
    have hX : (star (schmidtVec s) ⬝ᵥ (W *ᵥ schmidtVec s)).re = 1 := by
      rw [heig, schmidtVec_normSq, Complex.ofReal_re]
      simpa [schmidtNormSq] using hs_unit
    have hX_exp : (star (schmidtVec s) ⬝ᵥ (W *ᵥ schmidtVec s)).re =
        ∑ i : T, s i ^ 2 * (W (i, i) (i, i)).re +
        ∑ i : T, ∑ j : T, if i ≠ j then s i * s j * (W (i, i) (j, j)).re else 0 := by
      simp only [schmidtVec, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal, map_zero, ↓reduceIte, Fin.reduceEq,
        mul_zero, zero_mul, add_zero, zero_add, Complex.add_re, Complex.re_ofReal_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, ne_eq, Fin.isValue,
        not_true_eq_false, not_false_eq_true]
      ring
    have hpair (i j : T) (hij : i ≠ j) :
        (W (i, i) (j, j)).re ≤
          Real.sqrt ((W (i, i) (i, i)).re * (W (j, j) (j, j)).re) +
          Real.sqrt ((W (i, j) (i, j)).re * (W (j, i) (j, i)).re) := by
      have ht := two_phase_product_test hW.1 hpos (Pi.single i 1) (Pi.single i 1)
        (Pi.single j 1) (Pi.single j 1)
      have hle_norm : (W (i, i) (j, j)).re ≤ ‖W (i, i) (j, j)‖ := Complex.re_le_norm _
      have h1 : Three.qform W (productVec (Pi.single i 1) (Pi.single i 1))
          (productVec (Pi.single j 1) (Pi.single j 1)) = W (i, i) (j, j) := by
        simp [Three.qform, show productVec (Pi.single i 1) (Pi.single i 1) = Pi.single (i, i) 1 from ket_single i i,
          show productVec (Pi.single j 1) (Pi.single j 1) = Pi.single (j, j) 1 from ket_single j j,
          dotProduct, mulVec, Pi.single_apply]
      have h2 : qenergy W (productVec (Pi.single i 1) (Pi.single i 1)) = (W (i, i) (i, i)).re := by
        simp [qenergy, Three.qform, show productVec (Pi.single i 1) (Pi.single i 1) = Pi.single (i, i) 1 from ket_single i i,
          dotProduct, mulVec, Pi.single_apply]
      have h3 : qenergy W (productVec (Pi.single j 1) (Pi.single j 1)) = (W (j, j) (j, j)).re := by
        simp [qenergy, Three.qform, show productVec (Pi.single j 1) (Pi.single j 1) = Pi.single (j, j) 1 from ket_single j j,
          dotProduct, mulVec, Pi.single_apply]
      have h4 : qenergy W (productVec (Pi.single i 1) (Pi.single j 1)) = (W (i, j) (i, j)).re := by
        simp [qenergy, Three.qform, show productVec (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 from ket_single i j,
          dotProduct, mulVec, Pi.single_apply]
      have h5 : qenergy W (productVec (Pi.single j 1) (Pi.single i 1)) = (W (j, i) (j, i)).re := by
        simp [qenergy, Three.qform, show productVec (Pi.single j 1) (Pi.single i 1) = Pi.single (j, i) 1 from ket_single j i,
          dotProduct, mulVec, Pi.single_apply]
      rw [h1, h2, h3, h4, h5] at ht
      linarith [hle_norm, norm_nonneg (Three.qform W (productVec (Pi.single j 1) (Pi.single i 1))
        (productVec (Pi.single i 1) (Pi.single j 1)))]
    have hdiag_part : ∑ i : T, s i ^ 2 * (W (i, i) (i, i)).re +
        ∑ i : T, ∑ j : T, (if i ≠ j then s i * s j * Real.sqrt ((W (i, i) (i, i)).re * (W (j, j) (j, j)).re) else 0) ≤
        W0.trace.re := by
      have hsq_eq : (∑ i : T, s i * Real.sqrt (W (i, i) (i, i)).re) ^ 2 =
          ∑ i : T, s i ^ 2 * (W (i, i) (i, i)).re +
          ∑ i : T, ∑ j : T, if i ≠ j then s i * s j * Real.sqrt ((W (i, i) (i, i)).re * (W (j, j) (j, j)).re) else 0 := by
        simp only [Fin.sum_univ_three, ne_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false,
          not_false_eq_true, ↓reduceIte, add_zero, zero_add]
        simp_rw [Real.sqrt_mul (hdiag_nn _ _)]
        have hsq0 := Real.sq_sqrt (hdiag_nn 0 0)
        have hsq1 := Real.sq_sqrt (hdiag_nn 1 1)
        have hsq2 := Real.sq_sqrt (hdiag_nn 2 2)
        nlinarith only [hsq0, hsq1, hsq2]
      rw [← hsq_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s (fun i => Real.sqrt (W (i, i) (i, i)).re)
      have hsum_w : ∑ i : T, (Real.sqrt (W (i, i) (i, i)).re) ^ 2 = W0.trace.re := by
        simp only [Matrix.trace, diag_apply, W0, of_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hdiag_nn i i)
      rw [hs_unit, hsum_w, one_mul] at hcs
      exact hcs
    have hoff_part : ∑ i : T, ∑ j : T,
        (if i ≠ j then s i * s j * Real.sqrt ((W (i, j) (i, j)).re * (W (j, i) (j, i)).re) else 0) ≤
        Z.trace.re / 2 := by
      have hterm (i j : T) (hij : i ≠ j) :
          s i * s j * Real.sqrt ((W (i, j) (i, j)).re * (W (j, i) (j, i)).re) ≤
            ((W (i, j) (i, j)).re + (W (j, i) (j, i)).re) / 4 := by
        have hsij : s i * s j ≤ 1 / 2 := by
          have h2 : s i ^ 2 + s j ^ 2 ≤ 1 := by
            rw [← hs_unit]
            calc s i ^ 2 + s j ^ 2 = ∑ k ∈ ({i, j} : Finset T), s k ^ 2 :=
                  (Finset.sum_pair (f := fun k => s k ^ 2) hij).symm
              _ ≤ ∑ k : T, s k ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          nlinarith [sq_nonneg (s i - s j)]
        have ham : Real.sqrt ((W (i, j) (i, j)).re * (W (j, i) (j, i)).re) ≤
            ((W (i, j) (i, j)).re + (W (j, i) (j, i)).re) / 2 := by
          have hsq : (Real.sqrt (W (i, j) (i, j)).re - Real.sqrt (W (j, i) (j, i)).re) ^ 2 ≥ 0 := sq_nonneg _
          rw [Real.sqrt_mul (hdiag_nn i j)]
          nlinarith [hsq, Real.sq_sqrt (hdiag_nn i j), Real.sq_sqrt (hdiag_nn j i)]
        exact (mul_le_mul hsij ham (Real.sqrt_nonneg _) (by norm_num)).trans (by ring_nf; exact le_rfl)
      have hsum : ∑ i : T, ∑ j : T,
          (if i ≠ j then s i * s j * Real.sqrt ((W (i, j) (i, j)).re * (W (j, i) (j, i)).re) else 0) ≤
          ∑ i : T, ∑ j : T, if i ≠ j then ((W (i, j) (i, j)).re + (W (j, i) (j, i)).re) / 4 else 0 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs with hij
          · exact hterm i j hij
          · exact le_rfl
      have hrhs : ∑ i : T, ∑ j : T, (if i ≠ j then ((W (i, j) (i, j)).re + (W (j, i) (j, i)).re) / 4 else 0) =
          Z.trace.re / 2 := by
        rw [htr_Z]; simp [Fin.sum_univ_three]; ring
      linarith
    have hcomb : ∑ i : T, ∑ j : T, (if i ≠ j then s i * s j * (W (i, i) (j, j)).re else 0) ≤
        (∑ i : T, ∑ j : T, if i ≠ j then s i * s j * Real.sqrt ((W (i, i) (i, i)).re * (W (j, j) (j, j)).re) else 0) +
        (∑ i : T, ∑ j : T, if i ≠ j then s i * s j * Real.sqrt ((W (i, j) (i, j)).re * (W (j, i) (j, i)).re) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · have h1 := mul_le_mul_of_nonneg_left (hpair i j hij) (mul_nonneg (hs_nn i) (hs_nn j))
        linarith
      · norm_num
    linarith only [hX, hX_exp, hcomb, hdiag_part, hoff_part]
  have htrZ_le : Z.trace.re ≤ 2 * e := by linarith
  have hb_le : b ≤ 2 * e := by linarith
  -- 3. Eigenvalue bounds on `W0|_{X⊥}`: `-e ≤ y† W0 y ≤ e` for unit `y ⊥ s`!
  have hZ_entry_le (i : T) :
      (∑ j : T, if j ≠ i then (W (i, j) (i, j)).re + (W (j, i) (j, i)).re else 0) / 2 ≤ e := by
    have hle : (∑ j : T, if j ≠ i then (W (i, j) (i, j)).re + (W (j, i) (j, i)).re else 0) ≤
        Z.trace.re := by
      rw [htr_Z]
      fin_cases i <;>
        (simp [Fin.sum_univ_three];
         linarith [hdiag_nn 0 1, hdiag_nn 1 0, hdiag_nn 0 2, hdiag_nn 2 0, hdiag_nn 1 2, hdiag_nn 2 1])
    linarith
  have hperp (y : Wick.C) (hy1 : star y ⬝ᵥ y = 1) (hy_orth : ∑ i : T, star (y i) * (s i : ℂ) = 0) :
      -e ≤ (star y ⬝ᵥ (W0 *ᵥ y)).re ∧ (star y ⬝ᵥ (W0 *ᵥ y)).re ≤ e := by
    have hZy_le : (star y ⬝ᵥ (Z *ᵥ y)).re ≤ e := by
      have h1 : (star y ⬝ᵥ (Z *ᵥ y)).re =
          ∑ i : T, ‖y i‖ ^ 2 *
            ((∑ j : T, if j ≠ i then (W (i, j) (i, j)).re + (W (j, i) (j, i)).re else 0) / 2) := by
        simp only [dotProduct, mulVec, Z, diagonal_apply, Pi.star_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show star (y i) * (((_ : ℝ) : ℂ) * y i) = (star (y i) * y i) * ((_ : ℝ) : ℂ) by ring,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hnorm_sum : ∑ i : T, ‖y i‖ ^ 2 = 1 := by
        have := congrArg Complex.re hy1
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at this
        exact this
      rw [h1]
      calc ∑ i : T, ‖y i‖ ^ 2 *
              ((∑ j : T, if j ≠ i then (W (i, j) (i, j)).re + (W (j, i) (j, i)).re else 0) / 2)
          ≤ ∑ i : T, ‖y i‖ ^ 2 * e :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hZ_entry_le i) (sq_nonneg _)
        _ = e := by rw [← Finset.sum_mul, hnorm_sum, one_mul]
    have hZy_nn : 0 ≤ (star y ⬝ᵥ (Z *ᵥ y)).re := by
      simp only [dotProduct, mulVec, Z, diagonal_apply, Pi.star_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [show star (y i) * (((_ : ℝ) : ℂ) * y i) = (star (y i) * y i) * ((_ : ℝ) : ℂ) by ring,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      refine mul_nonneg (sq_nonneg _) (div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by norm_num))
      split_ifs
      · exact add_nonneg (hdiag_nn i j) (hdiag_nn j i)
      · exact le_rfl
    have hlo : -e ≤ (star y ⬝ᵥ (W0 *ᵥ y)).re := by
      have h0 := (Complex.nonneg_iff.mp (hW0Z_psd.dotProduct_mulVec_nonneg y)).1
      rw [add_mulVec, dotProduct_add, Complex.add_re] at h0
      linarith
    have hhi : (star y ⬝ᵥ (W0 *ᵥ y)).re ≤ e := by
      -- Complete orthonormal pair `{s, y}` to an orthonormal basis `{s, y, w}` of `ℂ³`!
      let sc : Wick.C := fun i => (s i : ℂ)
      have hsc1 : star sc ⬝ᵥ sc = 1 := by
        simp only [dotProduct, sc, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← sq,
          ← Complex.ofReal_pow, ← Complex.ofReal_sum, hs_unit, Complex.ofReal_one]
      have hscy : star sc ⬝ᵥ y = 0 := by
        have := congrArg star hy_orth
        simpa [dotProduct, sc, Pi.star_apply, star_sum, star_mul', star_star, mul_comm] using this
      let w := ccross sc y
      have ⟨hw1, hsw, hyw⟩ := complete_two hsc1 hy1 hscy
      let U : Small := Matrix.of fun i j => match j with | 0 => sc i | 1 => y i | 2 => w i
      have hU1 : Uᴴ * U = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, one_apply,
            ↓reduceIte, Fin.isValue, Fin.reduceEq]
        · exact hsc1
        · exact hscy
        · exact hsw
        · simpa [dotProduct, sc] using hy_orth
        · exact hy1
        · exact hyw
        · have := congrArg star hsw; simpa [dotProduct, star_mul', mul_comm] using this
        · have := congrArg star hyw; simpa [dotProduct, star_mul', mul_comm] using this
        · exact hw1
      have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
      have htrU : (Uᴴ * (W0 + Z) * U).trace.re = 1 + e := by
        rw [trace_mul_cycle, hU2, Matrix.one_mul, trace_add, Complex.add_re, htr_sum]
      have htr_exp : (Uᴴ * (W0 + Z) * U).trace.re =
          (star sc ⬝ᵥ ((W0 + Z) *ᵥ sc)).re + (star y ⬝ᵥ ((W0 + Z) *ᵥ y)).re +
          (star w ⬝ᵥ ((W0 + Z) *ᵥ w)).re := by
        simp only [Matrix.trace, diag_apply, Fin.sum_univ_three, Complex.add_re]
        have hcol (k : T) (v : Wick.C) (hv : ∀ i, U i k = v i) :
            ((Uᴴ * (W0 + Z) * U) k k).re = (star v ⬝ᵥ ((W0 + Z) *ᵥ v)).re := by
          congr 1
          simp only [Matrix.mul_apply, conjTranspose_apply, hv, dotProduct, mulVec, Pi.star_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
        rw [hcol 0 sc (fun _ => rfl), hcol 1 y (fun _ => rfl), hcol 2 w (fun _ => rfl)]
      have hw_nn : 0 ≤ (star w ⬝ᵥ ((W0 + Z) *ᵥ w)).re :=
        (Complex.nonneg_iff.mp (hW0Z_psd.dotProduct_mulVec_nonneg w)).1
      have hsc_ge1 : 1 ≤ (star sc ⬝ᵥ ((W0 + Z) *ᵥ sc)).re := by
        rw [add_mulVec, dotProduct_add, Complex.add_re]
        have hsc_W0 : (star sc ⬝ᵥ (W0 *ᵥ sc)).re = 1 := by
          have h1 : star sc ⬝ᵥ (W0 *ᵥ sc) = star (schmidtVec s) ⬝ᵥ (W *ᵥ schmidtVec s) := by
            simp only [dotProduct, mulVec, W0, of_apply, sc, schmidtVec, Fintype.sum_prod_type,
              Fin.sum_univ_three, Pi.star_apply, star_zero, ↓reduceIte, Fin.reduceEq, mul_zero,
              zero_mul, add_zero, zero_add]
          rw [h1, heig, schmidtVec_normSq, Complex.ofReal_re]
          simpa [schmidtNormSq] using hs_unit
        have hsc_Z : 0 ≤ (star sc ⬝ᵥ (Z *ᵥ sc)).re := by
          simp only [dotProduct, mulVec, Z, diagonal_apply, Pi.star_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          rw [show star (sc i) * (((_ : ℝ) : ℂ) * sc i) = (star (sc i) * sc i) * ((_ : ℝ) : ℂ) by ring,
            Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re]
          refine mul_nonneg (sq_nonneg _) (div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by norm_num))
          split_ifs
          · exact add_nonneg (hdiag_nn i j) (hdiag_nn j i)
          · exact le_rfl
        linarith
      have hy_eq : (star y ⬝ᵥ ((W0 + Z) *ᵥ y)).re =
          (star y ⬝ᵥ (W0 *ᵥ y)).re + (star y ⬝ᵥ (Z *ᵥ y)).re := by
        rw [add_mulVec, dotProduct_add, Complex.add_re]
      linarith only [htrU, htr_exp, hw_nn, hsc_ge1, hy_eq, hZy_nn]
    exact ⟨hlo, hhi⟩
  -- 4. `|W_{00,00} - s_0^2| ≤ (1 - s_0^2) * e` by projecting `e_0` onto `s` and `s⊥`!
  have ha_diff : |(W (0, 0) (0, 0)).re - s 0 ^ 2| ≤ (1 - s 0 ^ 2) * e := by
    have hq_eq : 1 - s 0 ^ 2 = s 1 ^ 2 + s 2 ^ 2 := by
      have := hs_unit; simp [Fin.sum_univ_three] at this; linarith
    by_cases hq0 : 1 - s 0 ^ 2 = 0
    · have hs1 : s 1 = 0 := by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
      have hs2 : s 2 = 0 := by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
      have hs0 : s 0 ^ 2 = 1 := by linarith
      have heval : (W (0, 0) (0, 0)).re = 1 := by
        have h := congrFun heig (0, 0)
        simp only [mulVec, dotProduct, schmidtVec, Fintype.sum_prod_type, Fin.sum_univ_three,
          ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, hs1, hs2, Complex.ofReal_zero] at h
        have hs0_ne : (s 0 : ℂ) ≠ 0 := by
          intro hz; have : s 0 = 0 := Complex.ofReal_eq_zero.mp hz; nlinarith
        have h1 : W (0, 0) (0, 0) = 1 := by
          have : (W (0, 0) (0, 0) - 1) * (s 0 : ℂ) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs0_ne)
        rw [h1, Complex.one_re]
      rw [heval, hs0]; norm_num
    · have hq_pos : 0 < 1 - s 0 ^ 2 :=
        lt_of_le_of_ne (by linarith [hq_eq, sq_nonneg (s 1), sq_nonneg (s 2)]) (Ne.symm hq0)
      let q := 1 - s 0 ^ 2
      let sq_q := Real.sqrt q
      have hsq_pos : 0 < sq_q := Real.sqrt_pos.mpr hq_pos
      let ξ : Wick.C := ![(sq_q : ℂ), (-(s 0 * s 1 / sq_q : ℝ) : ℂ), (-(s 0 * s 2 / sq_q : ℝ) : ℂ)]
      have hξ1 : star ξ ⬝ᵥ ξ = 1 := by
        simp only [dotProduct, Fin.sum_univ_three, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.star_apply,
          Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, ← Complex.ofReal_add]
        have hreal : sq_q * sq_q + (s 0 * s 1 / sq_q) * (s 0 * s 1 / sq_q) +
            (s 0 * s 2 / sq_q) * (s 0 * s 2 / sq_q) = 1 := by
          have hsq : sq_q ^ 2 = 1 - s 0 ^ 2 := Real.sq_sqrt hq_pos.le
          have h1 : s 1 ^ 2 + s 2 ^ 2 = 1 - s 0 ^ 2 := hq_eq.symm
          field_simp [hsq_pos.ne']
          linear_combination (sq_q ^ 2 - s 0 ^ 2) * hsq + s 0 ^ 2 * h1
        rw [hreal, Complex.ofReal_one]
      have hξ_orth : ∑ i : T, star (ξ i) * (s i : ℂ) = 0 := by
        simp only [Fin.sum_univ_three, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.star_def,
          map_neg, Complex.conj_ofReal, neg_mul]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_add]
        have hreal : sq_q * s 0 + -(s 0 * s 1 / sq_q * s 1) + -(s 0 * s 2 / sq_q * s 2) = 0 := by
          have hsq : sq_q ^ 2 = q := Real.sq_sqrt hq_pos.le
          have h1 : s 1 ^ 2 + s 2 ^ 2 = q := hq_eq.symm
          field_simp [hsq_pos.ne']
          linear_combination s 0 * hsq - s 0 * h1
        rw [hreal, Complex.ofReal_zero]
      have ⟨hlo, hhi⟩ := hperp ξ hξ1 hξ_orth
      -- Express `W (0,0) (0,0) = s_0^2 + q * ⟨ξ, W0 ξ⟩` since `e_0 = s_0 * s + √q * ξ` and `W0 s = s`!
      have hW0s : W0 *ᵥ (fun i => (s i : ℂ)) = fun i => (s i : ℂ) := by
        ext i
        have h := congrFun heig (i, i)
        simpa [W0, mulVec, dotProduct, schmidtVec, Fintype.sum_prod_type, Fin.sum_univ_three,
          ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add] using h
      have he0 : Pi.single (0 : T) (1 : ℂ) = (s 0 : ℂ) • (fun i => (s i : ℂ)) + (sq_q : ℂ) • ξ := by
        ext i
        fin_cases i
        · change (1 : ℂ) = (s 0 : ℂ) * (s 0 : ℂ) + (sq_q : ℂ) * (sq_q : ℂ)
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          have : s 0 * s 0 + sq_q * sq_q = 1 := by
            have hsq : sq_q ^ 2 = q := Real.sq_sqrt hq_pos.le
            dsimp only [q] at hsq; nlinarith
          rw [this, Complex.ofReal_one]
        · change (0 : ℂ) = (s 0 : ℂ) * (s 1 : ℂ) + (sq_q : ℂ) * (-(s 0 * s 1 / sq_q : ℝ) : ℂ)
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          have : s 0 * s 1 + sq_q * -(s 0 * s 1 / sq_q) = 0 := by field_simp [hsq_pos.ne']; ring
          rw [this, Complex.ofReal_zero]
        · change (0 : ℂ) = (s 0 : ℂ) * (s 2 : ℂ) + (sq_q : ℂ) * (-(s 0 * s 2 / sq_q : ℝ) : ℂ)
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          have : s 0 * s 2 + sq_q * -(s 0 * s 2 / sq_q) = 0 := by field_simp [hsq_pos.ne']; ring
          rw [this, Complex.ofReal_zero]
      have ha_eq : (W (0, 0) (0, 0)).re = s 0 ^ 2 + q * (star ξ ⬝ᵥ (W0 *ᵥ ξ)).re := by
        have h1 : (W (0, 0) (0, 0)).re = (star (Pi.single 0 (1 : ℂ)) ⬝ᵥ (W0 *ᵥ Pi.single 0 1)).re := by
          simp [W0, dotProduct, mulVec, Pi.single_apply]
        rw [h1, he0, mulVec_add, mulVec_smul, mulVec_smul, hW0s, star_add, star_smul, star_smul,
          dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          dotProduct_smul]
        have hssc : star (fun i : T => (s i : ℂ)) ⬝ᵥ (fun i => (s i : ℂ)) = 1 := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← sq,
            ← Complex.ofReal_pow, ← Complex.ofReal_sum, hs_unit, Complex.ofReal_one]
        have hsξ : star (fun i : T => (s i : ℂ)) ⬝ᵥ ξ = 0 := by
          have := congrArg star hξ_orth
          simpa [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm] using this
        have hξs : star ξ ⬝ᵥ (fun i : T => (s i : ℂ)) = 0 := hξ_orth
        have hW0ξs : star (fun i : T => (s i : ℂ)) ⬝ᵥ (W0 *ᵥ ξ) = 0 := by
          have h1' : star (fun i : T => (s i : ℂ)) ⬝ᵥ (W0 *ᵥ ξ) =
              star (W0 *ᵥ (fun i => (s i : ℂ))) ⬝ᵥ ξ := by
            have hW0h : W0.IsHermitian := by
              ext i j; simpa [W0, conjTranspose_apply] using hW.1.apply (i, i) (j, j)
            exact star_dot_herm_mulVec hW0h _ _
          rw [h1', hW0s, hsξ]
        rw [hssc, hξs, hW0ξs]
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Complex.star_def,
          Complex.conj_ofReal, Complex.add_re]
        rw [show (s 0 : ℂ) * (s 0 : ℂ) = ((s 0 ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show (sq_q : ℂ) * ((sq_q : ℂ) * (star ξ ⬝ᵥ (W0 *ᵥ ξ))) =
            ((q : ℝ) : ℂ) * (star ξ ⬝ᵥ (W0 *ᵥ ξ)) by
              rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hq_pos.le],
          Complex.ofReal_re, Complex.re_ofReal_mul]
      rw [ha_eq, abs_le]
      constructor <;> nlinarith only [hlo, hhi, hq_pos]
  exact ⟨hb_le, hW0Z_psd, hperp, ha_diff⟩

/-! ### 4. Isometric `X⊥` Coordinates and `a22886` Lemma `lem:blocks` (`eq:blocks`) -/

/-- The rank-one positive operator `R = (I + g^2 P_V)^{1/2}` on the `2 × 2` corner. -/
def cornerR (g : ℝ) (V : Vec4) : Mat4 :=
  1 + ((Real.sqrt (1 + g ^ 2) - 1 : ℝ) : ℂ) • vecMulVec V (star V)

def cornerRInv (g : ℝ) (V : Vec4) : Mat4 :=
  1 + (((Real.sqrt (1 + g ^ 2))⁻¹ - 1 : ℝ) : ℂ) • vecMulVec V (star V)

theorem cornerR_herm (g : ℝ) (V : Vec4) : (cornerR g V).IsHermitian := by
  ext p q
  simp only [cornerR, Matrix.add_apply, one_apply, Matrix.smul_apply, vecMulVec_apply, conjTranspose_apply,
    star_add, star_smul, Complex.star_def, Complex.conj_ofReal, star_mul', star_star]
  by_cases hpq : p = q <;> simp [hpq, eq_comm, mul_comm]

theorem cornerRInv_herm (g : ℝ) (V : Vec4) : (cornerRInv g V).IsHermitian := by
  ext p q
  simp only [cornerRInv, Matrix.add_apply, one_apply, Matrix.smul_apply, vecMulVec_apply, conjTranspose_apply,
    star_add, star_smul, Complex.star_def, Complex.conj_ofReal, star_mul', star_star]
  by_cases hpq : p = q <;> simp [hpq, eq_comm, mul_comm]

theorem cornerR_mul_self (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) :
    cornerR g V * cornerR g V = 1 + ((g ^ 2 : ℝ) : ℂ) • vecMulVec V (star V) := by
  have hP2 : vecMulVec V (star V) * vecMulVec V (star V) = vecMulVec V (star V) := by
    ext p q
    simp only [Matrix.mul_apply, vecMulVec_apply]
    calc ∑ r : Fin 2 × Fin 2, V p * star V r * (V r * star V q)
        = (V p * star V q) * (star V ⬝ᵥ V) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = V p * star V q := by rw [hV, mul_one]
  set r := Real.sqrt (1 + g ^ 2)
  have hr2 : r ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  have hr2C : (r : ℂ) ^ 2 = 1 + (g : ℂ) ^ 2 := by exact_mod_cast hr2
  dsimp only [cornerR]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, hP2, smul_smul, add_assoc, ← add_smul]
  congr 2
  push_cast; linear_combination hr2C

theorem cornerR_mul_inv (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) :
    cornerR g V * cornerRInv g V = 1 := by
  have hP2 : vecMulVec V (star V) * vecMulVec V (star V) = vecMulVec V (star V) := by
    ext p q
    simp only [Matrix.mul_apply, vecMulVec_apply]
    calc ∑ r : Fin 2 × Fin 2, V p * star V r * (V r * star V q)
        = (V p * star V q) * (star V ⬝ᵥ V) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = V p * star V q := by rw [hV, mul_one]
  set r := Real.sqrt (1 + g ^ 2)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [cornerR, cornerRInv]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, hP2, smul_smul, add_assoc, ← add_smul]
  have hzero : ((r - 1 : ℝ) : ℂ) + (((r⁻¹ - 1 : ℝ) : ℂ) + ((r⁻¹ - 1 : ℝ) : ℂ) * ((r - 1 : ℝ) : ℂ)) = 0 := by
    push_cast; field_simp [hr_ne]; ring
  rw [hzero, zero_smul, add_zero]

theorem cornerR_mulVec_V (g : ℝ) {V : Vec4} (hV : star V ⬝ᵥ V = 1) :
    cornerR g V *ᵥ V = (Real.sqrt (1 + g ^ 2) : ℂ) • V := by
  rw [cornerR, add_mulVec, one_mulVec, smul_mulVec]
  ext p
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∑ q : Fin 2 × Fin 2, V p * star V q * V q = V p := by
    calc ∑ q : Fin 2 × Fin 2, V p * star V q * V q
        = V p * (star V ⬝ᵥ V) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ = V p := by rw [hV, mul_one]
  rw [h]; push_cast; ring

/-- The unnormalized top vector `X_unnorm = e_{00} + g • liftCorner V`. -/
def topVec (g : ℝ) (V : Vec4) : T × T → ℂ :=
  Pi.single (0, 0) 1 + (g : ℂ) • liftCorner V

/-- Map a corner vector `z ∈ ℂ² ⊗ ℂ²` into `X⊥` via `z ↦ (-g ⟨V, z⟩, 0, z)`. -/
def perpCorner (g : ℝ) (V : Vec4) (z : Vec4) : T × T → ℂ :=
  (-(g : ℂ) * (star V ⬝ᵥ z)) • Pi.single (0, 0) 1 + liftCorner z

/-- Effective corner block `C` of a conditional form `K` in `z ↦ (-g ⟨V, z⟩, 0, z)` coordinates,
so `C = R S R` and `S = R⁻¹ C R⁻¹`. -/
def condCornerC (g : ℝ) (V : Vec4) (K : Big) : Mat4 :=
  Matrix.of fun p q => star (perpCorner g V (Pi.single p 1)) ⬝ᵥ (K *ᵥ perpCorner g V (Pi.single q 1))

def condCornerS (g : ℝ) (V : Vec4) (K : Big) : Mat4 :=
  cornerRInv g V * condCornerC g V K * cornerRInv g V

def condJA' (g : ℝ) (V : Vec4) (K : Big) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun j p =>
    star (Pi.single (0, j.succ) 1) ⬝ᵥ (K *ᵥ perpCorner g V (Pi.single p 1))

def condJB' (g : ℝ) (V : Vec4) (K : Big) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i p =>
    star (Pi.single (i.succ, 0) 1) ⬝ᵥ (K *ᵥ perpCorner g V (Pi.single p 1))

private theorem condCornerC_eval (g : ℝ) (V : Vec4) (K : Big) (z : Vec4) :
    star z ⬝ᵥ (condCornerC g V K *ᵥ z) =
      star (perpCorner g V z) ⬝ᵥ (K *ᵥ perpCorner g V z) := by
  have hlin : perpCorner g V z = ∑ p : Fin 2 × Fin 2, z p • perpCorner g V (Pi.single p 1) := by
    ext ⟨a, b⟩
    simp only [perpCorner, liftCorner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, add_zero, ↓reduceIte, mul_one,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      · simp [Fin.val_zero, hb0]
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha0 (Fin.ext h))
      by_cases hb0 : b = 0
      · subst hb0; simp [ha0]
      · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb0 (Fin.ext h))
        have hne : (a, b) ≠ (0, 0) := fun h => ha0 (congrArg Prod.fst h)
        simp only [hne, ↓reduceIte, mul_zero, zero_add, ha_pos, hb_pos, ↓reduceDIte]
        have hsingle : ∑ p : Fin 2 × Fin 2, z p *
            (if p = (⟨a.val - 1, by omega⟩, ⟨b.val - 1, by omega⟩) then (1 : ℂ) else 0) =
            z (⟨a.val - 1, by omega⟩, ⟨b.val - 1, by omega⟩) := by
          simp
        simpa [Pi.single_apply, eq_comm] using hsingle.symm
  rw [hlin, mulVec_sum, dotProduct_sum]
  simp_rw [mulVec_smul, dotProduct_smul, star_sum, sum_dotProduct, star_smul, smul_dotProduct,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [condCornerC, of_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem exists_unit_neg_norm (z : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ (w * z).re = -‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨-(star z / (‖z‖ : ℂ)), ?_, ?_⟩
    · simp [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz),
        div_self (norm_ne_zero_iff.mpr hz)]
    · have h1 : -(star z / (‖z‖ : ℂ)) * z = -(‖z‖ : ℂ) := by
        rw [neg_mul, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq,
          Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      rw [h1, Complex.neg_re, Complex.ofReal_re]

set_option maxHeartbeats 1200000 in
/-- `a22886` Lemma `lem:blocks` (`eq:blocks`): complete conditional block inequalities! -/
theorem lem_blocks {g : ℝ} (hg : 0 ≤ g) {V : Vec4} (hV : star V ⬝ᵥ V = 1)
    {K : Big} (hK : Conditional (topVec g V) K) :
    let A := blkA K
    let B := blkB K
    let H := blkH K
    let S := condCornerS g V K
    let JA' := condJA' g V K
    let JB' := condJB' g V K
    let b := A.trace.re + B.trace.re
    let U0 := Real.sqrt (A.trace.re * B.trace.re)
    let c := S.trace.re
    let s := (star V ⬝ᵥ (S *ᵥ V)).re
    let h := Real.sqrt (frobSq H)
    let z := 2 * g * U0
    let τ := c + g ^ 2 * s + z
    A.PosSemidef ∧ B.PosSemidef ∧
    0 ≤ z ∧ z ≤ g * b ∧ s ≤ c ∧
    2 * g * h ≤ τ ∧
    (∑ j : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JA' j p‖ ^ 2) +
      (∑ i : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JB' i p‖ ^ 2) ≤ b * (τ + 2 * g * h) ∧
    frobSq S ≤ τ ^ 2 - z * (1 + g ^ 2) * s - g ^ 2 * (2 + g ^ 2) * s ^ 2 := by
  intro A B H S JA' JB' b U0 c s h z τ
  have hR_herm := cornerR_herm g V
  have hRi_herm := cornerRInv_herm g V
  have hRRi := cornerR_mul_inv g hV
  have hRiR : cornerRInv g V * cornerR g V = 1 := mul_eq_one_comm.mp hRRi
  have hR2 := cornerR_mul_self g hV
  let C := condCornerC g V K
  have hC_herm : C.IsHermitian := by
    ext p q
    simp only [C, condCornerC, conjTranspose_apply, of_apply]
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    have hKtr : star (K t r) = K r t := by
      simpa [conjTranspose_apply] using hK.1.apply r t
    rw [hKtr]; ring
  have hC_eq : C = cornerR g V * S * cornerR g V := by
    simp only [S, condCornerS, ← Matrix.mul_assoc, hRRi, Matrix.one_mul]
    rw [Matrix.mul_assoc, hRiR, Matrix.mul_one]
  -- 1. `A ≥ 0`, `B ≥ 0`, `0 ≤ z ≤ g * b`!
  have hA_psd : A.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext j₁ j₂; simpa [A, blkA, conjTranspose_apply] using hK.1.apply (0, j₁.succ) (0, j₂.succ)
    · intro v
      have horth : star (ket (Pi.single 0 1) (liftVec2 v)) ⬝ᵥ topVec g V = 0 := by
        simp [ket, liftVec2, topVec, liftCorner, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_three, Pi.single_apply]
      have hre := hK.2.2 (Pi.single 0 1) (liftVec2 v) horth
      have heq : star v ⬝ᵥ (A *ᵥ v) =
          star (ket (Pi.single 0 1) (liftVec2 v)) ⬝ᵥ (K *ᵥ ket (Pi.single 0 1) (liftVec2 v)) := by
        simp only [dotProduct, mulVec, A, blkA, of_apply, ket, liftVec2, Pi.star_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
        simp [Fin.succ]
      rw [heq]
      exact Complex.nonneg_iff.mpr ⟨hre, (herm_eval_im_zero hK.1 _).symm⟩
  have hB_psd : B.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i₁ i₂; simpa [B, blkB, conjTranspose_apply] using hK.1.apply (i₁.succ, 0) (i₂.succ, 0)
    · intro u
      have horth : star (ket (liftVec2 u) (Pi.single 0 1)) ⬝ᵥ topVec g V = 0 := by
        simp [ket, liftVec2, topVec, liftCorner, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_three, Pi.single_apply]
      have hre := hK.2.2 (liftVec2 u) (Pi.single 0 1) horth
      have heq : star u ⬝ᵥ (B *ᵥ u) =
          star (ket (liftVec2 u) (Pi.single 0 1)) ⬝ᵥ (K *ᵥ ket (liftVec2 u) (Pi.single 0 1)) := by
        simp only [dotProduct, mulVec, B, blkB, of_apply, ket, liftVec2, Pi.star_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
        simp [Fin.succ]
      rw [heq]
      exact Complex.nonneg_iff.mpr ⟨hre, (herm_eval_im_zero hK.1 _).symm⟩
  have htrA_nn : 0 ≤ A.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => by
      have h := (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg (Pi.single j 1))).1
      simpa [dotProduct, mulVec, Pi.single_apply] using h
  have htrB_nn : 0 ≤ B.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      have h := (Complex.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg (Pi.single i 1))).1
      simpa [dotProduct, mulVec, Pi.single_apply] using h
  have hz_nn : 0 ≤ z := by positivity
  have hU0_le : 2 * U0 ≤ b := by
    have hsq : (Real.sqrt A.trace.re - Real.sqrt B.trace.re) ^ 2 ≥ 0 := sq_nonneg _
    dsimp only [U0, b]
    rw [Real.sqrt_mul htrA_nn]
    nlinarith [hsq, Real.sq_sqrt htrA_nn, Real.sq_sqrt htrB_nn]
  have hz_le : z ≤ g * b := by dsimp only [z]; nlinarith
  -- 2. Trace identity `tr C = c + g^2 * s` and `⟨V, C V⟩ = (1 + g^2) * s`!
  have htrC_eq : C.trace.re = c + g ^ 2 * s := by
    have h1 : C.trace = (cornerR g V * cornerR g V * S).trace := by
      rw [hC_eq, trace_mul_cycle, Matrix.mul_assoc]
    rw [h1, hR2, add_mul, Matrix.one_mul, trace_add, smul_mul_assoc, trace_smul, smul_eq_mul]
    have h2 : (vecMulVec V (star V) * S).trace = star V ⬝ᵥ (S *ᵥ V) := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
        Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h2, Complex.add_re, Complex.re_ofReal_mul]
  have hVCV : (star V ⬝ᵥ (C *ᵥ V)).re = (1 + g ^ 2) * s := by
    have h1 : star V ⬝ᵥ (C *ᵥ V) =
        star (cornerR g V *ᵥ V) ⬝ᵥ (S *ᵥ (cornerR g V *ᵥ V)) := by
      rw [hC_eq, ← mulVec_mulVec, ← mulVec_mulVec, star_dot_herm_mulVec hR_herm]
    rw [h1, cornerR_mulVec_V g hV, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity), Complex.re_ofReal_mul]
  -- 3. `s ≤ c`: `I_4 - P_V` is separable in `V⊥`, so `0 ≤ tr(S (I_4 - P_V)) = c - s`!
  have hs_le_c : s ≤ c := by
    -- By `2 × 2` SVD on `Vmat i j = V (i, j)`, write `V = β (u0 ⊗ v0) + γ (u1 ⊗ v1)`!
    let Vmat : Mat2 := Matrix.of fun i j => V (i, j)
    let G : Mat2 := Vmat * Vmatᴴ
    have hG_psd : G.PosSemidef := by
      have h1 : G = (Vmatᴴ)ᴴ * Vmatᴴ := by simp [G]
      rw [h1]; exact posSemidef_conjTranspose_mul_self Vmatᴴ
    let ev := hG_psd.1.eigenvalues
    let UG : Mat2 := hG_psd.1.eigenvectorUnitary
    have hUG1 : UGᴴ * UG = 1 := by simpa [UG, star_eq_conjTranspose] using hG_psd.1.eigenvectorUnitary.property.1
    have hUG2 : UG * UGᴴ = 1 := by simpa [UG, star_eq_conjTranspose] using hG_psd.1.eigenvectorUnitary.property.2
    have htrG : ev 0 + ev 1 = 1 := by
      have h1 : G.trace = 1 := by
        have hV' := hV
        simp only [G, Vmat, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
          of_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply] at hV' ⊢
        linear_combination hV'
      have h2 : G.trace = (ev 0 : ℂ) + (ev 1 : ℂ) := by
        have := hG_psd.1.trace_eq_sum_eigenvalues
        simpa [ev, Fin.sum_univ_two] using this
      have := congrArg Complex.re (h1.symm.trans h2)
      simpa using this.symm
    let β := Real.sqrt (ev 0)
    let γ := Real.sqrt (ev 1)
    have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    have hβ2 : β ^ 2 = ev 0 := Real.sq_sqrt (hG_psd.eigenvalues_nonneg 0)
    have hγ2 : γ ^ 2 = ev 1 := Real.sq_sqrt (hG_psd.eigenvalues_nonneg 1)
    have hβγ1 : β ^ 2 + γ ^ 2 = 1 := by linarith
    -- Construct orthonormal bases `{u0, u1}` and `{v0, v1}` of `ℂ²` such that `V = β (u0 ⊗ v0) + γ (u1 ⊗ v1)`!
    let u0 : Vec2 := UG.col 0
    let u1 : Vec2 := UG.col 1
    have hu_dot (i j : Fin 2) : star (UG.col i) ⬝ᵥ UG.col j = if i = j then 1 else 0 := by
      have := congrArg (fun M : Mat2 => M i j) hUG1
      simpa [Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, one_apply] using this
    let w : Fin 2 → Vec2 := fun k => Vmatᵀ *ᵥ star (UG.col k)
    have hw_dot (i j : Fin 2) : star (w i) ⬝ᵥ w j = if i = j then (ev i : ℂ) else 0 := by
      have h1 : star (w i) ⬝ᵥ w j = star (UG.col j) ⬝ᵥ (G *ᵥ UG.col i) := by
        simp only [w, G, dotProduct, mulVec, Matrix.mul_apply, transpose_apply, conjTranspose_apply,
          col_apply, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      have heig_i : G *ᵥ UG.col i = (ev i : ℂ) • UG.col i := by
        simpa [UG, ev] using hG_psd.1.mulVec_eigenvectorBasis i
      rw [h1, heig_i, dotProduct_smul, hu_dot j i, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hv_ex : ∃ v0 v1 : Vec2,
        star v0 ⬝ᵥ v0 = 1 ∧ star v1 ⬝ᵥ v1 = 1 ∧ star v0 ⬝ᵥ v1 = 0 ∧
        (β : ℂ) • v0 = w 0 ∧ (γ : ℂ) • v1 = w 1 := by
      have make_orth (x : Vec2) (hx : star x ⬝ᵥ x = 1) :
          ∃ y : Vec2, star y ⬝ᵥ y = 1 ∧ star x ⬝ᵥ y = 0 := by
        refine ⟨![-star (x 1), star (x 0)], ?_, ?_⟩
        · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, star_neg, star_star, neg_mul, mul_neg, neg_neg]
          simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at hx
          linear_combination hx
        · simp [dotProduct, Fin.sum_univ_two]; ring
      by_cases hβz : β = 0
      · have hγ_pos : 0 < γ := by nlinarith
        let v1 : Vec2 := (γ⁻¹ : ℝ) • w 1
        have hv1 : star v1 ⬝ᵥ v1 = 1 := by
          simp only [v1, star_smul, smul_dotProduct, dotProduct_smul, hw_dot 1 1, ↓reduceIte,
            Complex.real_smul, star_trivial]
          have : ((γ⁻¹ : ℝ) : ℂ) * (((γ⁻¹ : ℝ) : ℂ) * (ev 1 : ℂ)) = (((γ⁻¹) ^ 2 * ev 1 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, inv_pow, hγ2, inv_mul_cancel₀ (by nlinarith : ev 1 ≠ 0), Complex.ofReal_one]
        obtain ⟨v0, hv0, hv10⟩ := make_orth v1 hv1
        have hv01 : star v0 ⬝ᵥ v1 = 0 := dot_star_symm hv10
        have hw0 : w 0 = 0 := by
          apply dotProduct_star_self_eq_zero.mp
          rw [hw_dot 0 0, if_pos rfl, ← hβ2, hβz]; simp
        have hγv1 : (γ : ℂ) • v1 = w 1 := by
          ext t
          simp only [v1, Pi.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc]
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hγ_pos.ne', Complex.ofReal_one, one_mul]
        exact ⟨v0, v1, hv0, hv1, hv01, by simp [hβz, hw0], hγv1⟩
      · have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
        let v0 : Vec2 := (β⁻¹ : ℝ) • w 0
        have hv0 : star v0 ⬝ᵥ v0 = 1 := by
          simp only [v0, star_smul, smul_dotProduct, dotProduct_smul, hw_dot 0 0, ↓reduceIte,
            Complex.real_smul, star_trivial]
          have : ((β⁻¹ : ℝ) : ℂ) * (((β⁻¹ : ℝ) : ℂ) * (ev 0 : ℂ)) = (((β⁻¹) ^ 2 * ev 0 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, inv_pow, hβ2, inv_mul_cancel₀ (by nlinarith : ev 0 ≠ 0), Complex.ofReal_one]
        have hβv0 : (β : ℂ) • v0 = w 0 := by
          ext t
          simp only [v0, Pi.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc]
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hβ_pos.ne', Complex.ofReal_one, one_mul]
        by_cases hγz : γ = 0
        · obtain ⟨v1, hv1, hv01⟩ := make_orth v0 hv0
          have hw1 : w 1 = 0 := by
            apply dotProduct_star_self_eq_zero.mp
            rw [hw_dot 1 1, if_pos rfl, ← hγ2, hγz]; simp
          exact ⟨v0, v1, hv0, hv1, hv01, hβv0, by simp [hγz, hw1]⟩
        · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
          let v1 : Vec2 := (γ⁻¹ : ℝ) • w 1
          have hv1 : star v1 ⬝ᵥ v1 = 1 := by
            simp only [v1, star_smul, smul_dotProduct, dotProduct_smul, hw_dot 1 1, ↓reduceIte,
              Complex.real_smul, star_trivial]
            have : ((γ⁻¹ : ℝ) : ℂ) * (((γ⁻¹ : ℝ) : ℂ) * (ev 1 : ℂ)) = (((γ⁻¹) ^ 2 * ev 1 : ℝ) : ℂ) := by
              push_cast; ring
            rw [this, inv_pow, hγ2, inv_mul_cancel₀ (by nlinarith : ev 1 ≠ 0), Complex.ofReal_one]
          have hv01 : star v0 ⬝ᵥ v1 = 0 := by
            simp [v0, v1, star_smul, smul_dotProduct, dotProduct_smul, hw_dot 0 1]
          have hγv1 : (γ : ℂ) • v1 = w 1 := by
            ext t
            simp only [v1, Pi.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc]
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hγ_pos.ne', Complex.ofReal_one, one_mul]
          exact ⟨v0, v1, hv0, hv1, hv01, hβv0, hγv1⟩
    obtain ⟨v0, v1, hv0, hv1, hv01, hβv0, hγv1⟩ := hv_ex
    have hV_eq : V = (β : ℂ) • ket22 u0 v0 + (γ : ℂ) • ket22 u1 v1 := by
      ext ⟨r, t⟩
      have hreconst : (UG * (UGᴴ * Vmat)) r t = Vmat r t := by
        rw [← Matrix.mul_assoc, hUG2, Matrix.one_mul]
      have hsum : (UG * (UGᴴ * Vmat)) r t = u0 r * w 0 t + u1 r * w 1 t := by
        simp only [Matrix.mul_apply, conjTranspose_apply, u0, u1, w, col_apply, mulVec, dotProduct,
          transpose_apply, Pi.star_apply, Fin.sum_univ_two]; ring
      rw [show V (r, t) = Vmat r t from rfl, ← hreconst, hsum, ← hβv0, ← hγv1]
      simp [ket22]; ring
    -- Build the 6 product vectors orthogonal to `V` in the corner: `e01, e10`, and 4 phase vectors!
    let e00 := ket22 u0 v0
    let e01 := ket22 u0 v1
    let e10 := ket22 u1 v0
    let e11 := ket22 u1 v1
    let w4 (k : Fin 4) : ℂ := match k with | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I
    let rβ := Real.sqrt β
    let rγ := Real.sqrt γ
    let xu (k : Fin 4) : Vec2 := (rγ : ℂ) • u0 + ((rβ : ℂ) * w4 k) • u1
    let yv (k : Fin 4) : Vec2 := (rγ : ℂ) • v0 - ((rβ : ℂ) * star (w4 k)) • v1
    -- Any corner vector `z` orthogonal to `V` satisfies `⟨z, S z⟩ = ⟨z, C z⟩ = ⟨liftCorner z, K (liftCorner z)⟩`!
    have hS_orth (z : Vec4) (hzV : star z ⬝ᵥ V = 0) :
        star z ⬝ᵥ (S *ᵥ z) = star (liftCorner z) ⬝ᵥ (K *ᵥ liftCorner z) := by
      have hRi_z : cornerRInv g V *ᵥ z = z := by
        rw [cornerRInv, add_mulVec, one_mulVec, smul_mulVec]
        ext p
        simp only [mulVec, dotProduct, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hVz : star V ⬝ᵥ z = 0 := by
          have := congrArg star hzV; simpa [dotProduct, star_mul', mul_comm] using this
        have h0 : ∑ q : Fin 2 × Fin 2, V p * star V q * z q = 0 := by
          calc ∑ q : Fin 2 × Fin 2, V p * star V q * z q
              = V p * (star V ⬝ᵥ z) := by
                simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
            _ = 0 := by rw [hVz, mul_zero]
        rw [h0, mul_zero, add_zero]
      have h1 : star z ⬝ᵥ (S *ᵥ z) = star z ⬝ᵥ (C *ᵥ z) := by
        dsimp only [S, condCornerS]
        rw [← mulVec_mulVec, ← mulVec_mulVec, hRi_z, star_dot_herm_mulVec hRi_herm, hRi_z]
      rw [h1, condCornerC_eval]
      have hVz : star V ⬝ᵥ z = 0 := by
        have := congrArg star hzV; simpa [dotProduct, star_mul', mul_comm] using this
      simp [perpCorner, hVz]
    have hprod_S_nn (a_v b_v : Vec2) (horth : star (ket22 a_v b_v) ⬝ᵥ V = 0) :
        0 ≤ (star (ket22 a_v b_v) ⬝ᵥ (S *ᵥ ket22 a_v b_v)).re := by
      rw [hS_orth _ horth]
      have htop : star (ket (liftVec2 a_v) (liftVec2 b_v)) ⬝ᵥ topVec g V = 0 := by
        have heq : star (ket (liftVec2 a_v) (liftVec2 b_v)) ⬝ᵥ topVec g V =
            (g : ℂ) * (star (ket22 a_v b_v) ⬝ᵥ V) := by
          simp only [ket, ket22, liftVec2, topVec, liftCorner, dotProduct, Pi.star_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fintype.sum_prod_type,
            Fin.sum_univ_three, Fin.sum_univ_two]
          simp [Fin.succ]; ring
        rw [heq, horth, mul_zero]
      have hkl : liftCorner (ket22 a_v b_v) = ket (liftVec2 a_v) (liftVec2 b_v) := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [liftCorner, ket22, ket, liftVec2]
      rw [hkl]
      exact hK.2.2 (liftVec2 a_v) (liftVec2 b_v) htop
    have hdot_ket (a1 a2 b1 b2 : Vec2) :
        star (ket22 a1 b1) ⬝ᵥ ket22 a2 b2 = (star a1 ⬝ᵥ a2) * (star b1 ⬝ᵥ b2) := by
      simp only [ket22, dotProduct, Pi.star_apply, Fintype.sum_prod_type, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hu00 : star u0 ⬝ᵥ u0 = 1 := by simpa [u0] using hu_dot 0 0
    have hu11 : star u1 ⬝ᵥ u1 = 1 := by simpa [u1] using hu_dot 1 1
    have hu01 : star u0 ⬝ᵥ u1 = 0 := by simpa [u0, u1] using hu_dot 0 1
    have hu10 : star u1 ⬝ᵥ u0 = 0 := by simpa [u0, u1] using hu_dot 1 0
    have hv10 : star v1 ⬝ᵥ v0 = 0 := by
      have := congrArg star hv01; simpa [dotProduct, star_mul', mul_comm] using this
    have he01_orth : star e01 ⬝ᵥ V = 0 := by
      rw [hV_eq, dotProduct_add, dotProduct_smul, dotProduct_smul]
      simp [e01, hdot_ket, hu00, hu01, hv10, hv1]
    have he10_orth : star e10 ⬝ᵥ V = 0 := by
      rw [hV_eq, dotProduct_add, dotProduct_smul, dotProduct_smul]
      simp [e10, hdot_ket, hu10, hu11, hv0, hv01]
    have hxy_orth (k : Fin 4) : star (ket22 (xu k) (yv k)) ⬝ᵥ V = 0 := by
      rw [hV_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, hdot_ket, hdot_ket]
      have hx0 : star (xu k) ⬝ᵥ u0 = (rγ : ℂ) := by
        simp [xu, star_add, star_smul, add_dotProduct, smul_dotProduct, hu00, hu10, Complex.star_def]
      have hx1 : star (xu k) ⬝ᵥ u1 = (rβ : ℂ) * star (w4 k) := by
        simp [xu, star_add, star_smul, add_dotProduct, smul_dotProduct, hu01, hu11,
          Complex.star_def, star_mul']
      have hy0 : star (yv k) ⬝ᵥ v0 = (rγ : ℂ) := by
        simp [yv, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hv0, hv10, Complex.star_def]
      have hy1 : star (yv k) ⬝ᵥ v1 = -((rβ : ℂ) * w4 k) := by
        simp [yv, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hv01, hv1,
          Complex.star_def, star_mul']
      have hw1 : star (w4 k) * w4 k = 1 := by
        fin_cases k <;> simp [w4, Complex.star_def, Complex.I_mul_I]
      rw [hx0, hx1, hy0, hy1]
      have hrβ2 : (rβ : ℂ) * (rβ : ℂ) = (β : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hβ0]
      have hrγ2 : (rγ : ℂ) * (rγ : ℂ) = (γ : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hγ0]
      simp only [smul_eq_mul]
      calc (β : ℂ) * ((rγ : ℂ) * (rγ : ℂ)) + (γ : ℂ) * ((rβ : ℂ) * star (w4 k) * -((rβ : ℂ) * w4 k))
          = (β : ℂ) * ((rγ : ℂ) * (rγ : ℂ)) - (γ : ℂ) * ((rβ : ℂ) * (rβ : ℂ)) * (star (w4 k) * w4 k) := by ring
        _ = 0 := by rw [hrγ2, hrβ2, hw1]; ring
    -- Sum of the 6 nonnegative expectations equals `c - s`!
    have hnn_e01 := hprod_S_nn u0 v1 he01_orth
    have hnn_e10 := hprod_S_nn u1 v0 he10_orth
    have hnn_xy (k : Fin 4) := hprod_S_nn (xu k) (yv k) (hxy_orth k)
    have h1mβγ : 0 ≤ 1 - β * γ := by nlinarith [sq_nonneg (β - γ), hβγ1]
    -- Show `4 * (c - s) = ∑ k, ⟨xu k ⊗ yv k, S (xu k ⊗ yv k)⟩ + 4*(1-βγ)*(⟨e01, S e01⟩ + ⟨e10, S e10⟩)`!
    let Vperp : Vec4 := (γ : ℂ) • e00 - (β : ℂ) • e11
    have hbasis_tr : c - s = (star Vperp ⬝ᵥ (S *ᵥ Vperp)).re +
        (star e01 ⬝ᵥ (S *ᵥ e01)).re + (star e10 ⬝ᵥ (S *ᵥ e10)).re := by
      -- `{V, Vperp, e01, e10}` is an orthonormal basis of `ℂ² ⊗ ℂ²`!
      let UB : Mat4 := Matrix.of fun p q =>
        match q with | (0, 0) => V p | (0, 1) => Vperp p | (1, 0) => e01 p | (1, 1) => e10 p
      have hdot_VVp : star V ⬝ᵥ Vperp = 0 := by
        rw [hV_eq]; dsimp only [Vperp, e00, e11]
        simp [star_add, star_smul, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          hdot_ket, hu00, hu01, hu10, hu11, hv0, hv01, hv10, hv1, Complex.star_def]; ring
      have hdot_VpVp : star Vperp ⬝ᵥ Vperp = 1 := by
        dsimp only [Vperp, e00, e11]
        simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, hdot_ket, hu00, hu01, hu10, hu11, hv0, hv01, hv10, hv1,
          Complex.star_def, Complex.conj_ofReal, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub,
          mul_neg, sub_neg_eq_add]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          add_comm, hβγ1, Complex.ofReal_one]
      have hdot_Vp01 : star Vperp ⬝ᵥ e01 = 0 := by
        dsimp only [Vperp, e00, e11, e01]
        simp [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hdot_ket, hu00, hu10, hv01, hv1]
      have hdot_Vp10 : star Vperp ⬝ᵥ e10 = 0 := by
        dsimp only [Vperp, e00, e11, e10]
        simp [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hdot_ket, hu01, hu11, hv0, hv10]
      have hUB1 : UBᴴ * UB = 1 := by
        ext p q
        fin_cases p <;> fin_cases q <;>
          simp only [UB, Matrix.mul_apply, conjTranspose_apply, of_apply, one_apply,
            ↓reduceIte, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_false, and_true]
        · exact hV
        · exact hdot_VVp
        · exact dot_star_symm he01_orth
        · exact dot_star_symm he10_orth
        · exact dot_star_symm hdot_VVp
        · exact hdot_VpVp
        · exact hdot_Vp01
        · exact hdot_Vp10
        · exact he01_orth
        · exact dot_star_symm hdot_Vp01
        · change star e01 ⬝ᵥ e01 = 1; simp only [e01, hdot_ket, hu00, hv1, mul_one]
        · change star e01 ⬝ᵥ e10 = 0; simp only [e01, e10, hdot_ket, hu01, hv10, mul_zero]
        · exact he10_orth
        · exact dot_star_symm hdot_Vp10
        · change star e10 ⬝ᵥ e01 = 0; simp only [e10, e01, hdot_ket, hu10, hv01, mul_zero]
        · change star e10 ⬝ᵥ e10 = 1; simp only [e10, hdot_ket, hu11, hv0, mul_one]
      have hUB2 : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUB1
      have htrU : (UBᴴ * S * UB).trace.re = c := by
        rw [trace_mul_cycle, hUB2, Matrix.one_mul]
      have hcol (q : Fin 2 × Fin 2) (v : Vec4) (hv : ∀ p, UB p q = v p) :
          ((UBᴴ * S * UB) q q).re = (star v ⬝ᵥ (S *ᵥ v)).re := by
        congr 1
        simp only [Matrix.mul_apply, conjTranspose_apply, hv, dotProduct, mulVec, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul, mul_assoc]
        try rw [Finset.sum_comm]
        try exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [← htrU]
      simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re]
      rw [hcol (0, 0) V (fun _ => rfl), hcol (0, 1) Vperp (fun _ => rfl),
        hcol (1, 0) e01 (fun _ => rfl), hcol (1, 1) e10 (fun _ => rfl)]
      dsimp only [s]; ring
    have h4avg : (∑ k : Fin 4, (star (ket22 (xu k) (yv k)) ⬝ᵥ (S *ᵥ ket22 (xu k) (yv k))).re) =
        4 * ((star Vperp ⬝ᵥ (S *ᵥ Vperp)).re +
          β * γ * ((star e01 ⬝ᵥ (S *ᵥ e01)).re + (star e10 ⬝ᵥ (S *ᵥ e10)).re)) := by
      have hdecomp (k : Fin 4) : ket22 (xu k) (yv k) =
          Vperp + (((rβ * rγ : ℝ) : ℂ) * w4 k) • e10 - (((rβ * rγ : ℝ) : ℂ) * star (w4 k)) • e01 := by
        ext ⟨i, j⟩
        have hrβ2 : (rβ : ℂ) * (rβ : ℂ) = (β : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hβ0]
        have hrγ2 : (rγ : ℂ) * (rγ : ℂ) = (γ : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hγ0]
        have hw1 : w4 k * star (w4 k) = 1 := by
          fin_cases k <;> simp [w4, Complex.star_def, Complex.I_mul_I]
        simp only [ket22, xu, yv, Vperp, e00, e01, e10, e11, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        push_cast
        linear_combination (u0 i * v0 j) * hrγ2 - (u1 i * v1 j * (w4 k * star (w4 k))) * hrβ2 -
          (u1 i * v1 j * (β : ℂ)) * hw1
      have h4_complex : ∑ k : Fin 4, star (ket22 (xu k) (yv k)) ⬝ᵥ (S *ᵥ ket22 (xu k) (yv k)) =
          4 * (star Vperp ⬝ᵥ (S *ᵥ Vperp) +
            ((β * γ : ℝ) : ℂ) * (star e01 ⬝ᵥ (S *ᵥ e01) + star e10 ⬝ᵥ (S *ᵥ e10))) := by
        simp_rw [hdecomp]
        have hrβγ2 : ((rβ * rγ : ℝ) : ℂ) ^ 2 = ((β * γ : ℝ) : ℂ) := by
          rw [sq, ← Complex.ofReal_mul, show (rβ * rγ) * (rβ * rγ) = rβ ^ 2 * rγ ^ 2 by ring,
            Real.sq_sqrt hβ0, Real.sq_sqrt hγ0]
        simp only [Fin.sum_univ_four, w4, Complex.star_def, map_mul, map_neg, map_one,
          Complex.conj_I, Complex.conj_ofReal,
          mul_one, mul_neg, neg_neg, neg_smul, one_smul,
          mulVec_add, mulVec_sub, mulVec_smul, star_add, star_sub, star_smul,
          add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring_nf
        simp only [Complex.I_sq, hrβγ2]
        ring
      have hre := congrArg Complex.re h4_complex
      rw [Complex.re_sum] at hre
      rw [hre]
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re,
        Complex.re_ofReal_mul, Complex.add_re]
    have hsum4_nn : 0 ≤ ∑ k : Fin 4, (star (ket22 (xu k) (yv k)) ⬝ᵥ (S *ᵥ ket22 (xu k) (yv k))).re :=
      Finset.sum_nonneg fun k _ => hnn_xy k
    nlinarith only [hbasis_tr, h4avg, hsum4_nn, h1mβγ, hnn_e01, hnn_e10]
  -- 4. Product-vector test on `y = u ⊗ v`: proves `E` and `E'` are `BlockPos22`, plus arm-corner bounds!
  have hprod_core (u v : Vec2) :
      let a_v := (star v ⬝ᵥ (A *ᵥ v)).re
      let d_u := (star u ⬝ᵥ (B *ᵥ u)).re
      let D_uv := (g : ℂ) * (star V ⬝ᵥ ket22 u v)
      let H_uv := star u ⬝ᵥ (H *ᵥ v)
      let C_uv := (star (ket22 u v) ⬝ᵥ (C *ᵥ ket22 u v)).re
      let j1 := star v ⬝ᵥ (JA' *ᵥ ket22 u v)
      let j2 := star u ⬝ᵥ (JB' *ᵥ ket22 u v)
      2 * ‖D_uv‖ * ‖H_uv‖ ≤ C_uv + 2 * ‖D_uv‖ * Real.sqrt (a_v * d_u) ∧
      ‖j1‖ ^ 2 ≤ a_v * (C_uv + 2 * ‖D_uv‖ * Real.sqrt (a_v * d_u) + 2 * ‖D_uv‖ * ‖H_uv‖) ∧
      ‖j2‖ ^ 2 ≤ d_u * (C_uv + 2 * ‖D_uv‖ * Real.sqrt (a_v * d_u) + 2 * ‖D_uv‖ * ‖H_uv‖) := by
    intro a_v d_u D_uv H_uv C_uv j1 j2
    have ha_nn : 0 ≤ a_v := (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg v)).1
    have hd_nn : 0 ≤ d_u := (Complex.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg u)).1
    -- For any scalars `ξ, η : ℂ` with `ξ * η = -D_uv`, `(ξ, u) ⊗ (η, v)` is orthogonal to `topVec g V`!
    have htest (ξ η : ℂ) (hξη : ξ * η = -D_uv) :
        0 ≤ C_uv + a_v * ‖ξ‖ ^ 2 + d_u * ‖η‖ ^ 2 +
          2 * (ξ * star η * H_uv + star ξ * j1 + star η * j2).re := by
      let x3 : Wick.C := ξ • Pi.single 0 1 + liftVec2 u
      let y3 : Wick.C := η • Pi.single 0 1 + liftVec2 v
      have horth : star (ket x3 y3) ⬝ᵥ topVec g V = 0 := by
        have h1 : star (ket x3 y3) ⬝ᵥ topVec g V = star (ξ * η) + (g : ℂ) * (star (ket22 u v) ⬝ᵥ V) := by
          simp only [ket, ket22, x3, y3, liftVec2, topVec, liftCorner, dotProduct, Pi.star_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fintype.sum_prod_type,
            Fin.sum_univ_three, Fin.sum_univ_two, star_mul']
          simp [Fin.succ]; ring
        have h2 : star D_uv = (g : ℂ) * (star (ket22 u v) ⬝ᵥ V) := by
          dsimp only [D_uv]
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
          have h3 : star (star V ⬝ᵥ ket22 u v) = star (ket22 u v) ⬝ᵥ V := by
            simp [dotProduct, star_mul', mul_comm]
          rw [h3]
        rw [h1, hξη, star_neg, h2]; ring
      have hre := hK.2.2 x3 y3 horth
      have hket_eq : ket x3 y3 =
          perpCorner g V (ket22 u v) + ξ • liftArmA v + η • liftArmB u := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          (simp [ket, x3, y3, liftVec2, perpCorner, liftCorner, liftArmA, liftArmB, ket22,
            Fin.ext_iff]; (try rw [hξη]); (try dsimp only [D_uv]); try ring)
      have hexp : (star (ket x3 y3) ⬝ᵥ (K *ᵥ ket x3 y3)).re =
          C_uv + a_v * ‖ξ‖ ^ 2 + d_u * ‖η‖ ^ 2 +
            2 * (ξ * star η * H_uv + star ξ * j1 + star η * j2).re := by
        rw [hket_eq]
        -- Expand quadratic form of `p + ξ • a + η • b` using `K.IsHermitian`!
        let p := perpCorner g V (ket22 u v)
        let la := liftArmA v
        let lb := liftArmB u
        have hpp : (star p ⬝ᵥ (K *ᵥ p)).re = C_uv := by
          dsimp only [C_uv, p]; rw [condCornerC_eval]
        have haa : (star la ⬝ᵥ (K *ᵥ la)).re = a_v := by
          congr 1
          simp only [la, liftArmA, A, blkA, of_apply, dotProduct, mulVec, Pi.star_apply,
            Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [Fin.succ]
        have hbb : (star lb ⬝ᵥ (K *ᵥ lb)).re = d_u := by
          congr 1
          simp only [lb, liftArmB, B, blkB, of_apply, dotProduct, mulVec, Pi.star_apply,
            Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [Fin.succ]
        have hba : star lb ⬝ᵥ (K *ᵥ la) = H_uv := by
          simp only [la, lb, liftArmA, liftArmB, H_uv, H, blkH, of_apply, dotProduct, mulVec,
            Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [Fin.succ]
        have hap : star la ⬝ᵥ (K *ᵥ p) = j1 := by
          simp only [la, p, liftArmA, j1, JA', condJA', of_apply, perpCorner, liftCorner,
            dotProduct, mulVec, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [Fin.succ]; ring
        have hbp : star lb ⬝ᵥ (K *ᵥ p) = j2 := by
          simp only [lb, p, liftArmB, j2, JB', condJB', of_apply, perpCorner, liftCorner,
            dotProduct, mulVec, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [Fin.succ]; ring
        have hsym (w1 w2 : T × T → ℂ) : star w2 ⬝ᵥ (K *ᵥ w1) = star (star w1 ⬝ᵥ (K *ᵥ w2)) := by
          simpa [Three.qform, Complex.star_def] using qform_herm hK.1 w1 w2
        have hre_add (z1 : ℂ) : (z1 + star z1).re = 2 * z1.re := by
          rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
        have hq : star (p + ξ • la + η • lb) ⬝ᵥ (K *ᵥ (p + ξ • la + η • lb)) =
            star p ⬝ᵥ (K *ᵥ p) + (star ξ * ξ) * (star la ⬝ᵥ (K *ᵥ la)) +
            (star η * η) * (star lb ⬝ᵥ (K *ᵥ lb)) +
            ((ξ * star η * (star lb ⬝ᵥ (K *ᵥ la))) + star (ξ * star η * (star lb ⬝ᵥ (K *ᵥ la)))) +
            ((star ξ * (star la ⬝ᵥ (K *ᵥ p))) + star (star ξ * (star la ⬝ᵥ (K *ᵥ p)))) +
            ((star η * (star lb ⬝ᵥ (K *ᵥ p))) + star (star η * (star lb ⬝ᵥ (K *ᵥ p)))) := by
          simp only [mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, star_mul', star_star]
          rw [hsym lb la, hsym la p, hsym lb p]
          ring
        rw [hq]
        simp only [Complex.add_re, hre_add, hpp, hba, hap, hbp]
        have hξn : ((star ξ * ξ) * (star la ⬝ᵥ (K *ᵥ la))).re = a_v * ‖ξ‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul, haa]; ring
        have hηn : ((star η * η) * (star lb ⬝ᵥ (K *ᵥ lb))).re = d_u * ‖η‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul, hbb]; ring
        rw [hξn, hηn]; ring
      linarith
    -- Averaging `(ξ, η)` and `(-ξ, -η)` eliminates `j1, j2`:
    have htest_even (ξ η : ℂ) (hξη : ξ * η = -D_uv) :
        0 ≤ C_uv + a_v * ‖ξ‖ ^ 2 + d_u * ‖η‖ ^ 2 + 2 * (ξ * star η * H_uv).re := by
      have h1 := htest ξ η hξη
      have h2 := htest (-ξ) (-η) (by simp [hξη])
      have hre : ((-ξ) * star (-η) * H_uv + star (-ξ) * j1 + star (-η) * j2).re =
          (ξ * star η * H_uv - star ξ * j1 - star η * j2).re := by
        congr 1; simp only [star_neg]; ring
      rw [norm_neg, norm_neg, hre] at h2
      simp only [Complex.add_re, Complex.sub_re] at h1 h2
      linarith
    -- Helper: for any `a' > 0, d' > 0` with `a_v ≤ a'`, `d_u ≤ d'`, prove the 3 bounds with `a', d'`!
    have hpos_eps (a' d' : ℝ) (ha' : 0 < a') (hd' : 0 < d') (hleA : a_v ≤ a') (hleD : d_u ≤ d') :
        2 * ‖D_uv‖ * ‖H_uv‖ ≤ C_uv + 2 * ‖D_uv‖ * Real.sqrt (a' * d') ∧
        ‖j1‖ ^ 2 ≤ a' * (C_uv + 2 * ‖D_uv‖ * Real.sqrt (a' * d') + 2 * ‖D_uv‖ * ‖H_uv‖) ∧
        ‖j2‖ ^ 2 ≤ d' * (C_uv + 2 * ‖D_uv‖ * Real.sqrt (a' * d') + 2 * ‖D_uv‖ * ‖H_uv‖) := by
      have htest' (ξ η : ℂ) (hξη : ξ * η = -D_uv) :
          0 ≤ C_uv + a' * ‖ξ‖ ^ 2 + d' * ‖η‖ ^ 2 +
            2 * (ξ * star η * H_uv + star ξ * j1 + star η * j2).re := by
        have h := htest ξ η hξη
        nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖η‖]
      have htest_even' (ξ η : ℂ) (hξη : ξ * η = -D_uv) :
          0 ≤ C_uv + a' * ‖ξ‖ ^ 2 + d' * ‖η‖ ^ 2 + 2 * (ξ * star η * H_uv).re := by
        have h := htest_even ξ η hξη
        nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖η‖]
      by_cases hD0 : D_uv = 0
      · -- At `D_uv = 0`: `2 * ‖D_uv‖ * ‖H_uv‖ = 0 ≤ C_uv`; set `η = 0` for `j1` and `ξ = 0` for `j2`!
        have hC_nn : 0 ≤ C_uv := by
          have h := htest_even' 0 0 (by simp [hD0]); simpa using h
        have hj1 : ‖j1‖ ^ 2 ≤ a' * C_uv := by
          by_cases hj : j1 = 0
          · simp [hj]; positivity
          · let r := ‖j1‖ / a'
            let ξ : ℂ := -((r : ℂ) * j1 / (‖j1‖ : ℂ))
            have hξ_norm : ‖ξ‖ = r := by
              simp only [ξ, norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (norm_pos_iff.mpr hj)]
              rw [abs_of_pos (div_pos (norm_pos_iff.mpr hj) ha')]
              dsimp only [r]; field_simp [norm_ne_zero_iff.mpr hj, ha'.ne']
            have hξ_re : (star ξ * j1).re = -r * ‖j1‖ := by
              have h1 : star ξ * j1 = -((r : ℂ) * (star j1 * j1) / (‖j1‖ : ℂ)) := by
                dsimp only [ξ]; simp [star_div₀, star_mul', Complex.star_def]; ring
              rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq,
                Complex.ofReal_mul, mul_div_assoc,
                mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj))]
              rw [← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]; ring
            have h := htest' ξ 0 (by simp [hD0])
            simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, add_zero, zero_add, star_zero, zero_mul, hξ_norm, hξ_re] at h
            have hmul : a' * (C_uv + a' * r ^ 2 + 2 * (-r * ‖j1‖)) = a' * C_uv - ‖j1‖ ^ 2 := by
              dsimp only [r]; field_simp [ha'.ne']; ring
            nlinarith only [h, hmul, ha']
        have hj2 : ‖j2‖ ^ 2 ≤ d' * C_uv := by
          by_cases hj : j2 = 0
          · simp [hj]; positivity
          · let r := ‖j2‖ / d'
            let η : ℂ := -((r : ℂ) * j2 / (‖j2‖ : ℂ))
            have hη_norm : ‖η‖ = r := by
              simp only [η, norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (norm_pos_iff.mpr hj)]
              rw [abs_of_pos (div_pos (norm_pos_iff.mpr hj) hd')]
              dsimp only [r]; field_simp [norm_ne_zero_iff.mpr hj, hd'.ne']
            have hη_re : (star η * j2).re = -r * ‖j2‖ := by
              have h1 : star η * j2 = -((r : ℂ) * (star j2 * j2) / (‖j2‖ : ℂ)) := by
                dsimp only [η]; simp [star_div₀, star_mul', Complex.star_def]; ring
              rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq,
                Complex.ofReal_mul, mul_div_assoc,
                mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj))]
              rw [← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]; ring
            have h := htest' 0 η (by simp [hD0])
            simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, add_zero, zero_add, star_zero, zero_mul, hη_norm, hη_re] at h
            have hmul : d' * (C_uv + d' * r ^ 2 + 2 * (-r * ‖j2‖)) = d' * C_uv - ‖j2‖ ^ 2 := by
              dsimp only [r]; field_simp [hd'.ne']; ring
            nlinarith only [h, hmul, hd']
        simpa [hD0] using ⟨hC_nn, hj1, hj2⟩
      · -- `D_uv ≠ 0`: put `l = ‖D_uv‖ * √(a' d') > 0`!
        have hD_pos : 0 < ‖D_uv‖ := norm_pos_iff.mpr hD0
        let l := ‖D_uv‖ * Real.sqrt (a' * d')
        have hl_pos : 0 < l := by positivity
        let rA := Real.sqrt (l / a')
        let rD := Real.sqrt (l / d')
        have hrA_pos : 0 < rA := Real.sqrt_pos.mpr (by positivity)
        have hrD_pos : 0 < rD := Real.sqrt_pos.mpr (by positivity)
        have hrAD : rA * rD = ‖D_uv‖ := by
          have h1 : (rA * rD) ^ 2 = ‖D_uv‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            dsimp only [l]
            have hsq : Real.sqrt (a' * d') ^ 2 = a' * d' := Real.sq_sqrt (by positivity)
            field_simp [ha'.ne', hd'.ne']
            nlinarith only [hsq]
          have hmul_pos : 0 < rA * rD := mul_pos hrA_pos hrD_pos
          nlinarith only [h1, hmul_pos, hD_pos]
        -- Helper: given any unit phase `w1 : ℂ` (`‖w1‖ = 1`) and `t0 > 0`, pick `ξ = t0 rA w1` and
        -- `η = -D_uv / ξ`, so `‖ξ‖ = t0 rA`, `‖η‖ = t0⁻¹ rD`, `ξ * η = -D_uv`!
        have hphase_test (t0 : ℝ) (ht0 : 0 < t0) (w1 : ℂ) (hw1 : ‖w1‖ = 1) :
            let ξ : ℂ := ((t0 * rA : ℝ) : ℂ) * w1
            let η : ℂ := -D_uv / ξ
            ξ * η = -D_uv ∧ ‖ξ‖ = t0 * rA ∧ ‖η‖ = t0⁻¹ * rD ∧
            a' * ‖ξ‖ ^ 2 + d' * ‖η‖ ^ 2 = l * (t0 ^ 2 + t0⁻¹ ^ 2) := by
          intro ξ η
          have hξ_norm : ‖ξ‖ = t0 * rA := by
            simp [ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hrA_pos, hw1]
          have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_norm]; positivity)
          have hη_norm : ‖η‖ = t0⁻¹ * rD := by
            simp only [η, norm_div, norm_neg, hξ_norm, ← hrAD]
            field_simp [ht0.ne', hrA_pos.ne']
          refine ⟨mul_div_cancel₀ _ hξ_ne, hξ_norm, hη_norm, ?_⟩
          rw [hξ_norm, hη_norm, mul_pow, mul_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ha'.ne', hd'.ne']
        -- Bound 1: `2 * ‖D_uv‖ * ‖H_uv‖ ≤ C_uv + 2 * l` (take `t0 = 1` and choose `w1` so `(ξ * star η * H_uv).re = -‖D_uv‖ * ‖H_uv‖`)!
        have hB1 : 2 * ‖D_uv‖ * ‖H_uv‖ ≤ C_uv + 2 * l := by
          obtain ⟨z0, hz0_norm, hz0_re⟩ := exists_unit_neg_norm ((-star D_uv) * H_uv)
          obtain ⟨w1, hw1_sq⟩ := IsAlgClosed.exists_eq_mul_self z0
          have hw1_norm : ‖w1‖ = 1 := by
            have h1 : ‖w1‖ ^ 2 = 1 := by
              have := congrArg norm hw1_sq
              rw [norm_mul, hz0_norm] at this; nlinarith [norm_nonneg w1]
            nlinarith [norm_nonneg w1]
          obtain ⟨hξη, hξn, hηn, hquad⟩ := hphase_test 1 one_pos w1 hw1_norm
          have hH_re : ((((1 * rA : ℝ) : ℂ) * w1) * star (-D_uv / (((1 * rA : ℝ) : ℂ) * w1)) * H_uv).re =
              -‖D_uv‖ * ‖H_uv‖ := by
            set ξ := ((1 * rA : ℝ) : ℂ) * w1
            have h1 : ξ * star (-D_uv / ξ) * H_uv = (w1 * w1) * (-star D_uv * H_uv) := by
              have hsw : (starRingEnd ℂ) w1 * w1 = 1 := by
                rw [Complex.conj_mul', hw1_norm]; norm_num
              have hinv : ξ / star ξ = w1 * w1 := by
                dsimp only [ξ]
                rw [Complex.star_def, map_mul, Complex.conj_ofReal]
                have hr_ne : ((1 * rA : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
                have hsw_ne : (starRingEnd ℂ) w1 ≠ 0 := by
                  intro h; rw [h, zero_mul] at hsw; exact zero_ne_one hsw
                rw [div_eq_iff (mul_ne_zero hr_ne hsw_ne)]
                calc ((1 * rA : ℝ) : ℂ) * w1 = ((1 * rA : ℝ) : ℂ) * w1 * ((starRingEnd ℂ) w1 * w1) := by rw [hsw, mul_one]
                  _ = w1 * w1 * (((1 * rA : ℝ) : ℂ) * (starRingEnd ℂ) w1) := by ring
              rw [star_div₀, star_neg]
              calc ξ * (-star D_uv / star ξ) * H_uv
                  = (ξ / star ξ) * (-star D_uv * H_uv) := by ring
                _ = (w1 * w1) * (-star D_uv * H_uv) := by rw [hinv]
            rw [h1, ← hw1_sq, hz0_re]
            simp [norm_mul]
          have h := htest_even' (((1 * rA : ℝ) : ℂ) * w1) (-D_uv / (((1 * rA : ℝ) : ℂ) * w1)) hξη
          rw [hH_re] at h
          have hq2 : a' * ‖((1 * rA : ℝ) : ℂ) * w1‖ ^ 2 + d' * ‖-D_uv / (((1 * rA : ℝ) : ℂ) * w1)‖ ^ 2 = 2 * l := by
            linarith [hquad]
          linarith only [h, hq2]
        -- Bounds 2 & 3: `max(‖j1‖/√a', ‖j2‖/√d')^2 ≤ C_uv + 2 l + 2 ‖D_uv‖ ‖H_uv‖`!
        let M := max (‖j1‖ / Real.sqrt a') (‖j2‖ / Real.sqrt d')
        have hM_sq : M ^ 2 ≤ C_uv + 2 * l + 2 * ‖D_uv‖ * ‖H_uv‖ := by
          -- For any `t0 ≥ 1`, either at `t0` or `t0⁻¹`, minimizing over phase `w1` gives
          -- `0 ≤ C_uv + l*(t0^2 + t0⁻¹^2) + 2*‖D_uv‖*‖H_uv‖ - 2*√l*(t0 - t0⁻¹)*M`!
          have hquad_t (t0 : ℝ) (ht0 : 1 ≤ t0) :
              0 ≤ C_uv + 2 * l + 2 * ‖D_uv‖ * ‖H_uv‖ +
                l * (t0 - t0⁻¹) ^ 2 - 2 * Real.sqrt l * (t0 - t0⁻¹) * M := by
            have ht0_pos : 0 < t0 := by linarith
            -- Given `t > 0`, pick phase `w1` minimizing `(star ξ * j1 + star η * j2).re`!
            have hbound_t (t : ℝ) (ht : 0 < t) :
                2 * ‖((t * rA : ℝ) : ℂ) * j1 - ((t⁻¹ * rD : ℝ) : ℂ) * (D_uv / (‖D_uv‖ : ℂ)) * star j2‖ ≤
                  C_uv + l * (t ^ 2 + t⁻¹ ^ 2) + 2 * ‖D_uv‖ * ‖H_uv‖ := by
              let Z := ((t * rA : ℝ) : ℂ) * j1 - ((t⁻¹ * rD : ℝ) : ℂ) * (D_uv / (‖D_uv‖ : ℂ)) * star j2
              obtain ⟨z0, hz0_norm, hz0_re⟩ := exists_unit_neg_norm Z
              let w1 : ℂ := star z0
              have hw1_norm : ‖w1‖ = 1 := by simp [w1, hz0_norm]
              obtain ⟨hξη, hξn, hηn, hquad⟩ := hphase_test t ht w1 hw1_norm
              set ξ := ((t * rA : ℝ) : ℂ) * w1
              set η := -D_uv / ξ
              have hre_lin : (star ξ * j1 + star η * j2).re = -‖Z‖ := by
                have hsw1 : star w1 = z0 := star_star z0
                have hη_simp : star η =
                    -((t⁻¹ * rD : ℝ) : ℂ) * (star D_uv / (‖D_uv‖ : ℂ)) * w1 := by
                  dsimp only [η, ξ]
                  simp only [star_div₀, star_neg, Complex.star_def, map_mul, Complex.conj_ofReal]
                  have hrA_ne : ((t * rA : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
                  have hD_ne : (‖D_uv‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
                  have hAD : ((t * rA : ℝ) : ℂ) * ((t⁻¹ * rD : ℝ) : ℂ) = (‖D_uv‖ : ℂ) := by
                    rw [← Complex.ofReal_mul]
                    have : t * rA * (t⁻¹ * rD) = ‖D_uv‖ := by
                      rw [show t * rA * (t⁻¹ * rD) = (t * t⁻¹) * (rA * rD) by ring,
                        mul_inv_cancel₀ ht.ne', one_mul, hrAD]
                    rw [this]
                  have hsw_ne : (starRingEnd ℂ) w1 ≠ 0 := by
                    intro h; have := congrArg norm h; simp [hw1_norm] at this
                  rw [div_eq_iff (mul_ne_zero hrA_ne hsw_ne)]
                  calc -((starRingEnd ℂ) D_uv)
                      = -((starRingEnd ℂ) D_uv) * ((w1 * (starRingEnd ℂ) w1) *
                          (((t * rA : ℝ) : ℂ) * ((t⁻¹ * rD : ℝ) : ℂ) / (‖D_uv‖ : ℂ))) := by
                            rw [hAD, div_self hD_ne, mul_one, Complex.mul_conj', hw1_norm]; norm_num
                    _ = -((t⁻¹ * rD : ℝ) : ℂ) * ((starRingEnd ℂ) D_uv / (‖D_uv‖ : ℂ)) * w1 *
                          (((t * rA : ℝ) : ℂ) * (starRingEnd ℂ) w1) := by ring
                have h2nd : (star η * j2).re =
                    (z0 * (-((t⁻¹ * rD : ℝ) : ℂ) * (D_uv / (‖D_uv‖ : ℂ)) * star j2)).re := by
                  rw [hη_simp]
                  have hconj := Complex.conj_re (z0 * (-((t⁻¹ * rD : ℝ) : ℂ) * (D_uv / (‖D_uv‖ : ℂ)) * star j2))
                  rw [← hconj]
                  congr 1
                  simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, ← Complex.star_def,
                    star_star, show star z0 = w1 from rfl]; ring
                rw [Complex.add_re, h2nd, ← Complex.add_re]
                have heq : star ξ * j1 + z0 * (-((t⁻¹ * rD : ℝ) : ℂ) * (D_uv / (‖D_uv‖ : ℂ)) * star j2) = z0 * Z := by
                  dsimp only [ξ, Z]
                  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hsw1]
                  ring
                rw [heq, hz0_re]
              have hH_le : (ξ * star η * H_uv).re ≤ ‖D_uv‖ * ‖H_uv‖ := by
                calc (ξ * star η * H_uv).re ≤ ‖ξ * star η * H_uv‖ := Complex.re_le_norm _
                  _ = ‖ξ‖ * ‖η‖ * ‖H_uv‖ := by simp [norm_mul]
                  _ = ‖D_uv‖ * ‖H_uv‖ := by
                    rw [hξn, hηn, show t * rA * (t⁻¹ * rD) = (t * t⁻¹) * (rA * rD) by ring,
                      mul_inv_cancel₀ ht.ne', one_mul, hrAD]
              have h := htest' ξ η hξη
              have hsplit_re : (ξ * star η * H_uv + star ξ * j1 + star η * j2).re =
                  (ξ * star η * H_uv).re + (star ξ * j1 + star η * j2).re := by
                simp only [Complex.add_re]; ring
              linarith only [h, hquad, hsplit_re, hre_lin, hH_le]
            -- Apply `hbound_t` at `t0` AND `t0⁻¹`, then use reverse triangle inequality!
            let p1 := rA * ‖j1‖
            let p2 := rD * ‖j2‖
            have hp1_eq : p1 = Real.sqrt l * (‖j1‖ / Real.sqrt a') := by
              dsimp only [p1, rA]; rw [Real.sqrt_div hl_pos.le]; ring
            have hp2_eq : p2 = Real.sqrt l * (‖j2‖ / Real.sqrt d') := by
              dsimp only [p2, rD]; rw [Real.sqrt_div hl_pos.le]; ring
            have hnorm_t (t : ℝ) (ht : 0 < t) :
                |t * p1 - t⁻¹ * p2| ≤
                  ‖((t * rA : ℝ) : ℂ) * j1 - ((t⁻¹ * rD : ℝ) : ℂ) * (D_uv / (‖D_uv‖ : ℂ)) * star j2‖ := by
              have h1 : ‖((t * rA : ℝ) : ℂ) * j1‖ = t * p1 := by
                simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hrA_pos, p1]; ring
              have h2 : ‖((t⁻¹ * rD : ℝ) : ℂ) * (D_uv / (‖D_uv‖ : ℂ)) * star j2‖ = t⁻¹ * p2 := by
                simp [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
                  abs_of_pos hrD_pos, abs_of_pos hD_pos, div_self hD_pos.ne', p2]; ring
              rw [← h1, ← h2]
              exact abs_norm_sub_norm_le _ _
            have hmax_le : Real.sqrt l * (t0 - t0⁻¹) * M ≤
                max |t0 * p1 - t0⁻¹ * p2| |t0⁻¹ * p1 - t0 * p2| := by
              have ht_diff : 0 ≤ t0 - t0⁻¹ := by
                have : t0⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht0; linarith
              have hM_eq : Real.sqrt l * M = max p1 p2 := by
                dsimp only [M]; rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), ← hp1_eq, ← hp2_eq]
              rw [show Real.sqrt l * (t0 - t0⁻¹) * M = (t0 - t0⁻¹) * (Real.sqrt l * M) by ring, hM_eq]
              by_cases hp : p2 ≤ p1
              · rw [max_eq_left hp]
                have h1 : (t0 - t0⁻¹) * p1 ≤ t0 * p1 - t0⁻¹ * p2 := by nlinarith [inv_pos.mpr ht0_pos]
                exact (h1.trans (le_abs_self _)).trans (le_max_left _ _)
              · push Not at hp
                rw [max_eq_right hp.le]
                have h1 : (t0 - t0⁻¹) * p2 ≤ -(t0⁻¹ * p1 - t0 * p2) := by nlinarith [inv_pos.mpr ht0_pos]
                exact (h1.trans (neg_le_abs _)).trans (le_max_right _ _)
            have hid : t0 ^ 2 + t0⁻¹ ^ 2 = 2 + (t0 - t0⁻¹) ^ 2 := by
              have h1 : t0 * t0⁻¹ = 1 := mul_inv_cancel₀ ht0_pos.ne'
              linear_combination 2 * h1
            have hb1 := hbound_t t0 ht0_pos
            have hb2 := hbound_t t0⁻¹ (inv_pos.mpr ht0_pos)
            rw [inv_inv] at hb2
            have hn1 := hnorm_t t0 ht0_pos
            have hn2 := hnorm_t t0⁻¹ (inv_pos.mpr ht0_pos)
            rw [inv_inv] at hn2
            have hboth : 2 * max |t0 * p1 - t0⁻¹ * p2| |t0⁻¹ * p1 - t0 * p2| ≤
                C_uv + l * (t0 ^ 2 + t0⁻¹ ^ 2) + 2 * ‖D_uv‖ * ‖H_uv‖ := by
              rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
              exact max_le (by linarith) (by linarith)
            rw [hid] at hboth
            linarith only [hmax_le, hboth]
          -- Choose `s = M / √l ≥ 0`, solve `t0 - t0⁻¹ = s` via `t0 = (s + √(s^2 + 4)) / 2 ≥ 1`!
          have hM_nn : 0 ≤ M := le_trans (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (le_max_left _ _)
          let s_val := M / Real.sqrt l
          have hs_nn : 0 ≤ s_val := by positivity
          let t0 := (s_val + Real.sqrt (s_val ^ 2 + 4)) / 2
          have ht0_ge1 : 1 ≤ t0 := by
            have hrt : 2 ≤ Real.sqrt (s_val ^ 2 + 4) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg s_val]
            dsimp only [t0]; linarith
          have ht0_diff : t0 - t0⁻¹ = s_val := by
            have ht0_pos : 0 < t0 := by linarith
            have hrt2 : Real.sqrt (s_val ^ 2 + 4) ^ 2 = s_val ^ 2 + 4 := Real.sq_sqrt (by positivity)
            field_simp [ht0_pos.ne']
            dsimp only [t0]; linear_combination (1 / 4 : ℝ) * hrt2
          have h := hquad_t t0 ht0_ge1
          rw [ht0_diff] at h
          have hsimp : l * s_val ^ 2 - 2 * Real.sqrt l * s_val * M = -M ^ 2 := by
            dsimp only [s_val]
            have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl_pos.le
            field_simp [(Real.sqrt_pos.mpr hl_pos).ne']
            linear_combination -M ^ 2 * hsq
          linarith only [h, hsimp]
        have hj1 : ‖j1‖ ^ 2 ≤ a' * (C_uv + 2 * l + 2 * ‖D_uv‖ * ‖H_uv‖) := by
          have h1 : ‖j1‖ / Real.sqrt a' ≤ M := le_max_left _ _
          have h2 : (‖j1‖ / Real.sqrt a') ^ 2 ≤ M ^ 2 :=
            mul_self_le_mul_self (by positivity) h1 |> fun h => by simpa [sq] using h
          have h3 : ‖j1‖ ^ 2 / a' ≤ C_uv + 2 * l + 2 * ‖D_uv‖ * ‖H_uv‖ := by
            rw [div_pow, Real.sq_sqrt ha'.le] at h2; linarith
          rwa [div_le_iff₀ ha', mul_comm] at h3
        have hj2 : ‖j2‖ ^ 2 ≤ d' * (C_uv + 2 * l + 2 * ‖D_uv‖ * ‖H_uv‖) := by
          have h1 : ‖j2‖ / Real.sqrt d' ≤ M := le_max_right _ _
          have h2 : (‖j2‖ / Real.sqrt d') ^ 2 ≤ M ^ 2 :=
            mul_self_le_mul_self (by positivity) h1 |> fun h => by simpa [sq] using h
          have h3 : ‖j2‖ ^ 2 / d' ≤ C_uv + 2 * l + 2 * ‖D_uv‖ * ‖H_uv‖ := by
            rw [div_pow, Real.sq_sqrt hd'.le] at h2; linarith
          rwa [div_le_iff₀ hd', mul_comm] at h3
        dsimp only [l] at hB1 hj1 hj2
        rw [← mul_assoc] at hB1 hj1 hj2
        exact ⟨hB1, hj1, hj2⟩
    -- Take `ε → 0⁺` with `a' = a_v + ε`, `d' = d_u + ε` to handle `a_v = 0` or `d_u = 0` cleanly!
    have hlim (F : ℝ → ℝ → ℝ) (hF_cont : Continuous (fun ε : ℝ => F (a_v + ε) (d_u + ε)))
        (hF_le : ∀ ε : ℝ, 0 < ε → 0 ≤ F (a_v + ε) (d_u + ε)) : 0 ≤ F a_v d_u := by
      have h0 : Filter.Tendsto (fun ε : ℝ => F (a_v + ε) (d_u + ε)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (F (a_v + 0) (d_u + 0))) := hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hge := ge_of_tendsto h0 (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>
        fun h => h.mono fun ε hε => hF_le ε hε)
      simpa using hge
    refine ⟨?_, ?_, ?_⟩
    · have := hlim (fun x y => C_uv + 2 * ‖D_uv‖ * Real.sqrt (x * y) - 2 * ‖D_uv‖ * ‖H_uv‖)
        (by fun_prop) (fun ε hε => by
          have h := (hpos_eps (a_v + ε) (d_u + ε) (by linarith) (by linarith) (by linarith) (by linarith)).1
          linarith)
      linarith
    · have := hlim (fun x y => x * (C_uv + 2 * ‖D_uv‖ * Real.sqrt (x * y) + 2 * ‖D_uv‖ * ‖H_uv‖) - ‖j1‖ ^ 2)
        (by fun_prop) (fun ε hε => by
          have h := (hpos_eps (a_v + ε) (d_u + ε) (by linarith) (by linarith) (by linarith) (by linarith)).2.1
          linarith)
      linarith
    · have := hlim (fun x y => y * (C_uv + 2 * ‖D_uv‖ * Real.sqrt (x * y) + 2 * ‖D_uv‖ * ‖H_uv‖) - ‖j2‖ ^ 2)
        (by fun_prop) (fun ε hε => by
          have h := (hpos_eps (a_v + ε) (d_u + ε) (by linarith) (by linarith) (by linarith) (by linarith)).2.2
          linarith)
      linarith
  -- 5. Build `E = C + g U0 P_V + (g/U0) (B ⊗ A)` and `E' = E + g h P_V + (g/h) F_H` (omitting 0 denominators)!
  let PV : Mat4 := vecMulVec V (star V)
  let F : Mat4 := B ⊗ₖ A
  let Hvec : Vec4 := fun p => H p.1 p.2
  -- `F_H = (P_{H^♮})^Γ` on the second factor so `⟨u ⊗ v, F_H (u ⊗ v)⟩ = |u† H v|^2`!
  -- Wait: `(P_{Hvec}) (i, j) (k, l) = H i j * star (H k l)`, and partial transpose on 2nd factor
  -- gives `FH (i, j) (k, l) = H i l * star (H k j)`, so
  -- `⟨u ⊗ v, FH (u ⊗ v)⟩ = ∑_{i,j,k,l} star(u i) star(v j) H i l star(H k j) u k v l = |u† H v|^2`!
  -- Wait: check conjugation! `star(u i) * v l * H i l = (u† H v)` ONLY if `v` is conjugated? No:
  -- `∑_{i,l} star(u i) H i l v l = star u ⬝ᵥ (H *ᵥ v)`!
  -- And `∑_{k,j} star(v j) star(H k j) u k = star (∑_{k,j} star(u k) H k j v j) = star (star u ⬝ᵥ (H *ᵥ v))`!
  -- YES!! `FH (i, j) (k, l) = H i l * star (H k j)` has `⟨u ⊗ v, FH (u ⊗ v)⟩ = |star u ⬝ᵥ (H *ᵥ v)|^2`
  -- AND `tr FH = ∑_{i,j} H i j * star (H i j) = frobSq H = h^2`!!
  let FH : Mat4 := Matrix.of fun p q => H p.1 q.2 * star (H q.1 p.2)
  have hFH_herm : FH.IsHermitian := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [FH, conjTranspose_apply, star_mul', mul_comm]
  have hFH_eval (u v : Vec2) :
      (star (ket22 u v) ⬝ᵥ (FH *ᵥ ket22 u v)).re = ‖star u ⬝ᵥ (H *ᵥ v)‖ ^ 2 := by
    have h1 : star (ket22 u v) ⬝ᵥ (FH *ᵥ ket22 u v) =
        (star u ⬝ᵥ (H *ᵥ v)) * star (star u ⬝ᵥ (H *ᵥ v)) := by
      simp only [ket22, FH, of_apply, dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hFH_tr : FH.trace.re = frobSq H := by
    rw [frobSq_eq_sum]
    simp only [Matrix.trace, diag_apply, FH, of_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.star_def,
      Complex.normSq_eq_norm_sq]
  have hF_eval (u v : Vec2) :
      (star (ket22 u v) ⬝ᵥ (F *ᵥ ket22 u v)).re =
        (star u ⬝ᵥ (B *ᵥ u)).re * (star v ⬝ᵥ (A *ᵥ v)).re := by
    have h1 : star (ket22 u v) ⬝ᵥ (F *ᵥ ket22 u v) =
        (star u ⬝ᵥ (B *ᵥ u)) * (star v ⬝ᵥ (A *ᵥ v)) := by
      simp only [ket22, F, Matrix.kroneckerMap_apply, dotProduct, mulVec, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, star_mul']; ring
    rw [h1, Complex.mul_re]
    have hAim : (star v ⬝ᵥ (A *ᵥ v)).im = 0 :=
      (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg v)).2.symm
    have hBim : (star u ⬝ᵥ (B *ᵥ u)).im = 0 :=
      (Complex.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg u)).2.symm
    rw [hAim, hBim]; ring
  have hPV_eval (u v : Vec2) :
      (star (ket22 u v) ⬝ᵥ (PV *ᵥ ket22 u v)).re = ‖star V ⬝ᵥ ket22 u v‖ ^ 2 := by
    have h1 : star (ket22 u v) ⬝ᵥ (PV *ᵥ ket22 u v) =
        star (star V ⬝ᵥ ket22 u v) * (star V ⬝ᵥ ket22 u v) := by
      simp only [PV, vecMulVec_apply, dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  let E : Mat4 := if U0 = 0 then C else
    C + ((g * U0 : ℝ) : ℂ) • PV + ((g / U0 : ℝ) : ℂ) • F
  have hE_herm : E.IsHermitian := by
    dsimp only [E]
    split_ifs
    · exact hC_herm
    · ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, PV, F, vecMulVec_apply,
        Matrix.kroneckerMap_apply, star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
        star_mul', star_star]
      have hCpq := congrFun (congrFun hC_herm.eq p) q
      have hBpq := congrFun (congrFun hB_psd.1.eq p.1) q.1
      have hApq := congrFun (congrFun hA_psd.1.eq p.2) q.2
      simp only [conjTranspose_apply, Complex.star_def] at hCpq hBpq hApq
      rw [hCpq, hBpq, hApq]
      simp only [Pi.star_apply, ← Complex.star_def, star_star]; ring
  have hE_eval_ge (u v : Vec2) :
      (star (ket22 u v) ⬝ᵥ (C *ᵥ ket22 u v)).re +
      2 * (g * ‖star V ⬝ᵥ ket22 u v‖) *
        Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re) ≤
      (star (ket22 u v) ⬝ᵥ (E *ᵥ ket22 u v)).re := by
    have ha_nn : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg v)).1
    have hd_nn : 0 ≤ (star u ⬝ᵥ (B *ᵥ u)).re :=
      (Complex.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg u)).1
    dsimp only [E]
    split_ifs with hU0
    · -- If `U0 = 0`, then `tr A = 0` or `tr B = 0`, so `a_v = 0` or `d_u = 0`!
      have hAB0 : A.trace.re * B.trace.re = 0 := by
        have := congrArg (· ^ 2) hU0; dsimp only [U0] at this
        rwa [Real.sq_sqrt (mul_nonneg htrA_nn htrB_nn), zero_pow (by norm_num)] at this
      have hprod0 : (star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re = 0 := by
        rcases mul_eq_zero.mp hAB0 with hA0 | hB0
        · have hA_eq0 : A = 0 := by
            have hdiag (j : Fin 2) : (A j j).re = 0 := by
              have hnn (k : Fin 2) : 0 ≤ (A k k).re := by
                have := (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg (Pi.single k 1))).1
                simpa [dotProduct, mulVec, Pi.single_apply] using this
              simp only [Matrix.trace, diag_apply, Fin.sum_univ_two, Complex.add_re] at hA0
              fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [hnn 0, hnn 1]
            ext i j
            have hsq := psd_entry_sq_le hA_psd i j
            rw [hdiag i, hdiag j, mul_zero] at hsq
            exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A i j)])
          simp [hA_eq0]
        · have hB_eq0 : B = 0 := by
            have hdiag (i : Fin 2) : (B i i).re = 0 := by
              have hnn (k : Fin 2) : 0 ≤ (B k k).re := by
                have := (Complex.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg (Pi.single k 1))).1
                simpa [dotProduct, mulVec, Pi.single_apply] using this
              simp only [Matrix.trace, diag_apply, Fin.sum_univ_two, Complex.add_re] at hB0
              fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [hnn 0, hnn 1]
            ext i j
            have hsq := psd_entry_sq_le hB_psd i j
            rw [hdiag i, hdiag j, mul_zero] at hsq
            exact norm_eq_zero.mp (by nlinarith [norm_nonneg (B i j)])
          simp [hB_eq0]
      rw [hprod0, Real.sqrt_zero, mul_zero, add_zero]
    · have hU0_pos : 0 < U0 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hU0)
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul, hPV_eval, hF_eval]
      have ham : 2 * (g * ‖star V ⬝ᵥ ket22 u v‖) *
          Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re) ≤
          g * U0 * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 +
          (g / U0) * ((star u ⬝ᵥ (B *ᵥ u)).re * (star v ⬝ᵥ (A *ᵥ v)).re) := by
        have hrtAB : Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re) ^ 2 =
            (star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re := Real.sq_sqrt (mul_nonneg ha_nn hd_nn)
        have h1 : 2 * ‖star V ⬝ᵥ ket22 u v‖ *
            Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re) ≤
            U0 * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 +
            ((star u ⬝ᵥ (B *ᵥ u)).re * (star v ⬝ᵥ (A *ᵥ v)).re) / U0 := by
          have hexp2 : U0 * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 +
              ((star u ⬝ᵥ (B *ᵥ u)).re * (star v ⬝ᵥ (A *ᵥ v)).re) / U0 -
              2 * ‖star V ⬝ᵥ ket22 u v‖ *
                Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re) =
              (U0 * ‖star V ⬝ᵥ ket22 u v‖ -
                Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re)) ^ 2 / U0 := by
            field_simp [hU0_pos.ne']
            rw [mul_comm (star u ⬝ᵥ (B *ᵥ u)).re]
            linear_combination -hrtAB
          have hsq_nn : 0 ≤ (U0 * ‖star V ⬝ᵥ ket22 u v‖ -
              Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re)) ^ 2 / U0 := by positivity
          linarith only [hexp2, hsq_nn]
        have := mul_le_mul_of_nonneg_left h1 hg
        linarith [show g * (U0 * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 +
          ((star u ⬝ᵥ (B *ᵥ u)).re * (star v ⬝ᵥ (A *ᵥ v)).re) / U0) =
          g * U0 * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 +
          (g / U0) * ((star u ⬝ᵥ (B *ᵥ u)).re * (star v ⬝ᵥ (A *ᵥ v)).re) by ring]
      linarith
  have hE_bp : BlockPos22 E := by
    refine ⟨hE_herm, fun u v => ?_⟩
    have h1 := (hprod_core u v).1
    have h2 := hE_eval_ge u v
    have hDnorm : ‖(g : ℂ) * (star V ⬝ᵥ ket22 u v)‖ = g * ‖star V ⬝ᵥ ket22 u v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
    rw [hDnorm] at h1
    have hnn : 0 ≤ 2 * (g * ‖star V ⬝ᵥ ket22 u v‖) * ‖star u ⬝ᵥ (H *ᵥ v)‖ := by positivity
    linarith
  have hE_tr : E.trace.re = τ := by
    dsimp only [E, τ]
    split_ifs with hU0
    · simp [z, hU0, htrC_eq]
    · have hU0_pos : 0 < U0 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hU0)
      have hPV_tr : PV.trace.re = 1 := by
        have h1 : PV.trace = star V ⬝ᵥ V := by
          simp only [Matrix.trace, diag_apply, PV, vecMulVec_apply, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
        rw [h1, hV, Complex.one_re]
      have hF_tr : F.trace.re = U0 ^ 2 := by
        have h1 : F.trace = B.trace * A.trace := by
          simp only [Matrix.trace, diag_apply, F, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        rw [h1, Complex.mul_re, trace_im_zero hB_psd.1, trace_im_zero hA_psd.1]
        dsimp only [U0]; rw [Real.sq_sqrt (mul_nonneg htrA_nn htrB_nn)]; ring
      rw [trace_add, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.add_re,
        smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        htrC_eq, hPV_tr, hF_tr]
      dsimp only [z]; field_simp [hU0_pos.ne']; ring
  -- 6. Prove `2 * g * h ≤ τ` using `balance2` on `Hᴴ H` and `(Vmatᴴ Vmat)ᵀ`!
  have h2gh_le_τ : 2 * g * h ≤ τ := by
    let Vmat : Mat2 := Matrix.of fun i j => V (i, j)
    let M1 : Mat2 := Hᴴ * H
    let M2 : Mat2 := (Vmatᴴ * Vmat)ᵀ
    have hM1 : M1.IsHermitian := by
      ext i j; simp [M1, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', mul_comm]
    have hM2 : M2.IsHermitian := by
      ext i j; simp [M2, Matrix.mul_apply, transpose_apply, conjTranspose_apply, star_sum, star_mul', mul_comm]
    obtain ⟨v0, v1, hv0, hv1, hv01, h10, h11, h20, h21⟩ := exists_unit_balance2 M1 M2 hM1 hM2
    let v : Fin 2 → Vec2 := fun j => if j = 0 then v0 else v1
    have htrM1 : M1.trace.re = frobSq H := by
      rw [frobSq_eq_sum]
      simp only [M1, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Complex.re_sum, Fin.sum_univ_two, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; ring
    have htrM2 : M2.trace.re = 1 := by
      have h1 : M2.trace = star V ⬝ᵥ V := by
        simp only [M2, Vmat, Matrix.trace, diag_apply, transpose_apply, Matrix.mul_apply,
          conjTranspose_apply, of_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Pi.star_apply]; ring
      rw [h1, hV, Complex.one_re]
    have hstep (j : Fin 2) :
        ∃ u0 u1 : Vec2,
          star u0 ⬝ᵥ u0 = 1 ∧ star u1 ⬝ᵥ u1 = 1 ∧ star u0 ⬝ᵥ u1 = 0 ∧
          ‖star u0 ⬝ᵥ (H *ᵥ v j)‖ ^ 2 = frobSq H / 4 ∧
          ‖star u1 ⬝ᵥ (H *ᵥ v j)‖ ^ 2 = frobSq H / 4 ∧
          ‖star V ⬝ᵥ ket22 u0 (v j)‖ ^ 2 = 1 / 4 ∧
          ‖star V ⬝ᵥ ket22 u1 (v j)‖ ^ 2 = 1 / 4 := by
      let wH : Vec2 := H *ᵥ v j
      let wV : Vec2 := Vmat *ᵥ star (v j)
      let N1 : Mat2 := vecMulVec wH (star wH)
      let N2 : Mat2 := vecMulVec wV (star wV)
      have hN1 : N1.IsHermitian := by
        ext a b'; simp [N1, conjTranspose_apply, vecMulVec_apply, star_mul', mul_comm]
      have hN2 : N2.IsHermitian := by
        ext a b'; simp [N2, conjTranspose_apply, vecMulVec_apply, star_mul', mul_comm]
      obtain ⟨u0, u1, hu0, hu1, hu01, hn10, hn11, hn20, hn21⟩ := exists_unit_balance2 N1 N2 hN1 hN2
      have hq_norm (w u : Vec2) : (star u ⬝ᵥ (vecMulVec w (star w) *ᵥ u)).re = ‖star u ⬝ᵥ w‖ ^ 2 := by
        have h1 : star u ⬝ᵥ (vecMulVec w (star w) *ᵥ u) = (star u ⬝ᵥ w) * star (star u ⬝ᵥ w) := by
          simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two,
            star_add, star_mul', star_star]; ring
        rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hV_norm (u : Vec2) : ‖star V ⬝ᵥ ket22 u (v j)‖ = ‖star u ⬝ᵥ wV‖ := by
        rw [← Complex.norm_conj, ← Complex.star_def]
        congr 1
        simp only [wV, Vmat, of_apply, ket22, dotProduct, mulVec, Pi.star_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      have htrN1 : N1.trace.re = frobSq H / 2 := by
        have h1 : N1.trace.re = (star (v j) ⬝ᵥ (M1 *ᵥ v j)).re := by
          congr 1
          simp only [N1, wH, M1, Matrix.trace, diag_apply, vecMulVec_apply, dotProduct, mulVec,
            Matrix.mul_apply, conjTranspose_apply, Pi.star_apply, Fin.sum_univ_two,
            star_add, star_mul']; ring
        rw [h1, ← htrM1]; fin_cases j <;> assumption
      have htrN2 : N2.trace.re = 1 / 2 := by
        have h1 : N2.trace.re = (star (v j) ⬝ᵥ (M2 *ᵥ v j)).re := by
          congr 1
          simp only [N2, wV, M2, Matrix.trace, diag_apply, vecMulVec_apply, dotProduct, mulVec,
            Matrix.mul_apply, transpose_apply, conjTranspose_apply, Pi.star_apply, Fin.sum_univ_two,
            star_add, star_mul', star_star]; ring
        rw [h1, ← htrM2]; fin_cases j <;> assumption
      refine ⟨u0, u1, hu0, hu1, hu01, ?_, ?_, ?_, ?_⟩
      · rw [← hq_norm]; linarith
      · rw [← hq_norm]; linarith
      · rw [hV_norm, ← hq_norm]; linarith
      · rw [hV_norm, ← hq_norm]; linarith
    choose u0 u1 hu0 hu1 hu01 hH0 hH1 hV0 hV1 using hstep
    let u : Fin 2 → Fin 2 → Vec2 := fun j k => if k = 0 then u0 j else u1 j
    -- Sum `2 * g * (1/2) * (h/2) ≤ ⟨u j k ⊗ v j, E (u j k ⊗ v j)⟩` over all 4 basis vectors = `tr E = τ`!
    have h4term (j k : Fin 2) :
        g * h / 2 ≤ (star (ket22 (u j k) (v j)) ⬝ᵥ (E *ᵥ ket22 (u j k) (v j))).re := by
      have h1 := (hprod_core (u j k) (v j)).1
      have h2 := hE_eval_ge (u j k) (v j)
      have hDnorm : ‖(g : ℂ) * (star V ⬝ᵥ ket22 (u j k) (v j))‖ = g / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
        have hsq : ‖star V ⬝ᵥ ket22 (u j k) (v j)‖ ^ 2 = 1 / 4 := by
          fin_cases k
          · simpa [u] using hV0 j
          · simpa [u] using hV1 j
        have hrt : ‖star V ⬝ᵥ ket22 (u j k) (v j)‖ = 1 / 2 := by
          nlinarith [norm_nonneg (star V ⬝ᵥ ket22 (u j k) (v j)), sq_nonneg (‖star V ⬝ᵥ ket22 (u j k) (v j)‖ - 1 / 2)]
        rw [hrt]; ring
      have hHnorm : ‖star (u j k) ⬝ᵥ (H *ᵥ v j)‖ = h / 2 := by
        have hsq : ‖star (u j k) ⬝ᵥ (H *ᵥ v j)‖ ^ 2 = frobSq H / 4 := by
          fin_cases k
          · simpa [u] using hH0 j
          · simpa [u] using hH1 j
        have h1' := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (frobSq_nonneg _),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1'
        exact h1'
      rw [hDnorm, hHnorm] at h1
      have hD2 : g * ‖star V ⬝ᵥ ket22 (u j k) (v j)‖ = g / 2 := by
        rw [← hDnorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
      rw [hD2] at h2
      linarith
    -- Sum of `⟨u j k ⊗ v j, E (u j k ⊗ v j)⟩` over `(j, k)` equals `E.trace.re = τ`!
    let U4 : Mat4 := Matrix.of fun p q => ket22 (u q.1 q.2) (v q.1) p
    have hv_unit (j : Fin 2) : star (v j) ⬝ᵥ v j = 1 := by fin_cases j <;> assumption
    have hU4_1 : U4ᴴ * U4 = 1 := by
      ext ⟨j1, k1⟩ ⟨j2, k2⟩
      simp only [U4, Matrix.mul_apply, conjTranspose_apply, of_apply, ket22, Fintype.sum_prod_type,
        star_mul', one_apply]
      have hfact : ∑ x : Fin 2, ∑ y : Fin 2,
          star (u j1 k1 x) * star (v j1 y) * (u j2 k2 x * v j2 y) =
          (star (u j1 k1) ⬝ᵥ u j2 k2) * (star (v j1) ⬝ᵥ v j2) := by
        simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfact]
      by_cases hj : j1 = j2
      · subst hj
        rw [hv_unit j1, mul_one]
        have hu_dot : star (u j1 k1) ⬝ᵥ u j1 k2 = if k1 = k2 then 1 else 0 := by
          fin_cases k1 <;> fin_cases k2 <;> simp only [u, ↓reduceIte, Fin.reduceEq]
          · exact hu0 j1
          · exact hu01 j1
          · have := congrArg star (hu01 j1); simpa [dotProduct, star_mul', mul_comm] using this
          · exact hu1 j1
        rw [hu_dot]; by_cases hk : k1 = k2 <;> simp [hk]
      · have hv_dot : star (v j1) ⬝ᵥ v j2 = 0 := by
          fin_cases j1 <;> fin_cases j2 <;> try contradiction
          · exact hv01
          · exact dot_star_symm hv01
        rw [hv_dot, mul_zero, if_neg (by intro h'; exact hj (congrArg Prod.fst h'))]
    have hU4_2 : U4 * U4ᴴ = 1 := mul_eq_one_comm.mp hU4_1
    have htrU : (U4ᴴ * E * U4).trace.re = τ := by
      rw [trace_mul_cycle, hU4_2, Matrix.one_mul, hE_tr]
    have hsumE : ∑ j : Fin 2, ∑ k : Fin 2,
        (star (ket22 (u j k) (v j)) ⬝ᵥ (E *ᵥ ket22 (u j k) (v j))).re = τ := by
      rw [← htrU, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, U4, of_apply, dotProduct,
        mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      try rw [Finset.sum_comm]
      try exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4term j k
    rw [hsumE] at h4
    simp [Fin.sum_univ_two] at h4
    linarith
  -- 7. Arm-corner coupling bound `‖JA'‖_F^2 + ‖JB'‖_F^2 ≤ b * (τ + 2 * g * h)` via `E'`!
  let E' : Mat4 := if h = 0 then E else E + ((g * h : ℝ) : ℂ) • PV + ((g / h : ℝ) : ℂ) • FH
  have hE'_herm : E'.IsHermitian := by
    dsimp only [E']
    split_ifs
    · exact hE_herm
    · ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, PV, vecMulVec_apply,
        star_add, star_smul, Complex.star_def, Complex.conj_ofReal, star_mul', star_star]
      have hEpq := congrFun (congrFun hE_herm.eq p) q
      have hFHpq := congrFun (congrFun hFH_herm.eq p) q
      simp only [conjTranspose_apply, Complex.star_def] at hEpq hFHpq
      rw [hEpq, hFHpq]
      simp only [Pi.star_apply, ← Complex.star_def, star_star]; ring
  have hE'_eval_ge (u v : Vec2) :
      (star (ket22 u v) ⬝ᵥ (C *ᵥ ket22 u v)).re +
      2 * (g * ‖star V ⬝ᵥ ket22 u v‖) *
        Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star u ⬝ᵥ (B *ᵥ u)).re) +
      2 * (g * ‖star V ⬝ᵥ ket22 u v‖) * ‖star u ⬝ᵥ (H *ᵥ v)‖ ≤
      (star (ket22 u v) ⬝ᵥ (E' *ᵥ ket22 u v)).re := by
    have hE_ge := hE_eval_ge u v
    dsimp only [E']
    split_ifs with hh0
    · have hH_eq0 : H = 0 := by
        have h0 : frobSq H = 0 := by
          have := congrArg (· ^ 2) hh0; dsimp only [h] at this
          rwa [Real.sq_sqrt (frobSq_nonneg _), zero_pow (by norm_num)] at this
        rw [frobSq_eq_sum] at h0
        ext i j
        have h1 : Complex.normSq (H i j) = 0 := by
          have hnn (a b' : Fin 2) : 0 ≤ Complex.normSq (H a b') := Complex.normSq_nonneg _
          simp only [Fin.sum_univ_two] at h0
          fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
            linarith [hnn 0 0, hnn 0 1, hnn 1 0, hnn 1 1]
        exact Complex.normSq_eq_zero.mp h1
      simpa [hH_eq0] using hE_ge
    · have hh_pos : 0 < h := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hh0)
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul, hPV_eval, hFH_eval]
      have ham : 2 * (g * ‖star V ⬝ᵥ ket22 u v‖) * ‖star u ⬝ᵥ (H *ᵥ v)‖ ≤
          g * h * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 + (g / h) * ‖star u ⬝ᵥ (H *ᵥ v)‖ ^ 2 := by
        have hsq : 0 ≤ (h * ‖star V ⬝ᵥ ket22 u v‖ - ‖star u ⬝ᵥ (H *ᵥ v)‖) ^ 2 / h := by positivity
        have h1 : 2 * ‖star V ⬝ᵥ ket22 u v‖ * ‖star u ⬝ᵥ (H *ᵥ v)‖ ≤
            h * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 + ‖star u ⬝ᵥ (H *ᵥ v)‖ ^ 2 / h := by
          have hid : h * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 + ‖star u ⬝ᵥ (H *ᵥ v)‖ ^ 2 / h -
              2 * ‖star V ⬝ᵥ ket22 u v‖ * ‖star u ⬝ᵥ (H *ᵥ v)‖ =
              (h * ‖star V ⬝ᵥ ket22 u v‖ - ‖star u ⬝ᵥ (H *ᵥ v)‖) ^ 2 / h := by
            field_simp [hh_pos.ne']; ring
          linarith
        have := mul_le_mul_of_nonneg_left h1 hg
        linarith [show g * (h * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 + ‖star u ⬝ᵥ (H *ᵥ v)‖ ^ 2 / h) =
          g * h * ‖star V ⬝ᵥ ket22 u v‖ ^ 2 + (g / h) * ‖star u ⬝ᵥ (H *ᵥ v)‖ ^ 2 by ring]
      linarith
  have hE'_tr : E'.trace.re = τ + 2 * g * h := by
    dsimp only [E']
    split_ifs with hh0
    · rw [hh0]; simp [hE_tr]
    · have hh_pos : 0 < h := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hh0)
      have hPV_tr : PV.trace.re = 1 := by
        have h1 : PV.trace = star V ⬝ᵥ V := by
          simp only [Matrix.trace, diag_apply, PV, vecMulVec_apply, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
        rw [h1, hV, Complex.one_re]
      have hh2 : frobSq H = h ^ 2 := (Real.sq_sqrt (frobSq_nonneg _)).symm
      rw [trace_add, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.add_re,
        smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        hE_tr, hPV_tr, hFH_tr, hh2]
      field_simp [hh_pos.ne']; ring
  -- Assemble arm-A + E' and arm-B + E' as `BlockPos22` slices, just like `blkJ_frobSq_le`!
  have hJA'_slice (i : Fin 2) :
      ∑ j : Fin 2, ∑ k : Fin 2, ‖JA' j (i, k)‖ ^ 2 ≤
        A.trace.re * ∑ k : Fin 2, (E' (i, k) (i, k)).re := by
    let M : Mat4 := Matrix.of fun p q =>
      match p.1, q.1 with
      | 0, 0 => A p.2 q.2
      | 0, 1 => JA' p.2 (i, q.2)
      | 1, 0 => star (JA' q.2 (i, p.2))
      | 1, 1 => E' (i, p.2) (i, q.2)
    have hM : BlockPos22 M := by
      refine ⟨?_, ?_⟩
      · ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases a2 <;> simp only [M, conjTranspose_apply, of_apply]
        · simpa [conjTranspose_apply, Complex.star_def] using hA_psd.1.apply b1 b2
        · simp
        · simpa [conjTranspose_apply, Complex.star_def] using hE'_herm.apply (i, b1) (i, b2)
      · intro x v
        let u_i : Vec2 := Pi.single i 1
        have hcore := (hprod_core u_i v).2.1
        have hE'v := hE'_eval_ge u_i v
        have hDnorm : ‖(g : ℂ) * (star V ⬝ᵥ ket22 u_i v)‖ = g * ‖star V ⬝ᵥ ket22 u_i v‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
        rw [hDnorm] at hcore
        have hj1_le : ‖star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)‖ ^ 2 ≤
            (star v ⬝ᵥ (A *ᵥ v)).re * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re := by
          have ha_nn : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
            (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg v)).1
          exact hcore.trans (mul_le_mul_of_nonneg_left hE'v ha_nn)
        have hexp : (star (ket22 x v) ⬝ᵥ (M *ᵥ ket22 x v)).re =
            ‖x 0‖ ^ 2 * (star v ⬝ᵥ (A *ᵥ v)).re +
            ‖x 1‖ ^ 2 * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re +
            2 * (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v))).re := by
          have h1 : star (ket22 x v) ⬝ᵥ (M *ᵥ ket22 x v) =
              (star (x 0) * x 0) * (star v ⬝ᵥ (A *ᵥ v)) +
              (star (x 1) * x 1) * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)) +
              (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)) +
               star (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)))) := by
            fin_cases i <;>
              (simp only [Fin.zero_eta, Fin.mk_one, ket22, u_i, M, of_apply, dotProduct, mulVec, Pi.star_apply,
                Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul',
                star_star, star_one, star_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero,
                zero_mul, add_zero, zero_add, mul_one, one_mul]; ring)
          rw [h1, Complex.add_re, Complex.add_re]
          have hre0 : ((star (x 0) * x 0) * (star v ⬝ᵥ (A *ᵥ v))).re =
              ‖x 0‖ ^ 2 * (star v ⬝ᵥ (A *ᵥ v)).re := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
          have hre1 : ((star (x 1) * x 1) * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v))).re =
              ‖x 1‖ ^ 2 * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
          have hrec : (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)) +
              star (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)))).re =
              2 * (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v))).re := by
            rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
          rw [hre0, hre1, hrec]
        rw [hexp]
        have hcross : -(‖x 0‖ * ‖x 1‖ * ‖star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)‖) ≤
            (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v))).re := by
          have h := neg_le_of_abs_le (Complex.abs_re_le_norm (star (x 0) * x 1 * (star v ⬝ᵥ (JA' *ᵥ ket22 u_i v))))
          simpa [norm_mul] using h
        have ha_nn : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
          (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg v)).1
        have he_nn : 0 ≤ (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re := by
          have h1 := (hprod_core u_i v).1; rw [hDnorm] at h1
          have : 0 ≤ 2 * (g * ‖star V ⬝ᵥ ket22 u_i v‖) * ‖star u_i ⬝ᵥ (H *ᵥ v)‖ := by positivity
          linarith
        have hrt_le : ‖star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)‖ ≤
            Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re) :=
          Real.le_sqrt_of_sq_le hj1_le
        have ham : 2 * ‖x 0‖ * ‖x 1‖ *
            Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re) ≤
            ‖x 0‖ ^ 2 * (star v ⬝ᵥ (A *ᵥ v)).re +
            ‖x 1‖ ^ 2 * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re := by
          rw [Real.sqrt_mul ha_nn]
          have hsq : (‖x 0‖ * Real.sqrt (star v ⬝ᵥ (A *ᵥ v)).re -
              ‖x 1‖ * Real.sqrt (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith [hsq, Real.sq_sqrt ha_nn, Real.sq_sqrt he_nn]
        have hmul_rt : 2 * ‖x 0‖ * ‖x 1‖ * ‖star v ⬝ᵥ (JA' *ᵥ ket22 u_i v)‖ ≤
            2 * ‖x 0‖ * ‖x 1‖ * Real.sqrt ((star v ⬝ᵥ (A *ᵥ v)).re * (star (ket22 u_i v) ⬝ᵥ (E' *ᵥ ket22 u_i v)).re) :=
          mul_le_mul_of_nonneg_left hrt_le (by positivity)
        linarith only [hcross, hmul_rt, ham]
    have hoff := blockPos22_offdiag_frobSq hM
    simpa [M, Matrix.trace, Fin.sum_univ_two] using hoff
  have hJB'_slice (j : Fin 2) :
      ∑ i : Fin 2, ∑ k : Fin 2, ‖JB' i (k, j)‖ ^ 2 ≤
        B.trace.re * ∑ k : Fin 2, (E' (k, j) (k, j)).re := by
    let M : Mat4 := Matrix.of fun p q =>
      match p.1, q.1 with
      | 0, 0 => B p.2 q.2
      | 0, 1 => JB' p.2 (q.2, j)
      | 1, 0 => star (JB' q.2 (p.2, j))
      | 1, 1 => E' (p.2, j) (q.2, j)
    have hM : BlockPos22 M := by
      refine ⟨?_, ?_⟩
      · ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases a2 <;> simp only [M, conjTranspose_apply, of_apply]
        · simpa [conjTranspose_apply, Complex.star_def] using hB_psd.1.apply b1 b2
        · simp
        · simpa [conjTranspose_apply, Complex.star_def] using hE'_herm.apply (b1, j) (b2, j)
      · intro x u
        let v_j : Vec2 := Pi.single j 1
        have hcore := (hprod_core u v_j).2.2
        have hE'v := hE'_eval_ge u v_j
        have hDnorm : ‖(g : ℂ) * (star V ⬝ᵥ ket22 u v_j)‖ = g * ‖star V ⬝ᵥ ket22 u v_j‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
        rw [hDnorm] at hcore
        have hj2_le : ‖star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)‖ ^ 2 ≤
            (star u ⬝ᵥ (B *ᵥ u)).re * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re := by
          have hd_nn : 0 ≤ (star u ⬝ᵥ (B *ᵥ u)).re :=
            (Complex.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg u)).1
          exact hcore.trans (mul_le_mul_of_nonneg_left hE'v hd_nn)
        have hexp : (star (ket22 x u) ⬝ᵥ (M *ᵥ ket22 x u)).re =
            ‖x 0‖ ^ 2 * (star u ⬝ᵥ (B *ᵥ u)).re +
            ‖x 1‖ ^ 2 * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re +
            2 * (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j))).re := by
          have h1 : star (ket22 x u) ⬝ᵥ (M *ᵥ ket22 x u) =
              (star (x 0) * x 0) * (star u ⬝ᵥ (B *ᵥ u)) +
              (star (x 1) * x 1) * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)) +
              (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)) +
               star (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)))) := by
            fin_cases j <;>
              (simp only [Fin.zero_eta, Fin.mk_one, ket22, v_j, M, of_apply, dotProduct, mulVec, Pi.star_apply,
                Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul',
                star_star, star_one, star_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero,
                zero_mul, add_zero, zero_add, mul_one, one_mul]; ring)
          rw [h1, Complex.add_re, Complex.add_re]
          have hre0 : ((star (x 0) * x 0) * (star u ⬝ᵥ (B *ᵥ u))).re =
              ‖x 0‖ ^ 2 * (star u ⬝ᵥ (B *ᵥ u)).re := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
          have hre1 : ((star (x 1) * x 1) * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j))).re =
              ‖x 1‖ ^ 2 * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
          have hrec : (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)) +
              star (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)))).re =
              2 * (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j))).re := by
            rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
          rw [hre0, hre1, hrec]
        rw [hexp]
        have hcross : -(‖x 0‖ * ‖x 1‖ * ‖star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)‖) ≤
            (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j))).re := by
          have h := neg_le_of_abs_le (Complex.abs_re_le_norm (star (x 0) * x 1 * (star u ⬝ᵥ (JB' *ᵥ ket22 u v_j))))
          simpa [norm_mul] using h
        have hd_nn : 0 ≤ (star u ⬝ᵥ (B *ᵥ u)).re :=
          (Complex.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg u)).1
        have he_nn : 0 ≤ (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re := by
          have h1 := (hprod_core u v_j).1; rw [hDnorm] at h1
          have : 0 ≤ 2 * (g * ‖star V ⬝ᵥ ket22 u v_j‖) * ‖star u ⬝ᵥ (H *ᵥ v_j)‖ := by positivity
          linarith
        have hrt_le : ‖star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)‖ ≤
            Real.sqrt ((star u ⬝ᵥ (B *ᵥ u)).re * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re) :=
          Real.le_sqrt_of_sq_le hj2_le
        have ham : 2 * ‖x 0‖ * ‖x 1‖ *
            Real.sqrt ((star u ⬝ᵥ (B *ᵥ u)).re * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re) ≤
            ‖x 0‖ ^ 2 * (star u ⬝ᵥ (B *ᵥ u)).re +
            ‖x 1‖ ^ 2 * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re := by
          rw [Real.sqrt_mul hd_nn]
          have hsq : (‖x 0‖ * Real.sqrt (star u ⬝ᵥ (B *ᵥ u)).re -
              ‖x 1‖ * Real.sqrt (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith [hsq, Real.sq_sqrt hd_nn, Real.sq_sqrt he_nn]
        have hmul_rt : 2 * ‖x 0‖ * ‖x 1‖ * ‖star u ⬝ᵥ (JB' *ᵥ ket22 u v_j)‖ ≤
            2 * ‖x 0‖ * ‖x 1‖ * Real.sqrt ((star u ⬝ᵥ (B *ᵥ u)).re * (star (ket22 u v_j) ⬝ᵥ (E' *ᵥ ket22 u v_j)).re) :=
          mul_le_mul_of_nonneg_left hrt_le (by positivity)
        linarith only [hcross, hmul_rt, ham]
    have hoff := blockPos22_offdiag_frobSq hM
    simpa [M, Matrix.trace, Fin.sum_univ_two] using hoff
  have hJ'_bound : (∑ j : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JA' j p‖ ^ 2) +
      (∑ i : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JB' i p‖ ^ 2) ≤ b * (τ + 2 * g * h) := by
    have hJA_tot : ∑ j : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JA' j p‖ ^ 2 ≤ A.trace.re * E'.trace.re := by
      have hsum := add_le_add (hJA'_slice 0) (hJA'_slice 1)
      have hlhs : (∑ j : Fin 2, ∑ k : Fin 2, ‖JA' j (0, k)‖ ^ 2) +
          (∑ j : Fin 2, ∑ k : Fin 2, ‖JA' j (1, k)‖ ^ 2) =
          ∑ j : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JA' j p‖ ^ 2 := by
        simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      have hrhs : A.trace.re * (∑ k : Fin 2, (E' (0, k) (0, k)).re) +
          A.trace.re * (∑ k : Fin 2, (E' (1, k) (1, k)).re) = A.trace.re * E'.trace.re := by
        simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      linarith
    have hJB_tot : ∑ i : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JB' i p‖ ^ 2 ≤ B.trace.re * E'.trace.re := by
      have hsum := add_le_add (hJB'_slice 0) (hJB'_slice 1)
      have hlhs : (∑ i : Fin 2, ∑ k : Fin 2, ‖JB' i (k, 0)‖ ^ 2) +
          (∑ i : Fin 2, ∑ k : Fin 2, ‖JB' i (k, 1)‖ ^ 2) =
          ∑ i : Fin 2, ∑ p : Fin 2 × Fin 2, ‖JB' i p‖ ^ 2 := by
        simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      have hrhs : B.trace.re * (∑ k : Fin 2, (E' (k, 0) (k, 0)).re) +
          B.trace.re * (∑ k : Fin 2, (E' (k, 1) (k, 1)).re) = B.trace.re * E'.trace.re := by
        simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      linarith
    rw [hE'_tr] at hJA_tot hJB_tot
    dsimp only [b]; linarith
  -- 8. Frobenius bound `frobSq S ≤ τ^2 - z (1 + g^2) s - g^2 (2 + g^2) s^2`!
  have hC_frob : frobSq C ≤ τ ^ 2 - z * (1 + g ^ 2) * s := by
    have hE_frob : frobSq E ≤ τ ^ 2 := by
      rw [← hE_tr]; exact blockPos22_purity_le hE_bp
    by_cases hU0 : U0 = 0
    · have hz0 : z = 0 := by simp [z, hU0]
      have hEC : E = C := by simp [E, hU0]
      rw [hz0, zero_mul, zero_mul, sub_zero, ← hEC]; exact hE_frob
    · have hU0_pos : 0 < U0 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hU0)
      have hE_def : E = C + ((g * U0 : ℝ) : ℂ) • PV + ((g / U0 : ℝ) : ℂ) • F := by simp [E, hU0]
      have hEF_nn : 0 ≤ (E * F).trace.re := blockPos22_pair_kron_nonneg hE_bp hB_psd hA_psd
      have hF_frob : frobSq F ≤ U0 ^ 4 := by
        have hF_eq : frobSq F = frobSq B * frobSq A := by
          rw [frobSq_eq_sum, frobSq_eq_sum, frobSq_eq_sum]
          simp only [F, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Complex.normSq_mul]
          simp only [Fin.sum_univ_two]; ring
        rw [hF_eq]
        have hB_f := psd_frobSq_le_trace_sq hB_psd
        have hA_f := psd_frobSq_le_trace_sq hA_psd
        have hU4 : U0 ^ 4 = B.trace.re ^ 2 * A.trace.re ^ 2 := by
          dsimp only [U0]
          have h1 := Real.sq_sqrt (mul_nonneg htrA_nn htrB_nn)
          have : U0 ^ 4 = (U0 ^ 2) ^ 2 := by ring
          rw [this, h1]; ring
        rw [hU4]
        exact mul_le_mul hB_f hA_f (frobSq_nonneg _) (sq_nonneg _)
      have hF_herm : F.IsHermitian := by
        ext ⟨i, j⟩ ⟨k, l⟩
        simp only [F, Matrix.kroneckerMap_apply, conjTranspose_apply, star_mul']
        have hBik := congrFun (congrFun hB_psd.1.eq i) k
        have hAjl := congrFun (congrFun hA_psd.1.eq j) l
        simp only [conjTranspose_apply] at hBik hAjl
        rw [hBik, hAjl]
      have hPV_herm : PV.IsHermitian := by
        ext p q; simp [PV, vecMulVec_apply, conjTranspose_apply, star_mul', mul_comm]
      have hPV_frob : frobSq PV = 1 := by
        have h1 : PV * PVᴴ = PV := by
          rw [hPV_herm.eq]
          ext p q
          simp only [Matrix.mul_apply, PV, vecMulVec_apply]
          calc ∑ r : Fin 2 × Fin 2, V p * star V r * (V r * star V q)
              = (V p * star V q) * (star V ⬝ᵥ V) := by
                simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            _ = V p * star V q := by rw [hV, mul_one]
        dsimp only [frobSq]; rw [h1]
        have h2 : PV.trace = star V ⬝ᵥ V := by
          simp only [Matrix.trace, diag_apply, PV, vecMulVec_apply, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
        rw [h2, hV, Complex.one_re]
      -- Expand `frobSq (C + g*U0 • PV) = frobSq (E - (g/U0) • F)`!
      have hsub_eq : C + ((g * U0 : ℝ) : ℂ) • PV = E - ((g / U0 : ℝ) : ℂ) • F := by
        rw [hE_def]; abel
      have hlhs : frobSq (C + ((g * U0 : ℝ) : ℂ) • PV) =
          frobSq C + 2 * (g * U0) * (1 + g ^ 2) * s + (g * U0) ^ 2 := by
        have hsmul_h : (((g * U0 : ℝ) : ℂ) • PV).IsHermitian := by
          ext p q; simp only [Matrix.smul_apply, conjTranspose_apply, star_smul, Complex.star_def,
            Complex.conj_ofReal]
          have := congrFun (congrFun hPV_herm.eq p) q
          simp only [conjTranspose_apply, Complex.star_def] at this; rw [this]
        rw [frobSq_add_herm hC_herm hsmul_h]
        have htr_CPV : (C * (((g * U0 : ℝ) : ℂ) • PV)).trace.re = (g * U0) * ((1 + g ^ 2) * s) := by
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
          have h1 : (C * PV).trace = star V ⬝ᵥ (C *ᵥ V) := by
            simp only [Matrix.trace, diag_apply, Matrix.mul_apply, PV, vecMulVec_apply, dotProduct,
              mulVec, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [h1, hVCV]
        have hf_PV : frobSq (((g * U0 : ℝ) : ℂ) • PV) = (g * U0) ^ 2 := by
          dsimp only [frobSq]
          rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
            Complex.re_ofReal_mul]
          change (g * U0) ^ 2 * frobSq PV = _
          rw [hPV_frob, mul_one]
        rw [htr_CPV, hf_PV]; ring
      have hrhs : frobSq (E - ((g / U0 : ℝ) : ℂ) • F) =
          frobSq E - 2 * (g / U0) * (E * F).trace.re + (g / U0) ^ 2 * frobSq F := by
        have hsmul_h : (((g / U0 : ℝ) : ℂ) • F).IsHermitian := by
          ext p q; simp only [Matrix.smul_apply, conjTranspose_apply, star_smul, Complex.star_def,
            Complex.conj_ofReal]
          have := congrFun (congrFun hF_herm.eq p) q
          simp only [conjTranspose_apply, Complex.star_def] at this; rw [this]
        rw [frobSq_sub_herm hE_herm hsmul_h, Matrix.mul_smul, trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
        have hf_F : frobSq (((g / U0 : ℝ) : ℂ) • F) = (g / U0) ^ 2 * frobSq F := by
          dsimp only [frobSq]
          rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
            Complex.re_ofReal_mul]
        rw [hf_F]; ring
      have hterm_F : (g / U0) ^ 2 * frobSq F ≤ (g * U0) ^ 2 := by
        have h1 : (g / U0) ^ 2 * U0 ^ 4 = (g * U0) ^ 2 := by field_simp [hU0_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left hF_frob (sq_nonneg (g / U0))
        linarith
      have hterm_EF : 0 ≤ 2 * (g / U0) * (E * F).trace.re := by positivity
      have heq_f : frobSq (C + ((g * U0 : ℝ) : ℂ) • PV) = frobSq (E - ((g / U0 : ℝ) : ℂ) • F) :=
        congrArg frobSq hsub_eq
      rw [hlhs, hrhs] at heq_f
      dsimp only [z]; linarith
  -- Finally relate `frobSq C` to `frobSq S`: `frobSq C ≥ frobSq S + g^2 (2 + g^2) s^2`!
  have hS_frob : frobSq S + g ^ 2 * (2 + g ^ 2) * s ^ 2 ≤ frobSq C := by
    have hS_herm : S.IsHermitian := by
      dsimp only [S, condCornerS]
      ext p q
      have h1 : (cornerRInv g V * C * cornerRInv g V)ᴴ = cornerRInv g V * C * cornerRInv g V := by
        rw [conjTranspose_mul, conjTranspose_mul, hRi_herm.eq, hC_herm.eq, Matrix.mul_assoc]
      exact congrFun (congrFun h1 p) q
    have htr_C2 : frobSq C = ((S + ((g ^ 2 : ℝ) : ℂ) • (PV * S)) * (S + ((g ^ 2 : ℝ) : ℂ) • (PV * S))).trace.re := by
      rw [frobSq_eq_tr2 hC_herm, tr2, hC_eq]
      have hcyc : ((cornerR g V * S * cornerR g V) * (cornerR g V * S * cornerR g V)).trace =
          ((cornerR g V * cornerR g V * S) * (cornerR g V * cornerR g V * S)).trace := by
        calc ((cornerR g V * S * cornerR g V) * (cornerR g V * S * cornerR g V)).trace
            = ((cornerR g V * S * cornerR g V * cornerR g V * S) * cornerR g V).trace := by
              simp only [Matrix.mul_assoc]
          _ = (cornerR g V * (cornerR g V * S * cornerR g V * cornerR g V * S)).trace :=
              Matrix.trace_mul_comm _ _
          _ = ((cornerR g V * cornerR g V * S) * (cornerR g V * cornerR g V * S)).trace := by
              simp only [Matrix.mul_assoc]
      rw [hcyc, hR2, add_mul, Matrix.one_mul, smul_mul_assoc]
    have hSV_sq : s ^ 2 ≤ (S * PV * S).trace.re := by
      -- `(S * PV * S).trace = ‖S *ᵥ V‖^2 ≥ |⟨V, S V⟩|^2 = s^2` by Cauchy-Schwarz!
      have h1 : (S * PV * S).trace = star (S *ᵥ V) ⬝ᵥ (S *ᵥ V) := by
        have h2 : (S * PV * S).trace = (PV * (S * S)).trace := by
          calc (S * PV * S).trace = (S * (PV * S)).trace := by rw [Matrix.mul_assoc]
            _ = (PV * S * S).trace := Matrix.trace_mul_comm _ _
            _ = (PV * (S * S)).trace := by rw [Matrix.mul_assoc]
        rw [h2]
        have h3 : (PV * (S * S)).trace = star V ⬝ᵥ ((S * S) *ᵥ V) := by
          simp only [Matrix.trace, diag_apply, Matrix.mul_apply, PV, vecMulVec_apply, dotProduct,
            mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => by ring
        rw [h3, ← mulVec_mulVec]
        exact star_dot_herm_mulVec hS_herm V (S *ᵥ V)
      rw [h1]
      -- Cauchy-Schwarz: `|⟨V, S V⟩|^2 ≤ (‖V‖^2) * (‖S V‖^2) = ‖S V‖^2`!
      have hcs : (∑ p : Fin 2 × Fin 2, ‖V p‖ * ‖(S *ᵥ V) p‖) ^ 2 ≤
          (∑ p : Fin 2 × Fin 2, ‖V p‖ ^ 2) * (∑ p : Fin 2 × Fin 2, ‖(S *ᵥ V) p‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖V p‖) (fun p => ‖(S *ᵥ V) p‖)
      have hV_norm : ∑ p : Fin 2 × Fin 2, ‖V p‖ ^ 2 = 1 := by
        have := congrArg Complex.re hV
        simpa [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.re_sum] using this
      have hSV_norm : (star (S *ᵥ V) ⬝ᵥ (S *ᵥ V)).re = ∑ p : Fin 2 × Fin 2, ‖(S *ᵥ V) p‖ ^ 2 := by
        simp [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.re_sum]
      have hs_le : |s| ≤ ∑ p : Fin 2 × Fin 2, ‖V p‖ * ‖(S *ᵥ V) p‖ := by
        calc |s| = |(star V ⬝ᵥ (S *ᵥ V)).re| := rfl
          _ ≤ ‖star V ⬝ᵥ (S *ᵥ V)‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ p : Fin 2 × Fin 2, ‖star (V p) * (S *ᵥ V) p‖ := norm_sum_le _ _
          _ = ∑ p : Fin 2 × Fin 2, ‖V p‖ * ‖(S *ᵥ V) p‖ := by
              refine Finset.sum_congr rfl fun p _ => by simp [norm_mul]
      rw [hSV_norm]
      rw [hV_norm, one_mul] at hcs
      have hsq : s ^ 2 ≤ (∑ p : Fin 2 × Fin 2, ‖V p‖ * ‖(S *ᵥ V) p‖) ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg s) hs_le
        rw [← sq, ← sq, sq_abs] at this; exact this
      exact hsq.trans hcs
    have hPVSPVS : (PV * S * (PV * S)).trace.re = s ^ 2 := by
      have h1 : PV * S * PV = (star V ⬝ᵥ (S *ᵥ V)) • PV := by
        ext p q
        simp only [Matrix.mul_apply, PV, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
          mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring
      have h2 : (PV * S * (PV * S)).trace = (star V ⬝ᵥ (S *ᵥ V)) * (star V ⬝ᵥ (S *ᵥ V)) := by
        rw [← Matrix.mul_assoc, h1, smul_mul_assoc, trace_smul, smul_eq_mul]
        congr 1
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, PV, vecMulVec_apply, dotProduct,
          mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [h2, Complex.mul_re]
      have him : (star V ⬝ᵥ (S *ᵥ V)).im = 0 := by
        have hconj : star (star V ⬝ᵥ (S *ᵥ V)) = star V ⬝ᵥ (S *ᵥ V) := by
          have hst : star (star V ⬝ᵥ (S *ᵥ V)) = star (S *ᵥ V) ⬝ᵥ V := by
            simp [dotProduct, star_sum, star_mul', mul_comm]
          rw [hst, ← star_dot_herm_mulVec hS_herm V V]
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this; linarith
      rw [him]; dsimp only [s]; ring
    have hexp_C2 : ((S + ((g ^ 2 : ℝ) : ℂ) • (PV * S)) * (S + ((g ^ 2 : ℝ) : ℂ) • (PV * S))).trace.re =
        frobSq S + 2 * g ^ 2 * (S * PV * S).trace.re + g ^ 4 * s ^ 2 := by
      rw [add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
        trace_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul,
        frobSq_eq_tr2 hS_herm, tr2, hPVSPVS]
      have hcyc1 : (S * (PV * S)).trace = (S * PV * S).trace := by rw [Matrix.mul_assoc]
      have hcyc2 : (PV * S * S).trace = (S * PV * S).trace := by
        calc (PV * S * S).trace = (S * (PV * S)).trace := Matrix.trace_mul_comm _ _
          _ = (S * PV * S).trace := by rw [Matrix.mul_assoc]
      rw [hcyc1, hcyc2]; ring
    rw [htr_C2, hexp_C2]
    nlinarith [sq_nonneg g, hSV_sq]
  exact ⟨hA_psd, hB_psd, hz_nn, hz_le, hs_le_c, h2gh_le_τ, hJ'_bound, by linarith⟩

/-! ### 5. `a22886` Lemma `lem:elementary` (`eq:elementary`) -/

def Astar (g : ℝ) : ℝ := 2 + (g ^ 2 + g⁻¹ ^ 2) / 2
def Bstar (g : ℝ) : ℝ := 1 + 4 * g + g ^ 2
def Lstar (g : ℝ) : ℝ := (1 + g ^ 2) * (4 + g + g⁻¹) / 2

set_option maxHeartbeats 800000 in
/-- Pure scalar proof of `lem:elementary` (`main.tex:1569-1613`): from the `lem:blocks`
quantities `(b, c, s, z, h, τ)` with `b + c = 1`, `0 ≤ b`, `0 ≤ z ≤ g b`, `s ≤ c`, `0 ≤ h`,
`2 g h ≤ τ`, `τ = c + g^2 s + z`, `tr K^2 ≤ b^2 - z^2/(2 g^2) + 2 h^2 + 2 b (τ + 2 g h) +
τ^2 - z (1 + g^2) s - g^2 (2 + g^2) s^2`, deduce `tr K^2 ≤ max {3, A_*, B_*, L_*}` for
`0 < g ≤ 0.715`, and `≤ 4.93` on `0.42 ≤ g ≤ 0.715`. -/
theorem lem_elementary_scalar {g b c s z h τ K2 : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 0.715)
    (hb0 : 0 ≤ b) (hbc : b + c = 1)
    (hz0 : 0 ≤ z) (hzb : z ≤ g * b) (hsc : s ≤ c)
    (hh0 : 0 ≤ h) (h2gh : 2 * g * h ≤ τ) (hτ_def : τ = c + g ^ 2 * s + z)
    (hK2 : K2 ≤ b ^ 2 - z ^ 2 / (2 * g ^ 2) + 2 * h ^ 2 + 2 * b * (τ + 2 * g * h) +
      τ ^ 2 - z * (1 + g ^ 2) * s - g ^ 2 * (2 + g ^ 2) * s ^ 2) :
    K2 ≤ max (max 3 (Astar g)) (max (Bstar g) (Lstar g)) := by
  have hτ0 : 0 ≤ τ := by nlinarith
  have hstep1 : K2 ≤ b ^ 2 - z ^ 2 / (2 * g ^ 2) + 4 * b * τ + (1 + 1 / (2 * g ^ 2)) * τ ^ 2 -
      z * (1 + g ^ 2) * s - g ^ 2 * (2 + g ^ 2) * s ^ 2 := by
    have hh2 : 2 * h ^ 2 ≤ τ ^ 2 / (2 * g ^ 2) := by
      have h1 : (2 * g * h) ^ 2 ≤ τ ^ 2 := mul_self_le_mul_self (by positivity) h2gh |>
        fun h' => by simpa [sq] using h'
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h1]
    have hrew : (1 + 1 / (2 * g ^ 2)) * τ ^ 2 = τ ^ 2 + τ ^ 2 / (2 * g ^ 2) := by ring
    rw [hrew]
    nlinarith only [hK2, hh2, h2gh, hb0]
  -- Case 1: `0.25 ≤ g` or `0 ≤ c` → increasing in `s` up to `s = c`, then in `z` up to `z = g b`!
  by_cases hcase : 0.25 ≤ g ∨ 0 ≤ c
  · -- First show `c ≥ -g b / (1 + g^2)`:
    have hc_ge : -(g * b) ≤ (1 + g ^ 2) * c := by nlinarith only [hτ0, hτ_def, hsc, hzb, sq_nonneg g]
    -- Show `f(s) ≤ f(c)` where `f(s) = 4 b τ + (1 + 1/(2 g^2)) τ^2 - z(1+g^2)s - g^2(2+g^2)s^2`!
    -- Derivative in `s`: `4 b g^2 + 2 (1 + 1/(2 g^2)) g^2 τ - z (1 + g^2) - 2 g^2 (2 + g^2) s`
    -- `= 4 b g^2 + (2 g^2 + 1)(c + g^2 s + z) - z (1 + g^2) - 2 g^2 (2 + g^2) s`
    -- `= 4 b g^2 + (1 + 2 g^2) c + g^2 z - g^2 (3) s`? Wait: compute exact difference `f(c) - f(s)`!
    let τ_c := (1 + g ^ 2) * c + z
    have hdiff_s : (4 * b * τ_c + (1 + 1 / (2 * g ^ 2)) * τ_c ^ 2 - z * (1 + g ^ 2) * c -
        g ^ 2 * (2 + g ^ 2) * c ^ 2) -
        (4 * b * τ + (1 + 1 / (2 * g ^ 2)) * τ ^ 2 - z * (1 + g ^ 2) * s -
        g ^ 2 * (2 + g ^ 2) * s ^ 2) =
        (c - s) * (4 * b * g ^ 2 + (1 - g ^ 2) * c + g ^ 2 * z + (3 * g ^ 2 / 2) * (c - s)) := by
      have hg2 : g ^ 2 ≠ 0 := (sq_pos_of_pos hg0).ne'
      dsimp only [τ_c]; rw [hτ_def]
      field_simp [hg2]; ring
    have hfs_le : 4 * b * τ + (1 + 1 / (2 * g ^ 2)) * τ ^ 2 - z * (1 + g ^ 2) * s -
        g ^ 2 * (2 + g ^ 2) * s ^ 2 ≤
        4 * b * τ_c + (1 + 1 / (2 * g ^ 2)) * τ_c ^ 2 - z * (1 + g ^ 2) * c -
        g ^ 2 * (2 + g ^ 2) * c ^ 2 := by
      have hfac_nn : 0 ≤ 4 * b * g ^ 2 + (1 - g ^ 2) * c + g ^ 2 * z + (3 * g ^ 2 / 2) * (c - s) := by
        rcases hcase with hg25 | hc0
        · -- `g ≥ 0.25`, `g ≤ 0.715`: `4 b g^2 + (1 - g^2) c ≥ b (4 g^2 - (1 - g^2) g / (1 + g^2))`!
          have h1 : 0 ≤ (1 - g ^ 2) * ((1 + g ^ 2) * c + g * b) :=
            mul_nonneg (by nlinarith) (by linarith)
          have h2 : (1 + g ^ 2) * (4 * b * g ^ 2 + (1 - g ^ 2) * c) =
              (1 - g ^ 2) * ((1 + g ^ 2) * c + g * b) + b * g * (4 * g + 4 * g ^ 3 - 1 + g ^ 2) := by
            ring
          have h3 : 0 ≤ 4 * g + 4 * g ^ 3 - 1 + g ^ 2 := by nlinarith
          have h4 : 0 ≤ (1 + g ^ 2) * (4 * b * g ^ 2 + (1 - g ^ 2) * c) := by nlinarith
          have h5 : 0 ≤ 4 * b * g ^ 2 + (1 - g ^ 2) * c :=
            nonneg_of_mul_nonneg_right h4 (by positivity)
          nlinarith only [h5, hsc, hz0, sq_nonneg g]
        · have h1 : 0 ≤ (1 - g ^ 2) * c := mul_nonneg (by nlinarith) hc0
          nlinarith only [hb0, hz0, hsc, h1, sq_nonneg g]
      have hprod_nn : 0 ≤ (c - s) * (4 * b * g ^ 2 + (1 - g ^ 2) * c + g ^ 2 * z + (3 * g ^ 2 / 2) * (c - s)) :=
        mul_nonneg (by linarith) hfac_nn
      linarith only [hdiff_s, hprod_nn]
    -- Now increase `z` up to `z_max = g * b`!
    let Qz (x : ℝ) : ℝ :=
      b ^ 2 - x ^ 2 / (2 * g ^ 2) + 4 * b * ((1 + g ^ 2) * c + x) +
      (1 + 1 / (2 * g ^ 2)) * ((1 + g ^ 2) * c + x) ^ 2 - x * (1 + g ^ 2) * c -
      g ^ 2 * (2 + g ^ 2) * c ^ 2
    have hQz_diff : Qz (g * b) - Qz z =
        (g * b - z) * (4 * b + (2 + g ^ 2 + g⁻¹ ^ 2) * c + (g * b + z)) := by
      dsimp only [Qz]
      have hg2 : g ^ 2 ≠ 0 := (sq_pos_of_pos hg0).ne'
      field_simp [hg2]; ring
    have hQz_le : Qz z ≤ Qz (g * b) := by
      have hlin_nn : 0 ≤ 4 * b + (2 + g ^ 2 + g⁻¹ ^ 2) * c + (g * b + z) := by
        by_cases hc0 : 0 ≤ c
        · have : 0 ≤ (2 + g ^ 2 + g⁻¹ ^ 2) * c := by positivity
          nlinarith
        · push Not at hc0
          -- Since `c < 0`, `z ≥ -(1 + g^2) c` (from `0 ≤ τ ≤ (1 + g^2) c + z`)!
          have hz_ge_c : -((1 + g ^ 2) * c) ≤ z := by nlinarith only [hτ0, hτ_def, hsc, sq_nonneg g]
          have h1 : (2 + g ^ 2 + g⁻¹ ^ 2) * c + z ≥ (1 + g⁻¹ ^ 2) * c := by linarith
          -- Also `-(1 + g^2) * c ≤ g * b`, so `(1 + g⁻¹^2) * c = ((1 + g^2) / g^2) * c ≥ -b / g`!
          have h2 : -(b / g) ≤ (1 + g⁻¹ ^ 2) * c := by
            have hid : (1 + g⁻¹ ^ 2) * c = ((1 + g ^ 2) * c) / g ^ 2 := by
              field_simp [hg0.ne']; ring
            rw [hid, show -(b / g) = -(g * b) / g ^ 2 by field_simp [hg0.ne']]
            exact div_le_div_of_nonneg_right hc_ge (sq_nonneg g)
          -- Wait: is `4 b - b / g + g b ≥ 0`?! For `g ≥ 0.25`: `4 - 1/g + g ≥ 4 - 4 + 0.25 > 0`!
          have hg25 : 0.25 ≤ g := hcase.resolve_right (not_le.mpr hc0)
          have h3 : 0 ≤ 4 * b - b / g + g * b := by
            have : 4 * g - 1 + g ^ 2 ≥ 0 := by nlinarith
            have hmul : 0 ≤ b * (4 * g - 1 + g ^ 2) / g := by positivity
            have heq : b * (4 * g - 1 + g ^ 2) / g = 4 * b - b / g + g * b := by
              field_simp [hg0.ne']
            linarith
          linarith
      have : 0 ≤ (g * b - z) * (4 * b + (2 + g ^ 2 + g⁻¹ ^ 2) * c + (g * b + z)) :=
        mul_nonneg (by linarith) hlin_nn
      linarith only [hQz_diff, this]
    -- At `z = g * b`: `Qz (g * b) = A_* c^2 + 2 L_* b c + B_* b^2`!
    have hQz_form : Qz (g * b) = Astar g * c ^ 2 + 2 * Lstar g * b * c + Bstar g * b ^ 2 := by
      dsimp only [Qz, Astar, Bstar, Lstar]
      have hg2 : g ^ 2 ≠ 0 := (sq_pos_of_pos hg0).ne'
      field_simp [hg0.ne', hg2]; ring
    have hK2_quad : K2 ≤ Astar g * c ^ 2 + 2 * Lstar g * b * c + Bstar g * b ^ 2 := by
      have h1 : K2 ≤ Qz z := by dsimp only [Qz]; linarith only [hstep1, hfs_le]
      linarith only [h1, hQz_le, hQz_form]
    -- Split `b ≤ 1` vs `b > 1`!
    let M := max (max 3 (Astar g)) (max (Bstar g) (Lstar g))
    have h3M : 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hAM : Astar g ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hBM : Bstar g ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hLM : Lstar g ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    by_cases hb1 : b ≤ 1
    · have hc0 : 0 ≤ c := by linarith
      have hsum1 : c ^ 2 + 2 * b * c + b ^ 2 = 1 := by nlinarith only [hbc]
      have h1 : Astar g * c ^ 2 + 2 * Lstar g * b * c + Bstar g * b ^ 2 ≤
          M * (c ^ 2 + 2 * b * c + b ^ 2) := by
        have hbc_nn : 0 ≤ 2 * b * c := by positivity
        nlinarith [sq_nonneg c, sq_nonneg b, hbc_nn, hAM, hBM, hLM]
      rw [hsum1, mul_one] at h1
      linarith
    · push Not at hb1
      -- `1 < b ≤ b_max = (1 + g^2) / (1 + g^2 - g)`!
      have hden_pos : 0 < 1 + g ^ 2 - g := by nlinarith [sq_nonneg (g - 1 / 2)]
      let bmax := (1 + g ^ 2) / (1 + g ^ 2 - g)
      have hb_le_max : b ≤ bmax := by
        rw [le_div_iff₀ hden_pos]
        have : c = 1 - b := by linarith
        nlinarith only [hc_ge, this]
      -- The quadratic `q(b) = A_* (1-b)^2 + 2 L_* b (1-b) + B_* b^2` has `q'(1) = 2(B_* - L_*) ≤ 0`,
      -- so on `[1, bmax]` it is bounded by `max(q(1), q(bmax))`!
      have hq1 : Astar g * (1 - 1) ^ 2 + 2 * Lstar g * 1 * (1 - 1) + Bstar g * 1 ^ 2 = Bstar g := by ring
      have hBL : Bstar g ≤ Lstar g := by
        have h1 : 2 * g * (Lstar g - Bstar g) = (1 - g) ^ 2 * (1 + 4 * g + g ^ 2) := by
          dsimp only [Bstar, Lstar]; field_simp [hg0.ne']; ring
        have h2 : 0 ≤ (1 - g) ^ 2 * (1 + 4 * g + g ^ 2) := by positivity
        nlinarith only [h1, h2, hg0]
      -- Value at `bmax`: `q(bmax) = (1/2 + g^2 / (1 + g^2)^2) * bmax^2 ≤ 3`!
      have hqmax : Astar g * (1 - bmax) ^ 2 + 2 * Lstar g * bmax * (1 - bmax) + Bstar g * bmax ^ 2 ≤ 3 := by
        have hval : Astar g * (1 - bmax) ^ 2 + 2 * Lstar g * bmax * (1 - bmax) + Bstar g * bmax ^ 2 =
            ((1 + g ^ 2) ^ 2 + 2 * g ^ 2) / (2 * (1 + g ^ 2 - g) ^ 2) := by
          dsimp only [Astar, Bstar, Lstar, bmax]
          field_simp [hg0.ne', hden_pos.ne']; ring
        rw [hval, div_le_iff₀ (by positivity)]
        have hSOS : 6 * (1 + g ^ 2 - g) ^ 2 - ((1 + g ^ 2) ^ 2 + 2 * g ^ 2) =
            5 * (g - 1) ^ 4 + 8 * g * (g - 1) ^ 2 := by ring
        have : 0 ≤ 5 * (g - 1) ^ 4 + 8 * g * (g - 1) ^ 2 := by positivity
        linarith only [hSOS, this]
      -- Since `q(b)` is a quadratic with `q'(1) = 2(B_* - L_*) ≤ 0`, either `q` is convex (max at endpoint `1` or `bmax`)
      -- or concave (`q'' < 0` and `q'(1) ≤ 0` ⇒ decreasing on `[1, bmax]` ⇒ `q(b) ≤ q(1)`)!
      -- Unified identity for ANY quadratic `q(b) = α (b - 1)^2 + β (b - 1) + γ` with `β ≤ 0` on `[1, bmax]`:
      -- `(bmax - 1) * q(b) = (bmax - b) * q(1) + (b - 1) * q(bmax) - α * (bmax - 1) * (b - 1) * (bmax - b)`!
      -- Wait: if `α ≥ 0` that directly gives `q(b) ≤ max(q(1), q(bmax))`; if `α < 0` then `β ≤ 0` gives `q(b) ≤ q(1)` directly!
      let qf (x : ℝ) : ℝ := Astar g * (1 - x) ^ 2 + 2 * Lstar g * x * (1 - x) + Bstar g * x ^ 2
      have hqf_eq : Astar g * c ^ 2 + 2 * Lstar g * b * c + Bstar g * b ^ 2 = qf b := by
        dsimp only [qf]; rw [show c = 1 - b by linarith]
      have hqf_quad (x : ℝ) :
          qf x = (Astar g - 2 * Lstar g + Bstar g) * (x - 1) ^ 2 +
            2 * (Bstar g - Lstar g) * (x - 1) + Bstar g := by
        dsimp only [qf]; ring
      have hqf_le : qf b ≤ max (qf 1) (qf bmax) := by
        by_cases hα : 0 ≤ Astar g - 2 * Lstar g + Bstar g
        · have hbmax_gt1 : 0 < bmax - 1 := by
            dsimp only [bmax]; rw [sub_pos, one_lt_div hden_pos]; linarith
          have hconv : (bmax - 1) * qf b =
              (bmax - b) * qf 1 + (b - 1) * qf bmax -
              (Astar g - 2 * Lstar g + Bstar g) * (bmax - 1) * (b - 1) * (bmax - b) := by
            rw [hqf_quad b, hqf_quad 1, hqf_quad bmax]; ring
          have hrem_nn : 0 ≤ (Astar g - 2 * Lstar g + Bstar g) * (bmax - 1) * (b - 1) * (bmax - b) :=
            mul_nonneg (mul_nonneg (mul_nonneg hα hbmax_gt1.le) (by linarith)) (by linarith)
          have hle_max : (bmax - b) * qf 1 + (b - 1) * qf bmax ≤
              (bmax - 1) * max (qf 1) (qf bmax) := by
            have h1 := mul_le_mul_of_nonneg_left (le_max_left (qf 1) (qf bmax)) (by linarith : 0 ≤ bmax - b)
            have h2 := mul_le_mul_of_nonneg_left (le_max_right (qf 1) (qf bmax)) (by linarith : 0 ≤ b - 1)
            linarith
          nlinarith only [hconv, hrem_nn, hle_max, hbmax_gt1]
        · push Not at hα
          have hle1 : qf b ≤ qf 1 := by
            rw [hqf_quad b, hqf_quad 1]
            have h1 : (Astar g - 2 * Lstar g + Bstar g) * (b - 1) ^ 2 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hα.le (sq_nonneg _)
            have h2 : 2 * (Bstar g - Lstar g) * (b - 1) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            linarith
          exact hle1.trans (le_max_left _ _)
      have hqf1_le : qf 1 ≤ M := by dsimp only [qf]; rw [hq1]; exact hBM
      have hqfm_le : qf bmax ≤ M := hqmax.trans h3M
      have hmax_le : max (qf 1) (qf bmax) ≤ M := max_le hqf1_le hqfm_le
      linarith only [hK2_quad, hqf_eq, hqf_le, hmax_le]
  · -- Case 2: `g < 0.25` and `c < 0`!
    push Not at hcase
    obtain ⟨hg25, hc_neg⟩ := hcase
    -- `τ = c + g^2 s + z ≤ z ≤ g b` (since `s ≤ c < 0`), `h ≤ τ / (2 g) ≤ b / 2`,
    -- and completing the square in `-z (1 + g^2) s - g^2 (2 + g^2) s^2 ≤ z^2 (1 + g^2)^2 / (4 g^2 (2 + g^2)) ≤ 0.17 b^2`!
    have hs_neg : s < 0 := by linarith only [hsc, hc_neg]
    have hτ_le_z : τ ≤ z := by nlinarith only [hτ_def, hc_neg, hs_neg, sq_nonneg g]
    have hτ_le_gb : τ ≤ g * b := by linarith only [hτ_le_z, hzb]
    have hh_le_U0 : 2 * g * h ≤ z := by linarith only [h2gh, hτ_le_z]
    have hcomp_s : -(z * (1 + g ^ 2) * s) - g ^ 2 * (2 + g ^ 2) * s ^ 2 ≤ 0.17 * b ^ 2 := by
      have hsq : -(z * (1 + g ^ 2) * s) - g ^ 2 * (2 + g ^ 2) * s ^ 2 ≤
          z ^ 2 * (1 + g ^ 2) ^ 2 / (4 * g ^ 2 * (2 + g ^ 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have hid : z ^ 2 * (1 + g ^ 2) ^ 2 -
            (-(z * (1 + g ^ 2) * s) - g ^ 2 * (2 + g ^ 2) * s ^ 2) * (4 * g ^ 2 * (2 + g ^ 2)) =
            (z * (1 + g ^ 2) + 2 * g ^ 2 * (2 + g ^ 2) * s) ^ 2 := by ring
        nlinarith only [hid, sq_nonneg (z * (1 + g ^ 2) + 2 * g ^ 2 * (2 + g ^ 2) * s)]
      have hz2 : z ^ 2 ≤ g ^ 2 * b ^ 2 := by
        have := mul_self_le_mul_self hz0 hzb; nlinarith only [this]
      have hfrac : z ^ 2 * (1 + g ^ 2) ^ 2 / (4 * g ^ 2 * (2 + g ^ 2)) ≤ 0.17 * b ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hg2_le : g ^ 2 ≤ 0.0625 := by nlinarith only [hg0, hg25]
        have h1 : (1 + g ^ 2) ^ 2 ≤ 0.17 * (4 * (2 + g ^ 2)) := by nlinarith only [hg2_le, sq_nonneg g]
        have h2 : z ^ 2 * (1 + g ^ 2) ^ 2 ≤ (g ^ 2 * b ^ 2) * (1 + g ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hz2 (by positivity)
        have h3 : (g ^ 2 * b ^ 2) * (1 + g ^ 2) ^ 2 ≤ (g ^ 2 * b ^ 2) * (0.17 * (4 * (2 + g ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith only [h2, h3]
      linarith only [hsq, hfrac]
    have hK2_b : K2 ≤ (1 + 4 * g + g ^ 2 + 0.17) * b ^ 2 := by
      -- Notice `-z^2/(2 g^2) + 2 h^2 ≤ 0` since `2 g h ≤ z`, and `2 b (τ + 2 g h) ≤ 4 g b^2`, `τ^2 ≤ g^2 b^2`!
      have hhz : 2 * h ^ 2 ≤ z ^ 2 / (2 * g ^ 2) := by
        have h1 : (2 * g * h) ^ 2 ≤ z ^ 2 := mul_self_le_mul_self (by positivity) hh_le_U0 |>
          fun h' => by simpa [sq] using h'
        rw [le_div_iff₀ (by positivity)]; nlinarith only [h1]
      have hτ2 : τ ^ 2 ≤ g ^ 2 * b ^ 2 := by
        have := mul_self_le_mul_self hτ0 hτ_le_gb; nlinarith only [this]
      nlinarith only [hK2, hhz, hτ_le_gb, h2gh, hτ2, hcomp_s, hb0]
    -- Also `b = 1 - c ≤ 1 + g b / (1 + g^2)` ⇒ `b ≤ (1 + g^2) / (1 + g^2 - g) ≤ 1.32` for `g < 0.25`!
    have hc_ge : -(g * b) ≤ (1 + g ^ 2) * c := by nlinarith only [hτ0, hτ_def, hsc, hzb, sq_nonneg g]
    have hb_le : b ≤ 1.32 := by
      have : c = 1 - b := by linarith only [hbc]
      have h1 : (1 + g ^ 2 - g) * b ≤ 1 + g ^ 2 := by nlinarith only [hc_ge, this]
      have h2 : 1 + g ^ 2 ≤ 1.32 * (1 + g ^ 2 - g) := by nlinarith only [hg0, hg25, sq_nonneg g]
      have h3 : 0 < 1 + g ^ 2 - g := by nlinarith only [hg0, hg25, sq_nonneg g]
      nlinarith only [h1, h2, h3]
    have hK2_lt : K2 ≤ 4.62 := by
      have hb2 : b ^ 2 ≤ 1.32 ^ 2 := by nlinarith only [hb0, hb_le]
      have hcoef : 1 + 4 * g + g ^ 2 + 0.17 ≤ 2.24 := by nlinarith only [hg0, hg25]
      nlinarith only [hK2_b, hb2, hcoef, sq_nonneg b]
    have hA_gt : 4.62 ≤ Astar g := by
      dsimp only [Astar]
      have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg0
      have hinv : 16 ≤ g⁻¹ ^ 2 := by
        rw [inv_pow, ← one_div, le_div_iff₀ hg2]; nlinarith only [hg0, hg25]
      linarith only [hinv, hg2]
    exact hK2_lt.trans (hA_gt.trans ((le_max_right _ _).trans (le_max_left _ _)))

/-- Rational endpoint comparison of `lem:elementary` (`constants.py`): for `0.42 ≤ g ≤ 0.715`,
`max {3, A_*, B_*, L_*} ≤ 4.93`. -/
theorem elementary_493 {g : ℝ} (hlo : 0.42 ≤ g) (hhi : g ≤ 0.715) :
    max (max 3 (Astar g)) (max (Bstar g) (Lstar g)) ≤ 4.93 := by
  have hg0 : 0 < g := by linarith
  have hA : Astar g ≤ 4.93 := by
    dsimp only [Astar]
    rw [inv_pow]
    have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg0
    have h1 : (g ^ 2) * (2 + (g ^ 2 + 1 / g ^ 2) / 2) ≤ (g ^ 2) * 4.93 := by
      have hid : g ^ 2 * (2 + (g ^ 2 + 1 / g ^ 2) / 2) = 2 * g ^ 2 + (g ^ 4 + 1) / 2 := by
        field_simp [hg2.ne']
      rw [hid]
      -- `5.86 g^2 - g^4 - 1 ≥ 0` on `[0.42, 0.715]` (concave in `g^2`!):
      have hg2_lo : 0.42 ^ 2 ≤ g ^ 2 := by nlinarith
      have hg2_hi : g ^ 2 ≤ 0.715 ^ 2 := by nlinarith
      nlinarith only [hg2_lo, hg2_hi, mul_nonneg (sub_nonneg.mpr hg2_lo) (sub_nonneg.mpr hg2_hi)]
    rw [← one_div]
    nlinarith only [h1, hg2]
  have hB : Bstar g ≤ 4.93 := by dsimp only [Bstar]; nlinarith
  have hL : Lstar g ≤ 4.93 := by
    dsimp only [Lstar]
    have h1 : 2 * g * ((1 + g ^ 2) * (4 + g + g⁻¹) / 2) ≤ 2 * g * 4.93 := by
      have hid : 2 * g * ((1 + g ^ 2) * (4 + g + g⁻¹) / 2) = (1 + g ^ 2) * (4 * g + g ^ 2 + 1) := by
        field_simp [hg0.ne']
      rw [hid]
      -- Check `9.86 g - (1 + g^2)(1 + 4g + g^2) = -1 + 5.86 g - 2 g^2 - 4 g^3 - g^4 ≥ 0` on `[0.42, 0.715]`!
      -- Notice second derivative `-4 - 24 g - 12 g^2 < 0` ⇒ CONCAVE on `[0.42, 0.715]`!
      -- Check endpoints:
      -- At `g = 0.42`: `-1 + 2.4612 - 0.3528 - 0.296352 - 0.031117 = +0.7809 > 0`!
      -- At `g = 0.715`: `-1 + 4.1899 - 1.02245 - 1.4621035 - 0.261351 = +0.4440 > 0`!
      -- Even simpler: bound `g^3 ≤ 0.715 g^2`, `g^4 ≤ 0.715^2 g^2`? Check at `0.715` exact!
      -- Actually `g ≤ 0.715` gives `4 g^3 + g^4 ≤ (4 * 0.715 + 0.715^2) g^2 = 3.371225 g^2`,
      -- so we need `-1 + 5.86 g - 5.371225 g^2 ≥ 0` on `[0.42, 0.715]`!
      -- Check: at `0.42`: `-1 + 2.4612 - 0.9475 = +0.5137 > 0`; at `0.715`: `-1 + 4.1899 - 2.7459 = +0.4440 > 0`!!
      have hdeg : 4 * g ^ 3 + g ^ 4 ≤ (4 * 0.715 + 0.715 ^ 2) * g ^ 2 := by
        have h3 : g ^ 3 ≤ 0.715 * g ^ 2 := by nlinarith [sq_nonneg g]
        have h4 : g ^ 4 ≤ 0.715 ^ 2 * g ^ 2 := by
          have : g ^ 2 ≤ 0.715 ^ 2 := by nlinarith
          nlinarith [sq_nonneg g]
        linarith
      have hquad : 0 ≤ -1 + 5.86 * g - (2 + 4 * 0.715 + 0.715 ^ 2) * g ^ 2 := by
        nlinarith only [hlo, hhi, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
      linarith
    nlinarith only [h1, hg0]
  exact max_le (max_le (by norm_num) hA) (max_le hB hL)

/-- Conditional norm certificate interface (`a22886` Lemma `lem:norm-cert`, `eq:norm-cert`):
to be discharged unconditionally by our pure-kernel `norm402` + `norm368` Bernstein certificates. -/
def NormCertHyp : Prop :=
  ∀ (s : T → ℝ) (K : Big),
    s 0 = 1 → 0 ≤ s 2 → s 2 ≤ s 1 → s 1 ≤ 1 →
    ConditionalAt s K →
    (0.71 ≤ s 1 ^ 2 + s 2 ^ 2 → frobSq K ≤ 3.68 * (K.trace.re) ^ 2) ∧
    (0.51 ≤ s 1 ^ 2 + s 2 ^ 2 → s 1 ^ 2 + s 2 ^ 2 ≤ 0.71 → frobSq K ≤ 4.02 * (K.trace.re) ^ 2)

#print axioms decomposable_two_two
#print axioms blockPos22_purity_le
#print axioms blockPos22_offdiag_frobSq
#print axioms exists_unit_balance2
#print axioms blkJ_frobSq_le
#print axioms blkD_add_blkH_le
#print axioms lem_physical_diagonal
#print axioms lem_blocks
#print axioms lem_elementary_scalar
#print axioms elementary_493
end Qutrit.ConditionalBlocks
