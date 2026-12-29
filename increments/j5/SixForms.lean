import FourthGaussian
import Qutrit

/-! Formalization of `a22886` Lemma `lem:forms` (all 69 nonnegative quadratic forms
for a conditional form `C` at a Schmidt vector `ψ`) and Lemma `lem:admissible`
(admissible projection lists and the six convex weights summing to `tr C`).

Conventions:
- Reuses `Qutrit.T`, `Qutrit.C`, `Qutrit.Big`, `Qutrit.Small`, `Qutrit.Wick.BlockPositive`,
  `Qutrit.Wick.allAvg`, `Qutrit.Wick.pairMon`, `Qutrit.Wick.same`, `Qutrit.Wick.all_mon`,
  `Qutrit.Fourth.frobSq`, `Qutrit.Feasible`, `Qutrit.H`.
- Note `Qutrit.Spec` is in **descending** order (`lam 0 = λ₁ ≥ ... ≥ lam 8 = λ₉`),
  so `H x 5 6` is `M₇` and `H x 6 5` is `M₆`.
- Partial transpose on the second factor is `ptB C (a, y) (c, k) = C (a, k) (c, y)`,
  matching `a22886` `lem:forms` and `checks/bernstein.py`. -/
noncomputable section
open Matrix
open scoped ComplexConjugate Kronecker BigOperators ComplexOrder
namespace Qutrit.Six
open Qutrit.Wick Qutrit.Fourth

/-! ### Conditional forms and second-factor partial transpose -/

def schmidtVec (s : T → ℝ) : T × T → ℂ :=
  fun p => if p.1 = p.2 then (s p.1 : ℂ) else 0

def schmidtNormSq (s : T → ℝ) : ℝ := ∑ i : T, s i ^ 2

def diagS (s : T → ℝ) : Small := diagonal fun i => (s i : ℂ)

def Conditional (ψ : T × T → ℂ) (C : Big) : Prop :=
  C.IsHermitian ∧ C *ᵥ ψ = 0 ∧
    ∀ x y : Wick.C, star (ket x y) ⬝ᵥ ψ = 0 →
      0 ≤ (star (ket x y) ⬝ᵥ (C *ᵥ ket x y)).re

def ConditionalAt (s : T → ℝ) (C : Big) : Prop :=
  Conditional (schmidtVec s) C

theorem schmidtVec_normSq (s : T → ℝ) :
    star (schmidtVec s) ⬝ᵥ schmidtVec s = (schmidtNormSq s : ℂ) := by
  simp [dotProduct, schmidtVec, schmidtNormSq, Fintype.sum_prod_type, sq]

theorem conditionalAt_iff_unit {s : T → ℝ} (hd : 0 < schmidtNormSq s) (C : Big) :
    ConditionalAt s C ↔
      Conditional (((Real.sqrt (schmidtNormSq s))⁻¹ : ℝ) • schmidtVec s) C := by
  set c : ℝ := (Real.sqrt (schmidtNormSq s))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hd).ne'
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  constructor
  · rintro ⟨hh, h0, hpos⟩
    refine ⟨hh, ?_, fun x y ho => hpos x y ?_⟩
    · rw [mulVec_smul, h0, smul_zero]
    · rw [dotProduct_smul, Complex.real_smul, mul_eq_zero] at ho
      exact ho.resolve_left hcc
  · rintro ⟨hh, h0, hpos⟩
    refine ⟨hh, ?_, fun x y ho => hpos x y ?_⟩
    · rw [mulVec_smul, smul_eq_zero] at h0
      exact h0.resolve_left hc
    · rw [dotProduct_smul, Complex.real_smul, ho, mul_zero]

/-- Subtracting an eigencomponent of a block-positive matrix yields a conditional form. -/
theorem conditional_of_top_eig {W : Big} {ψ : T × T → ℂ} {m : ℝ}
    (hw : BlockPositive W) (heig : W *ᵥ ψ = (m : ℂ) • ψ) (hunit : star ψ ⬝ᵥ ψ = 1) :
    Conditional ψ (W - (m : ℝ) • vecMulVec ψ (star ψ)) := by
  have hP_herm : (vecMulVec ψ (star ψ)).IsHermitian := by
    ext p q; simp [vecMulVec_apply, conjTranspose_apply, mul_comm]
  refine ⟨hw.1.sub (hP_herm.smul (by rfl)), ?_, fun x y ho => ?_⟩
  · rw [sub_mulVec, heig, smul_mulVec, vecMulVec_mulVec, hunit]
    ext p; simp [Complex.real_smul]
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, vecMulVec_mulVec]
    have h0 : star ψ ⬝ᵥ ket x y = 0 := by
      have := congrArg star ho
      simp only [dotProduct, map_sum, map_mul, star_zero, Pi.star_apply,
        Complex.star_def, starRingEnd_self_apply] at this
      simpa [dotProduct, Pi.star_apply, Complex.star_def, mul_comm] using this
    rw [h0]; simp [hw.2 x y]

/-- Second-factor partial transpose: `ptB C (a, y) (c, k) = C (a, k) (c, y)`. -/
def ptB (M : Big) : Big := Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)

theorem ptB_eq_revA_transpose (M : Big) : ptB M = (revA M)ᵀ := by
  ext ⟨a, y⟩ ⟨c, k⟩
  simp [ptB, revA, transpose_apply]

theorem ptB_herm {M : Big} (h : M.IsHermitian) : (ptB M).IsHermitian := by
  ext ⟨a, y⟩ ⟨c, k⟩
  simp only [ptB, conjTranspose_apply, of_apply, Complex.star_def]
  have := h.apply (a, k) (c, y)
  simpa [conjTranspose_apply, Complex.star_def] using this

private theorem ptB_eval (M : Big) (x y : Wick.C) :
    star (ket x (star y)) ⬝ᵥ (ptB M *ᵥ ket x (star y)) =
      star (ket x y) ⬝ᵥ (M *ᵥ ket x y) := by
  simp only [ptB, ket, dotProduct, mulVec, Fintype.sum_prod_type, of_apply,
    Pi.star_apply, star_mul, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ y1, ∑ c, ∑ k,
        y y1 * star (x a) * (M (a, k) (c, y1) * (x c * star (y k)))
      = ∑ y1, ∑ k, ∑ c,
        y y1 * star (x a) * (M (a, k) (c, y1) * (x c * star (y k))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ y1, ∑ c,
        y y1 * star (x a) * (M (a, k) (c, y1) * (x c * star (y k))) := Finset.sum_comm
    _ = ∑ k, ∑ c, ∑ y1,
        star (y k) * star (x a) * (M (a, k) (c, y1) * (x c * y y1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y1 _ => by ring

theorem ptB_blockPositive_iff {M : Big} :
    BlockPositive (ptB M) ↔ BlockPositive M := by
  constructor
  · rintro ⟨hh, hpos⟩
    refine ⟨?_, fun x y => by rw [← ptB_eval]; exact hpos x (star y)⟩
    have := ptB_herm hh
    convert this using 1
    ext ⟨a, y⟩ ⟨c, k⟩; simp [ptB]
  · rintro ⟨hh, hpos⟩
    refine ⟨ptB_herm hh, fun x y => ?_⟩
    have := hpos x (star y)
    rw [← ptB_eval, star_star] at this
    exact this

/-- Compression `⟨x | C^Γ | x⟩` on the second factor. -/
def sliceGamma (C : Big) (x : Wick.C) : Small :=
  Matrix.of fun y k => ∑ a : T, ∑ c : T, conj (x a) * C (a, k) (c, y) * x c

theorem sliceGamma_herm {C : Big} (h : C.IsHermitian) (x : Wick.C) :
    (sliceGamma C x).IsHermitian := by
  ext y k
  simp only [sliceGamma, conjTranspose_apply, of_apply, Complex.star_def,
    map_sum, map_mul, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have hc : conj (C (c, y) (a, k)) = C (a, k) (c, y) := by
    simpa [conjTranspose_apply, Complex.star_def] using h.apply (a, k) (c, y)
  rw [hc]; ring

theorem sliceGamma_eval (C : Big) (x y : Wick.C) :
    star y ⬝ᵥ (sliceGamma C x *ᵥ y) =
      star (ket x (star y)) ⬝ᵥ (C *ᵥ ket x (star y)) := by
  simp only [sliceGamma, ket, dotProduct, mulVec, of_apply, Fintype.sum_prod_type,
    Pi.star_apply, star_mul, Complex.star_def, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ y_1, ∑ k, ∑ a, ∑ c, conj (y y_1) * (conj (x a) * C (a, k) (c, y_1) * x c * y k)
      = ∑ a, ∑ y_1, ∑ k, ∑ c, conj (y y_1) * (conj (x a) * C (a, k) (c, y_1) * x c * y k) := by
          trans (∑ y_1, ∑ a, ∑ k, ∑ c,
            conj (y y_1) * (conj (x a) * C (a, k) (c, y_1) * x c * y k))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ c, ∑ y_1, conj (conj (y k)) * conj (x a) * (C (a, k) (c, y_1) * (x c * conj (y y_1))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y_1 _ => by
            rw [starRingEnd_self_apply]; ring

theorem ket_star_dot_schmidt (s : T → ℝ) (x y : Wick.C) :
    star (ket x (star y)) ⬝ᵥ schmidtVec s = star (diagS s *ᵥ x) ⬝ᵥ y := by
  simp only [ket, schmidtVec, diagS, dotProduct, mulVec_diagonal, Fintype.sum_prod_type,
    Pi.star_apply, star_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sliceGamma_nonneg_perp {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (x y : Wick.C) (ho : star (diagS s *ᵥ x) ⬝ᵥ y = 0) :
    0 ≤ (star y ⬝ᵥ (sliceGamma C x *ᵥ y)).re := by
  rw [sliceGamma_eval]
  exact hc.2.2 x (star y) ((ket_star_dot_schmidt s x y).trans ho)

/-! ### `lem:forms`, Step 1: Wick.Cofactor positivity and multiset expansion -/

/-- Determinant of a 2×2 Hermitian PSD matrix is nonnegative. -/
private theorem det2_nonneg_of_psd {a d : ℝ} {b : ℂ}
    (hpos : ∀ u v : ℂ, 0 ≤ a * Complex.normSq u + d * Complex.normSq v +
      2 * (conj u * b * v).re) :
    0 ≤ a * d - Complex.normSq b := by
  have ha : 0 ≤ a := by simpa using hpos 1 0
  have hd : 0 ≤ d := by simpa using hpos 0 1
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hne
      have hn : 0 < Complex.normSq b := Complex.normSq_pos.mpr hne
      have h := hpos (-(d + 1 : ℝ) * b) 1
      have hre : (conj (-(d + 1 : ℝ) * b) * b * 1).re = -(d + 1) * Complex.normSq b := by
        have h1 : conj (-(d + 1 : ℝ) * b) * b * 1 = ((-(d + 1) * Complex.normSq b : ℝ) : ℂ) := by
          simp only [map_mul, map_neg, Complex.conj_ofReal, mul_one, mul_assoc,
            show conj b * b = (Complex.normSq b : ℂ) by rw [mul_comm, Complex.mul_conj]]
          push_cast; ring
        rw [h1, Complex.ofReal_re]
      rw [hre] at h
      simp only [zero_mul, zero_add, Complex.normSq_one, mul_one] at h
      have h2 := hpos (-(d / (2 * Complex.normSq b) + 1 : ℝ) * b) 1
      have hre2 : (conj (-(d / (2 * Complex.normSq b) + 1 : ℝ) * b) * b * 1).re =
          -(d / (2 * Complex.normSq b) + 1) * Complex.normSq b := by
        have h1 : conj (-(d / (2 * Complex.normSq b) + 1 : ℝ) * b) * b * 1 =
            ((-(d / (2 * Complex.normSq b) + 1) * Complex.normSq b : ℝ) : ℂ) := by
          rw [map_mul, map_neg, Complex.conj_ofReal]
          simp only [mul_one, mul_assoc,
            show conj b * b = (Complex.normSq b : ℂ) by rw [mul_comm, Complex.mul_conj]]
          push_cast; ring
        rw [h1, Complex.ofReal_re]
      rw [hre2, Complex.normSq_one, mul_one] at h2
      field_simp [hn.ne'] at h2
      linarith
    simp [hb0]
  · have hap : 0 < a := ha.lt_of_ne' ha0
    have h := hpos (-b) (a : ℂ)
    have hre : (conj (-b) * b * (a : ℂ)).re = -a * Complex.normSq b := by
      rw [show conj (-b) * b * (a : ℂ) = ((-a * Complex.normSq b : ℝ) : ℂ) by
        simp only [map_neg, neg_mul, show conj b * b = (Complex.normSq b : ℂ) by
          rw [mul_comm, Complex.mul_conj]]
        push_cast; ring, Complex.ofReal_re]
    rw [hre, Complex.normSq_neg, Complex.normSq_ofReal] at h
    nlinarith

private theorem adjugate_unitary_conj (Q M : Small) (h1 : Qᴴ * Q = 1) (h2 : Q * Qᴴ = 1) :
    Matrix.adjugate (Qᴴ * M * Q) = Qᴴ * Matrix.adjugate M * Q := by
  have hdet : Q.det * Qᴴ.det = 1 := by rw [← Matrix.det_mul, h2, Matrix.det_one]
  have hQinv : Matrix.adjugate Q = Q.det • Qᴴ := by
    calc Matrix.adjugate Q = Matrix.adjugate Q * (Q * Qᴴ) := by rw [h2, Matrix.mul_one]
      _ = (Matrix.adjugate Q * Q) * Qᴴ := by rw [Matrix.mul_assoc]
      _ = Q.det • Qᴴ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hQhinv : Matrix.adjugate Qᴴ = Qᴴ.det • Q := by
    calc Matrix.adjugate Qᴴ = Matrix.adjugate Qᴴ * (Qᴴ * Q) := by rw [h1, Matrix.mul_one]
      _ = (Matrix.adjugate Qᴴ * Qᴴ) * Q := by rw [Matrix.mul_assoc]
      _ = Qᴴ.det • Q := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hQinv, hQhinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show Qᴴ.det * Q.det = 1 by rw [mul_comm]; exact hdet, one_smul, Matrix.mul_assoc]

theorem cofactor_pointwise_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C) (x : Wick.C) :
    0 ≤ (star (diagS s *ᵥ x) ⬝ᵥ (Matrix.adjugate (sliceGamma C x) *ᵥ (diagS s *ᵥ x))).re := by
  set v : Wick.C := diagS s *ᵥ x
  set M : Small := sliceGamma C x
  have hM : M.IsHermitian := sliceGamma_herm hc.1 x
  by_cases hv : v = 0
  · simp [hv]
  · have hnv_pos : 0 < (star v ⬝ᵥ v).re := by
      have h := congrArg Complex.re (show star v ⬝ᵥ v = ∑ i, (Complex.normSq (v i) : ℂ) by
        simp [dotProduct, Pi.star_apply, mul_comm (conj _), Complex.mul_conj])
      simp only [Complex.re_sum, Complex.ofReal_re] at h
      rw [h]
      by_contra hle; push Not at hle
      have hall : ∀ i : T, Complex.normSq (v i) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp
          (hle.antisymm (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)) i (Finset.mem_univ i)
      exact hv (funext fun i => Complex.normSq_eq_zero.mp (hall i))
    set r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnv_pos
    let e0 : Wick.C := (r⁻¹ : ℝ) • v
    have he0 : star e0 ⬝ᵥ e0 = 1 := by
      have him : (star v ⬝ᵥ v).im = 0 := by
        simp [dotProduct, Pi.star_apply, mul_comm (conj _), Complex.mul_conj,
          Complex.im_sum]
      simp only [e0, star_smul, dotProduct_smul, smul_dotProduct, Complex.real_smul, star_trivial]
      have hre : star v ⬝ᵥ v = ((r ^ 2 : ℝ) : ℂ) :=
        Complex.ext (by simp [r, Real.sq_sqrt hnv_pos.le])
          (by rw [Complex.ofReal_im]; exact him)
      rw [hre]; push_cast
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      field_simp [hrc]
    obtain ⟨e1, e2, h11, h22, h01, h02, h12⟩ := complete_one he0
    have h10 : star e1 ⬝ᵥ e0 = 0 := by rw [dot_conj_symm, h01, map_zero]
    have h20 : star e2 ⬝ᵥ e0 = 0 := by rw [dot_conj_symm, h02, map_zero]
    have h21 : star e2 ⬝ᵥ e1 = 0 := by rw [dot_conj_symm, h12, map_zero]
    let Q : Small := Matrix.of fun k i => (![e0, e1, e2] i) k
    have hQ1 : Qᴴ * Q = 1 := by
      ext i j
      have he : (Qᴴ * Q) i j = star (![e0, e1, e2] i) ⬝ᵥ ![e0, e1, e2] j := by
        simp [Q, Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply]
      rw [he]
      fin_cases i <;> fin_cases j <;> simp [he0, h11, h22, h01, h10, h02, h20, h12, h21]
    have hQ2 : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ1
    let A : Small := Qᴴ * M * Q
    have hA_h : A.IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq,
        ← Matrix.mul_assoc]
    have hadj_eq : (Matrix.adjugate A) 0 0 = star e0 ⬝ᵥ (Matrix.adjugate M *ᵥ e0) := by
      rw [show A = Qᴴ * M * Q from rfl, adjugate_unitary_conj Q M hQ1 hQ2]
      simp [Q, Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have h00_eq : (Matrix.adjugate A) 0 0 = A 1 1 * A 2 2 - A 1 2 * A 2 1 := by
      rw [Matrix.adjugate_apply, Matrix.det_fin_three]
      simp [Matrix.updateRow_apply]
    have hA11_im : (A 1 1).im = 0 := by
      have := congrArg Complex.im (hA_h.apply 1 1); simp at this; linarith
    have hA22_im : (A 2 2).im = 0 := by
      have := congrArg Complex.im (hA_h.apply 2 2); simp at this; linarith
    have hA21 : A 2 1 = conj (A 1 2) := by
      simpa [conjTranspose_apply, Complex.star_def] using (hA_h.apply 2 1).symm
    have hdet_re : ((Matrix.adjugate A) 0 0).re =
        (A 1 1).re * (A 2 2).re - Complex.normSq (A 1 2) := by
      rw [h00_eq, hA21, Complex.mul_conj, Complex.sub_re, Complex.mul_re,
        hA11_im, hA22_im]
      simp
    have hdet_nn : 0 ≤ (A 1 1).re * (A 2 2).re - Complex.normSq (A 1 2) := by
      refine det2_nonneg_of_psd fun α β => ?_
      let y : Wick.C := α • e1 + β • e2
      have hvy : star v ⬝ᵥ y = 0 := by
        have hv_eq : v = (r : ℝ) • e0 := by
          simp [e0, smul_smul, mul_inv_cancel₀ hr_pos.ne']
        rw [hv_eq, star_smul, smul_dotProduct, Complex.real_smul]
        simp [y, dotProduct_add, dotProduct_smul, h01, h02]
      have hnn := sliceGamma_nonneg_perp hc x y hvy
      have hQy : Qᴴ *ᵥ y = ![0, α, β] := by
        funext i
        have hi : (Qᴴ *ᵥ y) i = star (![e0, e1, e2] i) ⬝ᵥ y := by
          simp [Q, mulVec, conjTranspose_apply, dotProduct, Pi.star_apply]
        rw [hi]
        fin_cases i <;> simp [y, dotProduct_add, dotProduct_smul, h01, h02, h11, h12, h21, h22]
      have hyMy : star y ⬝ᵥ (M *ᵥ y) = star (![0, α, β] : Wick.C) ⬝ᵥ (A *ᵥ ![0, α, β]) := by
        have hM_eq : M = Q * A * Qᴴ := by
          calc M = (Q * Qᴴ) * M * (Q * Qᴴ) := by simp [hQ2]
            _ = Q * A * Qᴴ := by simp only [A, Matrix.mul_assoc]
        rw [hM_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          show star y ᵥ* Q = star (Qᴴ *ᵥ y) by simp [star_mulVec, conjTranspose_conjTranspose], hQy]
      rw [hyMy] at hnn
      have hexp : (star (![0, α, β] : Wick.C) ⬝ᵥ (A *ᵥ ![0, α, β])).re =
          (A 1 1).re * Complex.normSq α + (A 2 2).re * Complex.normSq β +
          2 * (conj α * A 1 2 * β).re := by
        simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Pi.star_apply, Complex.star_def, map_zero, zero_mul, mul_zero, zero_add, add_zero, hA21]
        have hc1 : (conj α * (A 1 1 * α)).re = (A 1 1).re * Complex.normSq α := by
          rw [show conj α * (A 1 1 * α) = A 1 1 * (α * conj α) by ring,
            Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
        have hc2 : (conj β * (A 2 2 * β)).re = (A 2 2).re * Complex.normSq β := by
          rw [show conj β * (A 2 2 * β) = A 2 2 * (β * conj β) by ring,
            Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
        have hc3 : (conj β * (conj (A 1 2) * α)).re = (conj α * A 1 2 * β).re := by
          have := Complex.conj_re (conj α * A 1 2 * β)
          simp only [map_mul, starRingEnd_self_apply] at this
          rw [← this]; congr 1; ring
        simp only [mul_add, Complex.add_re, hc1, hc2]
        rw [show conj α * (A 1 2 * β) = conj α * A 1 2 * β by ring, hc3]
        ring
      rwa [hexp] at hnn
    have hv_eq : v = (r : ℝ) • e0 := by
      simp [e0, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    rw [hv_eq, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      Complex.real_smul, Complex.real_smul, star_trivial]
    rw [show (r : ℂ) * ((r : ℂ) * (star e0 ⬝ᵥ (Matrix.adjugate M *ᵥ e0))) =
      ((r ^ 2 : ℝ) : ℂ) * (star e0 ⬝ᵥ (Matrix.adjugate M *ᵥ e0)) by push_cast; ring,
      Complex.re_ofReal_mul, ← hadj_eq, hdet_re]
    exact mul_nonneg (sq_nonneg r) hdet_nn

/-- Twice the phase average of `(Sx)† adj(⟨x|C^Γ|x⟩) Sx` at nonnegative triple `r`. -/
def cofactorForm (s : T → ℝ) (C : Big) (r : T → ℝ) : ℝ :=
  2 * (allAvg (fun x =>
    star (diagS s *ᵥ x) ⬝ᵥ (Matrix.adjugate (sliceGamma C x) *ᵥ (diagS s *ᵥ x)))
    (fun i => (Real.sqrt (r i) : ℂ))).re

/-- `lem:forms`, first inequality (positivity for every nonnegative triple `r`). -/
theorem lem_forms_cofactor {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    {r : T → ℝ} : 0 ≤ cofactorForm s C r := by
  have havg_nn (k : T) (f : Wick.C → ℂ) (hf : ∀ x : Wick.C, 0 ≤ (f x).re) (x : Wick.C) :
      0 ≤ (avg k f x).re := by
    simp only [avg, Complex.div_ofNat_re, Complex.add_re]
    linarith [hf x, hf (twist k (-1) x), hf (twist k Complex.I x),
      hf (twist k (-Complex.I) x)]
  have h1 : ∀ x : Wick.C, 0 ≤ (avg 2 (fun x =>
      star (diagS s *ᵥ x) ⬝ᵥ (Matrix.adjugate (sliceGamma C x) *ᵥ (diagS s *ᵥ x))) x).re :=
    havg_nn 2 _ (cofactor_pointwise_nonneg hc)
  have h2 : ∀ x : Wick.C, 0 ≤ (avg 1 (avg 2 (fun x =>
      star (diagS s *ᵥ x) ⬝ᵥ (Matrix.adjugate (sliceGamma C x) *ᵥ (diagS s *ᵥ x)))) x).re :=
    havg_nn 1 _ h1
  have h3 := havg_nn 0 _ h2 (fun i => (Real.sqrt (r i) : ℂ))
  unfold cofactorForm allAvg
  linarith

/-- Explicit permutation identity for `2 v† adj(M) v` on `3 × 3` matrices. -/
private def perm3 : Fin 6 → Equiv.Perm T
  | 0 => Equiv.refl T
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 3 => Equiv.swap 0 1
  | 4 => Equiv.swap 0 2 * Equiv.swap 1 2
  | 5 => Equiv.swap 0 2

private theorem perm3_bijective : Function.Bijective perm3 := by
  constructor
  · intro i j hij; revert i j hij; decide
  · intro p
    have : ∃ i : Fin 6, perm3 i = p := by revert p; decide
    exact this

theorem two_qform_adjugate (M : Small) (v : Wick.C) :
    2 * (star v ⬝ᵥ (Matrix.adjugate M *ᵥ v)) =
      ∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T,
        ((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) *
          conj (v (p 0)) * v (q 0) * M (q 1) (p 1) * M (q 2) (p 2) := by
  have hperm_sum (f : T → T → T → ℂ) :
      ∑ p : Equiv.Perm T, ((Equiv.Perm.sign p : ℤ) : ℂ) * f (p 0) (p 1) (p 2) =
        f 0 1 2 - f 0 2 1 + f 1 2 0 - f 1 0 2 + f 2 0 1 - f 2 1 0 := by
    rw [← (Equiv.ofBijective perm3 perm3_bijective).sum_comp]
    rw [Fin.sum_univ_six]
    change ((Equiv.Perm.sign (perm3 0) : ℤ) : ℂ) * _ +
      ((Equiv.Perm.sign (perm3 1) : ℤ) : ℂ) * _ +
      ((Equiv.Perm.sign (perm3 2) : ℤ) : ℂ) * _ +
      ((Equiv.Perm.sign (perm3 3) : ℤ) : ℂ) * _ +
      ((Equiv.Perm.sign (perm3 4) : ℤ) : ℂ) * _ +
      ((Equiv.Perm.sign (perm3 5) : ℤ) : ℂ) * _ = _
    have hs0 : (Equiv.Perm.sign (perm3 0) : ℤ) = 1 := by decide
    have hs1 : (Equiv.Perm.sign (perm3 1) : ℤ) = -1 := by decide
    have hs2 : (Equiv.Perm.sign (perm3 2) : ℤ) = 1 := by decide
    have hs3 : (Equiv.Perm.sign (perm3 3) : ℤ) = -1 := by decide
    have hs4 : (Equiv.Perm.sign (perm3 4) : ℤ) = 1 := by decide
    have hs5 : (Equiv.Perm.sign (perm3 5) : ℤ) = -1 := by decide
    rw [hs0, hs1, hs2, hs3, hs4, hs5]
    simp [perm3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    ring
  have hrhs : ∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T,
        ((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) *
          conj (v (p 0)) * v (q 0) * M (q 1) (p 1) * M (q 2) (p 2) =
      ∑ p : Equiv.Perm T, ((Equiv.Perm.sign p : ℤ) : ℂ) *
        (∑ q : Equiv.Perm T, ((Equiv.Perm.sign q : ℤ) : ℂ) *
          (conj (v (p 0)) * v (q 0) * M (q 1) (p 1) * M (q 2) (p 2))) :=
    Finset.sum_congr rfl fun p _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [hrhs]
  have hinner : ∀ p : Equiv.Perm T,
      ∑ q : Equiv.Perm T, ((Equiv.Perm.sign q : ℤ) : ℂ) *
        (conj (v (p 0)) * v (q 0) * M (q 1) (p 1) * M (q 2) (p 2)) =
      (conj (v (p 0)) * v 0 * M 1 (p 1) * M 2 (p 2) -
       conj (v (p 0)) * v 0 * M 2 (p 1) * M 1 (p 2) +
       conj (v (p 0)) * v 1 * M 2 (p 1) * M 0 (p 2) -
       conj (v (p 0)) * v 1 * M 0 (p 1) * M 2 (p 2) +
       conj (v (p 0)) * v 2 * M 0 (p 1) * M 1 (p 2) -
       conj (v (p 0)) * v 2 * M 1 (p 1) * M 0 (p 2)) :=
    fun p => hperm_sum (fun q0 q1 q2 => conj (v (p 0)) * v q0 * M q1 (p 1) * M q2 (p 2))
  simp_rw [hinner]
  rw [hperm_sum (fun p0 p1 p2 =>
    conj (v p0) * v 0 * M 1 p1 * M 2 p2 -
    conj (v p0) * v 0 * M 2 p1 * M 1 p2 +
    conj (v p0) * v 1 * M 2 p1 * M 0 p2 -
    conj (v p0) * v 1 * M 0 p1 * M 2 p2 +
    conj (v p0) * v 2 * M 0 p1 * M 1 p2 -
    conj (v p0) * v 2 * M 1 p1 * M 0 p2)]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.adjugate_apply, Matrix.det_fin_three,
    Matrix.updateRow_apply, Pi.single_apply, Pi.star_apply, Complex.star_def,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  ring

/-- `lem:forms`, Step 1 exact multiset expansion (`main.tex:1032`). -/
theorem lem_forms_cofactor_expansion (s : T → ℝ) (C : Big) {r : T → ℝ}
    (hr : ∀ i : T, 0 ≤ r i) :
    cofactorForm s C r =
      (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T,
        if same (a, b, q 0) (c, d, p 0) then
          ((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) *
            ((s (p 0) * s (q 0) * r a * r b * r (q 0) : ℝ) : ℂ) *
            C (a, q 1) (c, p 1) * C (b, q 2) (d, p 2)
        else 0).re := by
  have hall_const (c : ℂ) (f : Wick.C → ℂ) (x : Wick.C) :
      allAvg (fun y => c * f y) x = c * allAvg f x := by
    have havg (k : T) (g : Wick.C → ℂ) (y : Wick.C) :
        avg k (fun z => c * g z) y = c * avg k g y := by simp [avg]; ring
    simp only [allAvg]
    rw [show avg 2 (fun y => c * f y) = fun y => c * avg 2 f y from funext (havg 2 f),
      show avg 1 (fun y => c * avg 2 f y) = fun y => c * avg 1 (avg 2 f) y from funext (havg 1 _),
      havg 0]
  have hall_sum {ι : Type} [Fintype ι] (f : ι → Wick.C → ℂ) (x : Wick.C) :
      allAvg (fun y => ∑ i : ι, f i y) x = ∑ i : ι, allAvg (f i) x := by
    have havg (k : T) (g : ι → Wick.C → ℂ) (y : Wick.C) :
        avg k (fun z => ∑ i : ι, g i z) y = ∑ i : ι, avg k (g i) y := by
      simp only [avg, ← Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [allAvg]
    rw [show (avg 2 (fun y => ∑ i, f i y)) = fun y => ∑ i, avg 2 (f i) y from
        funext (havg 2 f),
      show (avg 1 (fun y => ∑ i, avg 2 (f i) y)) = fun y => ∑ i, avg 1 (avg 2 (f i)) y from
        funext (havg 1 _),
      havg 0]
  have hfun' : (fun x : Wick.C =>
      2 * (star (diagS s *ᵥ x) ⬝ᵥ (Matrix.adjugate (sliceGamma C x) *ᵥ (diagS s *ᵥ x)))) =
      fun x => ∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T,
        (((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) *
          ((s (p 0) * s (q 0) : ℝ) : ℂ) * C (a, q 1) (c, p 1) * C (b, q 2) (d, p 2)) *
        pairMon (a, b, q 0) (c, d, p 0) x := by
    funext x
    rw [two_qform_adjugate, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [diagS, mulVec_diagonal, sliceGamma, of_apply, pairMon, mon,
      map_mul, Complex.conj_ofReal]
    have hdist : ∀ (K : ℂ) (f g : T → T → ℂ),
        K * (∑ a : T, ∑ c : T, f a c) * (∑ b : T, ∑ d : T, g b d) =
        ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, K * f a c * g b d := by
      intro K f g
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc ∑ b : T, ∑ d : T, ∑ a : T, ∑ c : T, K * f a c * g b d
          = ∑ b : T, ∑ a : T, ∑ d : T, ∑ c : T, K * f a c * g b d :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : T, ∑ b : T, ∑ d : T, ∑ c : T, K * f a c * g b d := Finset.sum_comm
        _ = ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, K * f a c * g b d :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hdist]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
  have h2 : cofactorForm s C r =
      (allAvg (fun x =>
        2 * (star (diagS s *ᵥ x) ⬝ᵥ (Matrix.adjugate (sliceGamma C x) *ᵥ (diagS s *ᵥ x))))
        (fun i => (Real.sqrt (r i) : ℂ))).re := by
    unfold cofactorForm
    rw [hall_const 2 _ _, Complex.mul_re]
    simp
  rw [h2, hfun']
  congr 1
  rw [hall_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hall_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hall_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hall_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hall_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hall_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hall_const, all_mon]
  by_cases hs : same (a, b, q 0) (c, d, p 0)
  · simp only [hs, ↓reduceIte]
    have hsqrt_eq : ∀ u : T,
        (Real.sqrt (r u) : ℂ) = conj (Real.sqrt (r u) : ℂ) := fun u => by simp
    have hexp_eq (k : T) : exponent k (a, b, q 0) = exponent k (c, d, p 0) :=
      match k with
      | 0 => hs.1
      | 1 => hs.2.1
      | 2 => hs.2.2
    have hprod_eq : pairMon (a, b, q 0) (c, d, p 0) (fun i => (Real.sqrt (r i) : ℂ)) =
        ((r a * r b * r (q 0) : ℝ) : ℂ) := by
      have hm_eq : mon (fun i => (Real.sqrt (r i) : ℂ)) (c, d, p 0) =
          mon (fun i => (Real.sqrt (r i) : ℂ)) (a, b, q 0) := by
        have hre (t : Triple) :
            mon (fun i => (Real.sqrt (r i) : ℂ)) t =
              ((Real.sqrt (r 0) ^ exponent 0 t *
                Real.sqrt (r 1) ^ exponent 1 t *
                Real.sqrt (r 2) ^ exponent 2 t : ℝ) : ℂ) := by
          rcases t with ⟨t1, t2, t3⟩
          fin_cases t1 <;> fin_cases t2 <;> fin_cases t3 <;>
            simp only [mon, exponent, Fin.isValue, ↓reduceIte, Fin.reduceEq,
              pow_zero, pow_one, mul_one, one_mul, add_zero, zero_add] <;>
            push_cast <;> ring
        rw [hre, hre, hs.1, hs.2.1, hs.2.2]
      rw [pairMon, hm_eq]
      simp only [mon, map_mul, Complex.conj_ofReal]
      have hsq (u : T) : (Real.sqrt (r u) : ℂ) * (Real.sqrt (r u) : ℂ) = (r u : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr u)]
      calc
        (Real.sqrt (r a) : ℂ) * (Real.sqrt (r b) : ℂ) * (Real.sqrt (r (q 0)) : ℂ) *
          ((Real.sqrt (r a) : ℂ) * (Real.sqrt (r b) : ℂ) * (Real.sqrt (r (q 0)) : ℂ))
          = ((Real.sqrt (r a) : ℂ) * (Real.sqrt (r a) : ℂ)) *
            ((Real.sqrt (r b) : ℂ) * (Real.sqrt (r b) : ℂ)) *
            ((Real.sqrt (r (q 0)) : ℂ) * (Real.sqrt (r (q 0)) : ℂ)) := by ring
        _ = ((r a * r b * r (q 0) : ℝ) : ℂ) := by rw [hsq, hsq, hsq]; push_cast; ring
    rw [hprod_eq]; push_cast; ring
  · simp [hs]

/-! ### `lem:forms`, Step 2 & Step 3: Pair definitions and the 3D form -/

def pairI (k : T) : T := k + 1
def pairJ (k : T) : T := k + 2

theorem pair_distinct (k : T) :
    pairI k ≠ pairJ k ∧ pairI k ≠ k ∧ pairJ k ≠ k := by
  fin_cases k <;> decide

def eij (i j : T) : T × T → ℂ := fun p => if p = (i, j) then 1 else 0

def pairD (s : T → ℝ) (k : T) : T × T → ℂ :=
  fun p => (s (pairJ k) : ℂ) * eij (pairI k) (pairI k) p -
    (s (pairI k) : ℂ) * eij (pairJ k) (pairJ k) p

def pairU0 (C : Big) (k : T) : ℝ :=
  (C (pairI k, pairJ k) (pairI k, pairJ k)).re

def pairV0 (C : Big) (k : T) : ℝ :=
  (C (pairJ k, pairI k) (pairJ k, pairI k)).re

def pairG0 (s : T → ℝ) (C : Big) (k : T) : ℝ :=
  (star (pairD s k) ⬝ᵥ (C *ᵥ pairD s k)).re

def pairL (s : T → ℝ) (C : Big) (k : T) : ℝ :=
  pairG0 s C k + s (pairI k) * s (pairJ k) * (pairU0 C k + pairV0 C k)

def pairB (s : T → ℝ) (k : T) : Matrix (T × T) T ℂ :=
  let i := pairI k; let j := pairJ k
  let sr : ℂ := (Real.sqrt (2 * s i * s j) : ℂ)
  Matrix.of fun p c =>
    match c with
    | 0 => sr * eij i j p
    | 1 => sr * eij j i p
    | 2 => pairD s k p

def pairH (s : T → ℝ) (C : Big) (k : T) : Small :=
  (pairB s k)ᴴ * C * pairB s k

def pairLam (s : T → ℝ) (C : Big) (k : T) : ℝ :=
  let H := pairH s C k
  ((H 0 0).re - (H 1 1).re) ^ 2 / 2 + Complex.normSq (H 0 2 - conj (H 1 2))

def pairHForm (s : T → ℝ) (C : Big) (k : T) : ℝ :=
  let H := pairH s C k
  (187 / 54 : ℝ) * (H.trace.re) ^ 2 - frobSq H - (9 / 4 : ℝ) * pairLam s C k

def pairMinor (C : Big) (k : T) : ℝ :=
  let i := pairI k; let j := pairJ k
  (C (i, k) (i, k)).re * (C (j, k) (j, k)).re - Complex.normSq (C (i, k) (j, k))

theorem pairU0_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C) (k : T) :
    0 ≤ pairU0 C k := by
  have h := hc.2.2 (Pi.single (pairI k) 1) (Pi.single (pairJ k) 1) (by
    fin_cases k <;> simp [ket, schmidtVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three, pairI, pairJ, Pi.single_apply])
  have he : star (ket (Pi.single (pairI k) 1) (Pi.single (pairJ k) 1)) ⬝ᵥ
      (C *ᵥ ket (Pi.single (pairI k) 1) (Pi.single (pairJ k) 1)) =
      C (pairI k, pairJ k) (pairI k, pairJ k) := by
    fin_cases k <;> simp [ket, dotProduct, mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_three, pairI, pairJ, Pi.single_apply]
  rwa [he] at h

theorem pairV0_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C) (k : T) :
    0 ≤ pairV0 C k := by
  have h := hc.2.2 (Pi.single (pairJ k) 1) (Pi.single (pairI k) 1) (by
    fin_cases k <;> simp [ket, schmidtVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three, pairI, pairJ, Pi.single_apply])
  have he : star (ket (Pi.single (pairJ k) 1) (Pi.single (pairI k) 1)) ⬝ᵥ
      (C *ᵥ ket (Pi.single (pairJ k) 1) (Pi.single (pairI k) 1)) =
      C (pairJ k, pairI k) (pairJ k, pairI k) := by
    fin_cases k <;> simp [ket, dotProduct, mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_three, pairI, pairJ, Pi.single_apply]
  rwa [he] at h

theorem pairMinor_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C) (k : T) :
    0 ≤ pairMinor C k := by
  set i := pairI k; set j := pairJ k
  have hik : i ≠ k := (pair_distinct k).2.1
  have hjk : j ≠ k := (pair_distinct k).2.2
  refine det2_nonneg_of_psd fun α β => ?_
  let x : Wick.C := α • Pi.single i 1 + β • Pi.single j 1
  let y : Wick.C := Pi.single k 1
  have ho : star (ket x y) ⬝ᵥ schmidtVec s = 0 := by
    fin_cases k <;> simp [ket, x, y, schmidtVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three, i, j, pairI, pairJ, Pi.single_apply]
  have hnn := hc.2.2 x y ho
  have hji : C (j, k) (i, k) = conj (C (i, k) (j, k)) := by
    simpa [conjTranspose_apply, Complex.star_def] using (hc.1.apply (j, k) (i, k)).symm
  have hexp : (star (ket x y) ⬝ᵥ (C *ᵥ ket x y)).re =
      (C (i, k) (i, k)).re * Complex.normSq α + (C (j, k) (j, k)).re * Complex.normSq β +
      2 * (conj α * C (i, k) (j, k) * β).re := by
    have heval : star (ket x y) ⬝ᵥ (C *ᵥ ket x y) =
        conj α * (C (i, k) (i, k) * α + C (i, k) (j, k) * β) +
        conj β * (C (j, k) (i, k) * α + C (j, k) (j, k) * β) := by
      fin_cases k <;> simp [ket, x, y, dotProduct, mulVec, Fintype.sum_prod_type,
        Fin.sum_univ_three, i, j, pairI, pairJ, Pi.single_apply, Complex.star_def] <;> ring
    rw [heval, hji]
    have hci : (conj α * (C (i, k) (i, k) * α)).re = (C (i, k) (i, k)).re * Complex.normSq α := by
      rw [show conj α * (C (i, k) (i, k) * α) = C (i, k) (i, k) * (α * conj α) by ring,
        Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hcj : (conj β * (C (j, k) (j, k) * β)).re = (C (j, k) (j, k)).re * Complex.normSq β := by
      rw [show conj β * (C (j, k) (j, k) * β) = C (j, k) (j, k) * (β * conj β) by ring,
        Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hcr : (conj β * (conj (C (i, k) (j, k)) * α)).re =
        (conj α * C (i, k) (j, k) * β).re := by
      have := Complex.conj_re (conj α * C (i, k) (j, k) * β)
      simp only [map_mul, starRingEnd_self_apply] at this
      rw [← this]; congr 1; ring
    simp only [mul_add, Complex.add_re, hci, hcj]
    rw [show conj α * (C (i, k) (j, k) * β) = conj α * C (i, k) (j, k) * β by ring, hcr]
    ring
  rwa [hexp] at hnn

theorem pairL_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (hs : ∀ i : T, 0 ≤ s i) (k : T) : 0 ≤ pairL s C k := by
  set i := pairI k; set j := pairJ k
  have hij : i ≠ j := (pair_distinct k).1
  let prodVec (ω : ℂ) : T × T → ℂ :=
    ket ((Real.sqrt (s j) : ℂ) • Pi.single i 1 + ω • (Real.sqrt (s i) : ℂ) • Pi.single j 1)
        ((Real.sqrt (s j) : ℂ) • Pi.single i 1 - conj ω • (Real.sqrt (s i) : ℂ) • Pi.single j 1)
  have hterm (ω : ℂ) (hω : conj ω * ω = 1) :
      0 ≤ (star (prodVec ω) ⬝ᵥ (C *ᵥ prodVec ω)).re := by
    refine hc.2.2 _ _ ?_
    have hsi : (Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) = (s i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs i)]
    have hsj : (Real.sqrt (s j) : ℂ) * (Real.sqrt (s j) : ℂ) = (s j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs j)]
    have hdot : star (prodVec ω) ⬝ᵥ schmidtVec s =
        (Real.sqrt (s j) : ℂ) * (Real.sqrt (s j) : ℂ) * (s i : ℂ) -
        (conj ω * ω) * ((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ)) * (s j : ℂ) := by
      fin_cases k <;> simp [prodVec, ket, schmidtVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_three, i, j, pairI, pairJ, Pi.single_apply,
        Complex.conj_ofReal] <;> ring
    rw [hdot, hsi, hsj, hω]; ring
  have hvec (ω : ℂ) (hω : conj ω * ω = 1) :
      prodVec ω = pairD s k +
        ((Real.sqrt (s i * s j) : ℂ) • (ω • eij j i - conj ω • eij i j)) := by
    have hsij : (Real.sqrt (s i) : ℂ) * (Real.sqrt (s j) : ℂ) = (Real.sqrt (s i * s j) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.sqrt_mul (hs i)]
    have hsi : (Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) = (s i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs i)]
    have hsj : (Real.sqrt (s j) : ℂ) * (Real.sqrt (s j) : ℂ) = (s j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs j)]
    funext ⟨a, b⟩
    simp only [prodVec, ket, pairD, eij, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    by_cases hai : a = i
    · subst hai
      by_cases hbi : b = i
      · subst hbi; simp [i, j, hij, hij.symm, hsj]
      · by_cases hbj : b = j
        · subst hbj; simp [i, j, hij, hij.symm]; rw [← hsij]; ring
        · simp [i, j, hij, hij.symm, hbi, hbj]
    · by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi; simp [i, j, hij, hij.symm]; rw [← hsij]; ring
        · by_cases hbj : b = j
          · subst hbj; simp [i, j, hij, hij.symm]
            calc ω * (Real.sqrt (s i) : ℂ) * (conj ω * (Real.sqrt (s i) : ℂ))
                = (conj ω * ω) * ((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ)) := by ring
              _ = (s i : ℂ) := by rw [hω, hsi]; ring
          · simp [i, j, hij, hij.symm, hbi, hbj]
      · simp [i, j, hai, haj]
  have hsum := add_nonneg (add_nonneg
    (hterm 1 (by norm_num)) (hterm (-1) (by norm_num)))
    (add_nonneg (hterm Complex.I (by simp [Complex.conj_I]))
      (hterm (-Complex.I) (by simp [Complex.conj_I])))
  have hid :
      star (prodVec 1) ⬝ᵥ (C *ᵥ prodVec 1) +
      star (prodVec (-1)) ⬝ᵥ (C *ᵥ prodVec (-1)) +
      star (prodVec Complex.I) ⬝ᵥ (C *ᵥ prodVec Complex.I) +
      star (prodVec (-Complex.I)) ⬝ᵥ (C *ᵥ prodVec (-Complex.I)) =
      4 * (star (pairD s k) ⬝ᵥ (C *ᵥ pairD s k) +
        ((s i * s j : ℝ) : ℂ) * (C (i, j) (i, j) + C (j, i) (j, i))) := by
    rw [hvec 1 (by norm_num), hvec (-1) (by norm_num),
      hvec Complex.I (by simp [Complex.conj_I]),
      hvec (-Complex.I) (by simp [Complex.conj_I])]
    set d := pairD s k
    set u := eij j i
    set v := eij i j
    set r : ℂ := (Real.sqrt (s i * s j) : ℂ)
    have hr2 : r * r = ((s i * s j : ℝ) : ℂ) := by
      rw [show r = (Real.sqrt (s i * s j) : ℂ) from rfl, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg (hs i) (hs j))]
    have huCu : star u ⬝ᵥ (C *ᵥ u) = C (j, i) (j, i) := by
      simp [u, eij, dotProduct, mulVec]
    have hvCv : star v ⬝ᵥ (C *ᵥ v) = C (i, j) (i, j) := by
      simp [v, eij, dotProduct, mulVec]
    have hexp (ω : ℂ) (hω : conj ω * ω = 1) :
        star (d + r • (ω • u - conj ω • v)) ⬝ᵥ (C *ᵥ (d + r • (ω • u - conj ω • v))) =
        star d ⬝ᵥ (C *ᵥ d) +
        r * r * (C (i, j) (i, j) + C (j, i) (j, i)) +
        r * (ω * (star d ⬝ᵥ (C *ᵥ u) - star v ⬝ᵥ (C *ᵥ d)) +
          conj ω * (star u ⬝ᵥ (C *ᵥ d) - star d ⬝ᵥ (C *ᵥ v))) -
        r * r * (ω * ω * (star v ⬝ᵥ (C *ᵥ u)) + conj ω * conj ω * (star u ⬝ᵥ (C *ᵥ v))) := by
      simp only [star_add, star_sub, star_smul, mulVec_add, mulVec_sub, mulVec_smul,
        add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.star_def, starRingEnd_self_apply,
        show conj r = r by simp [r], huCu, hvCv]
      linear_combination r * r * (C (i, j) (i, j) + C (j, i) (j, i)) * (hω - 1)
    rw [hexp 1 (by norm_num), hexp (-1) (by norm_num),
      hexp Complex.I (by simp [Complex.conj_I]),
      hexp (-Complex.I) (by simp [Complex.conj_I]), hr2]
    simp only [map_one, map_neg, Complex.conj_I, neg_mul, mul_neg, neg_neg,
      sq, Complex.I_mul_I, Complex.I_sq]
    ring_nf
  have hre := congrArg Complex.re hid
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  unfold pairL pairG0 pairU0 pairV0
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  linarith

theorem pairGUV_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (hs : ∀ i : T, 0 ≤ s i) (k : T) (hprod_le : s (pairI k) * s (pairJ k) ≤ 1) :
    0 ≤ pairG0 s C k + pairU0 C k + pairV0 C k := by
  have hL := pairL_nonneg hc hs k
  have hU := pairU0_nonneg hc k
  have hV := pairV0_nonneg hc k
  unfold pairL at hL
  nlinarith

/-- Helper: every `3 × 3` matrix of the form `[[a, b], [c, d]]` with `a*d = b*c` has rank ≤ 1. -/
private theorem rank_one_of_det2_zero {a b c d : ℂ} (hdet : a * d = b * c) :
    ∃ u v : Fin 2 → ℂ,
      u 0 * v 0 = a ∧ u 0 * v 1 = b ∧ u 1 * v 0 = c ∧ u 1 * v 1 = d := by
  by_cases ha : a ≠ 0
  · refine ⟨![1, c / a], ![a, b], by simp, by simp, ?_, ?_⟩
    · simp [div_mul_cancel₀ _ ha]
    · show (c / a) * b = d
      rw [div_mul_eq_mul_div, div_eq_iff ha]
      linear_combination -hdet
  · push Not at ha; subst ha
    have hbc : b = 0 ∨ c = 0 := mul_eq_zero.mp (by simpa using hdet.symm)
    rcases hbc with rfl | rfl
    · refine ⟨![0, 1], ![c, d], by simp, by simp, by simp, by simp⟩
    · refine ⟨![b, d], ![0, 1], by simp, by simp, by simp, by simp⟩

set_option maxHeartbeats 800000 in
/-- Core 3D inequality from `lem:forms`: for a Hermitian `R + i[a]_×` satisfying
`qᵀ P q ≥ 2 |a · q|` for all real unit `q` (where `b = tr R`, `P = b I - R`),
we have `tr R² + 2 ‖a‖² + (9/2) ‖a‖² ≤ (187/54) b²`. -/
private theorem skew_sym_3d_bound {R : Matrix T T ℝ} {a : T → ℝ}
    (hR : R.IsHermitian)
    (hdom : ∀ q : T → ℝ, (∑ i, q i ^ 2) = 1 →
      2 * |∑ i, a i * q i| ≤ (R.trace) - ∑ i, ∑ j, q i * R i j * q j) :
    (∑ i, ∑ j, R i j ^ 2) + (13 / 2 : ℝ) * (∑ i, a i ^ 2) ≤ (187 / 54 : ℝ) * (R.trace) ^ 2 := by
  let b : ℝ := R.trace
  let P : Matrix T T ℝ := b • (1 : Matrix T T ℝ) - R
  have hP_herm : P.IsHermitian := (isHermitian_one.smul (by rfl)).sub hR
  -- Spectral decomposition of real symmetric 3×3 matrix P
  let Q : Matrix T T ℝ := hP_herm.eigenvectorUnitary
  have hQ1 : Qᴴ * Q = 1 := hP_herm.eigenvectorUnitary.property.1
  have hQ2 : Q * Qᴴ = 1 := hP_herm.eigenvectorUnitary.property.2
  have hPdiag : Qᴴ * P * Q = diagonal hP_herm.eigenvalues := by
    have hraw := hP_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    exact hraw
  let σ := Tuple.sort hP_herm.eigenvalues
  let U : Matrix T T ℝ := Q.submatrix id σ
  let p : T → ℝ := hP_herm.eigenvalues ∘ σ
  have hU1 : Uᴴ * U = 1 := by
    change Qᴴ.submatrix σ id * Q.submatrix id σ = 1
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hQ1, submatrix_one_equiv]
  have hU2 : U * Uᴴ = 1 := by
    change Q.submatrix id σ * Qᴴ.submatrix σ id = 1
    rw [submatrix_mul_equiv, hQ2, submatrix_id_id]
  have hUPU : Uᴴ * P * U = diagonal p := by
    change Qᴴ.submatrix σ id * P * Q.submatrix id σ = _
    have h3 : Qᴴ.submatrix σ id * P = (Qᴴ * P).submatrix σ id :=
      (Matrix.submatrix_mul Qᴴ P σ id id Function.bijective_id).symm
    rw [h3, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hPdiag]
    ext i j; simp [diagonal_apply, p]
  have hp_mono : Monotone p := Tuple.monotone_sort _
  have hp01 : p 0 ≤ p 1 := hp_mono (by decide)
  have hp12 : p 1 ≤ p 2 := hp_mono (by decide)
  have hPtr : p 0 + p 1 + p 2 = 2 * b := by
    have h1 := congrArg Matrix.trace hUPU
    rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_three] at h1
    have hPt : P.trace = 2 * b := by
      simp [P, b, trace_sub, trace_smul, Matrix.trace_one, Fintype.card_fin]; ring
    linarith
  let c : T → ℝ := Uᴴ *ᵥ a
  have hc_norm : ∑ i : T, c i ^ 2 = ∑ i : T, a i ^ 2 := by
    have h : c ⬝ᵥ c = a ⬝ᵥ a := by
      calc (Uᴴ *ᵥ a) ⬝ᵥ (Uᴴ *ᵥ a)
          = a ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ a)) := by
              rw [show Uᴴ = Uᵀ from Matrix.conjTranspose_eq_transpose_of_trivial U,
                dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
        _ = a ⬝ᵥ a := by rw [mulVec_mulVec, hU2, one_mulVec]
    simpa [dotProduct, sq] using h
  have hdom_c (w : T → ℝ) (hw : ∑ i : T, w i ^ 2 = 1) :
      2 * |∑ i : T, c i * w i| ≤ ∑ i : T, p i * w i ^ 2 := by
    let q : T → ℝ := U *ᵥ w
    have hq_norm : ∑ i : T, q i ^ 2 = 1 := by
      have h : q ⬝ᵥ q = w ⬝ᵥ w := by
        have hvt : (U *ᵥ w) ᵥ* U = Uᵀ *ᵥ (U *ᵥ w) := by
          simpa [transpose_transpose] using (vecMul_transpose Uᵀ (U *ᵥ w))
        calc (U *ᵥ w) ⬝ᵥ (U *ᵥ w)
            = ((U *ᵥ w) ᵥ* U) ⬝ᵥ w := dotProduct_mulVec (U *ᵥ w) U w
          _ = w ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ w)) := by rw [hvt, dotProduct_comm]
          _ = w ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ w)) := by
              rw [show Uᴴ = Uᵀ from Matrix.conjTranspose_eq_transpose_of_trivial U]
          _ = w ⬝ᵥ w := by rw [mulVec_mulVec, hU1, one_mulVec]
      simpa [dotProduct, sq] using h.trans (by simpa [dotProduct, sq] using hw)
    have haq : ∑ i : T, a i * q i = ∑ i : T, c i * w i := by
      have h : a ⬝ᵥ (U *ᵥ w) = (Uᴴ *ᵥ a) ⬝ᵥ w := by
        rw [dotProduct_mulVec]
        congr 1; ext i; simp [vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]
      simpa [dotProduct, q, c] using h
    have hqPq : ∑ i : T, p i * w i ^ 2 = b - ∑ i : T, ∑ j : T, q i * R i j * q j := by
      have h1 : w ⬝ᵥ (diagonal p *ᵥ w) = q ⬝ᵥ (P *ᵥ q) := by
        rw [← hUPU, show q = U *ᵥ w from rfl]
        calc w ⬝ᵥ ((Uᴴ * P * U) *ᵥ w)
            = w ⬝ᵥ (Uᴴ *ᵥ (P *ᵥ (U *ᵥ w))) := by rw [mulVec_mulVec, mulVec_mulVec]
          _ = (U *ᵥ w) ⬝ᵥ (P *ᵥ (U *ᵥ w)) := by
                rw [dotProduct_mulVec]
                congr 1; ext i; simp [vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]
      have h2 : w ⬝ᵥ (diagonal p *ᵥ w) = ∑ i : T, p i * w i ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, sq]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h3 : q ⬝ᵥ (P *ᵥ q) = b - ∑ i : T, ∑ j : T, q i * R i j * q j := by
        simp only [P, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, show q ⬝ᵥ q = 1 by simpa [dotProduct, sq] using hq_norm, mul_one]
        congr 1
        simp only [dotProduct, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hd := hdom q hq_norm
    rw [haq] at hd
    linarith
  -- Construct `z0 ≤ p 0` and unit `w` with `(p i - z0) * w i = c i`
  have hex : ∃ (z0 : ℝ) (w : T → ℝ), z0 ≤ p 0 ∧ (∑ i : T, w i ^ 2) = 1 ∧
      ∀ i : T, (p i - z0) * w i = c i := by
    let g1 : ℝ := if p 1 = p 0 then 0 else (c 1 / (p 1 - p 0)) ^ 2
    let g2 : ℝ := if p 2 = p 0 then 0 else (c 2 / (p 2 - p 0)) ^ 2
    by_cases hcase1 : c 0 = 0 ∧ (p 1 = p 0 → c 1 = 0) ∧ (p 2 = p 0 → c 2 = 0) ∧ g1 + g2 ≤ 1
    · rcases hcase1 with ⟨hc0, hc1, hc2, hgle⟩
      let w1 : ℝ := if p 1 = p 0 then 0 else c 1 / (p 1 - p 0)
      let w2 : ℝ := if p 2 = p 0 then 0 else c 2 / (p 2 - p 0)
      let w0 : ℝ := Real.sqrt (1 - (w1 ^ 2 + w2 ^ 2))
      have hw12 : w1 ^ 2 + w2 ^ 2 = g1 + g2 := by
        simp only [w1, w2, g1, g2]; split_ifs <;> simp
      refine ⟨p 0, ![w0, w1, w2], le_rfl, ?_, fun i => ?_⟩
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, w0, Real.sq_sqrt (by linarith : 0 ≤ 1 - (w1 ^ 2 + w2 ^ 2))]
        ring
      · fin_cases i
        · simp [hc0]
        · simp only [Matrix.cons_val_one, Matrix.head_cons, w1]
          split_ifs with h1
          · simp [h1, hc1 h1]
          · exact mul_div_cancel₀ _ (sub_ne_zero.mpr h1)
        · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, w2]
          split_ifs with h2
          · simp [h2, hc2 h2]
          · exact mul_div_cancel₀ _ (sub_ne_zero.mpr h2)
    · -- Case 2: g(z) = ∑ (c i / (p i - z))² strictly crosses 1 on (-∞, p 0)
      let g (z : ℝ) : ℝ := ∑ i : T, (c i / (p i - z)) ^ 2
      have hne_c : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ 1 < g1 + g2 := by
        by_contra h; push Not at h
        have hc0 : c 0 = 0 := h.1
        have hc1 : c 1 = 0 := h.2.1
        have hc2 : c 2 = 0 := h.2.2.1
        exact hcase1 ⟨hc0, fun _ => hc1, fun _ => hc2, h.2.2.2⟩
      -- Lower point zL < p 0 where g zL ≤ 1
      let S_c : ℝ := |c 0| + |c 1| + |c 2| + 1
      let zL : ℝ := p 0 - 2 * S_c
      have hSc_pos : 0 < S_c := by positivity
      have hzL_lt : zL < p 0 := by linarith
      have hg_zL : g zL ≤ 1 := by
        have hterm (i : T) : (c i / (p i - zL)) ^ 2 ≤ 1 / 3 := by
          have hpi : 2 * S_c ≤ p i - zL := by
            have := hp_mono (Fin.zero_le i); linarith
          have hpi_pos : 0 < p i - zL := by linarith
          have hci_le : |c i| ≤ S_c := by
            fin_cases i
            · change |c 0| ≤ S_c; dsimp only [S_c]; linarith [abs_nonneg (c 1), abs_nonneg (c 2)]
            · change |c 1| ≤ S_c; dsimp only [S_c]; linarith [abs_nonneg (c 0), abs_nonneg (c 2)]
            · change |c 2| ≤ S_c; dsimp only [S_c]; linarith [abs_nonneg (c 0), abs_nonneg (c 1)]
          have hdiv : |c i / (p i - zL)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hpi_pos, div_le_div_iff₀ hpi_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hsq : (c i / (p i - zL)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs (c i / (p i - zL))]
            exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
          linarith
        calc g zL ≤ ∑ _i : T, (1 / 3 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
          _ = 1 := by simp [Fin.sum_univ_three]
      -- Upper point zR ∈ [zL, p 0) where 1 ≤ g zR
      have hex_zR : ∃ zR : ℝ, zL ≤ zR ∧ zR < p 0 ∧ 1 ≤ g zR := by
        by_cases h0ne : c 0 ≠ 0
        · let ε : ℝ := min S_c (|c 0| / 2)
          have hε_pos : 0 < ε := lt_min hSc_pos (div_pos (abs_pos.mpr h0ne) (by norm_num))
          refine ⟨p 0 - ε, by linarith [min_le_left S_c (|c 0| / 2)], by linarith, ?_⟩
          have hterm : 1 ≤ (c 0 / (p 0 - (p 0 - ε))) ^ 2 := by
            have heq : p 0 - (p 0 - ε) = ε := by ring
            rw [heq, ← sq_abs (c 0 / ε), abs_div, abs_of_pos hε_pos]
            have h2 : 1 ≤ |c 0| / ε :=
              (one_le_div hε_pos).mpr (by linarith [min_le_right S_c (|c 0| / 2)])
            nlinarith
          exact hterm.trans (Finset.single_le_sum
            (f := fun i : T => (c i / (p i - (p 0 - ε))) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ 0))
        · push Not at h0ne
          by_cases h1p : p 1 = p 0 ∧ c 1 ≠ 0
          · let ε : ℝ := min S_c (|c 1| / 2)
            have hε_pos : 0 < ε := lt_min hSc_pos (div_pos (abs_pos.mpr h1p.2) (by norm_num))
            refine ⟨p 0 - ε, by linarith [min_le_left S_c (|c 1| / 2)], by linarith, ?_⟩
            have hterm : 1 ≤ (c 1 / (p 1 - (p 0 - ε))) ^ 2 := by
              have heq : p 1 - (p 0 - ε) = ε := by linarith [h1p.1]
              rw [heq, ← sq_abs (c 1 / ε), abs_div, abs_of_pos hε_pos]
              have h2 : 1 ≤ |c 1| / ε :=
                (one_le_div hε_pos).mpr (by linarith [min_le_right S_c (|c 1| / 2)])
              nlinarith
            exact hterm.trans (Finset.single_le_sum
              (f := fun i : T => (c i / (p i - (p 0 - ε))) ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ 1))
          · by_cases h2p : p 2 = p 0 ∧ c 2 ≠ 0
            · let ε : ℝ := min S_c (|c 2| / 2)
              have hε_pos : 0 < ε := lt_min hSc_pos (div_pos (abs_pos.mpr h2p.2) (by norm_num))
              refine ⟨p 0 - ε, by linarith [min_le_left S_c (|c 2| / 2)], by linarith, ?_⟩
              have hterm : 1 ≤ (c 2 / (p 2 - (p 0 - ε))) ^ 2 := by
                have heq : p 2 - (p 0 - ε) = ε := by linarith [h2p.1]
                rw [heq, ← sq_abs (c 2 / ε), abs_div, abs_of_pos hε_pos]
                have h2 : 1 ≤ |c 2| / ε :=
                  (one_le_div hε_pos).mpr (by linarith [min_le_right S_c (|c 2| / 2)])
                nlinarith
              exact hterm.trans (Finset.single_le_sum
                (f := fun i : T => (c i / (p i - (p 0 - ε))) ^ 2)
                (fun i _ => sq_nonneg _) (Finset.mem_univ 2))
            · have hgt : 1 < g1 + g2 := by
                by_contra hle; push Not at hle
                exact hcase1 ⟨h0ne, fun h => by_contra fun hc => h1p ⟨h, hc⟩,
                  fun h => by_contra fun hc => h2p ⟨h, hc⟩, hle⟩
              let f (z : ℝ) : ℝ :=
                (if p 1 = p 0 then (0 : ℝ) else (c 1 / (p 1 - z)) ^ 2) +
                (if p 2 = p 0 then (0 : ℝ) else (c 2 / (p 2 - z)) ^ 2)
              have hcont_at : ContinuousAt f (p 0) := by
                apply ContinuousAt.add
                · by_cases h1 : p 1 = p 0
                  · simp only [h1, ↓reduceIte]; exact continuousAt_const
                  · simp only [h1, ↓reduceIte]
                    exact ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
                      (sub_ne_zero.mpr h1)).pow 2)
                · by_cases h2 : p 2 = p 0
                  · simp only [h2, ↓reduceIte]; exact continuousAt_const
                  · simp only [h2, ↓reduceIte]
                    exact ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
                      (sub_ne_zero.mpr h2)).pow 2)
              have hval : f (p 0) = g1 + g2 := rfl
              have htend := hcont_at.continuousWithinAt (s := Set.Iio (p 0)) |>.tendsto
              rw [hval] at htend
              have hev : ∀ᶠ z in nhdsWithin (p 0) (Set.Iio (p 0)), 1 < f z :=
                htend.eventually (Ioi_mem_nhds hgt)
              have hmem : ∀ᶠ z in nhdsWithin (p 0) (Set.Iio (p 0)), zL < z ∧ z < p 0 :=
                Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzL_lt)) self_mem_nhdsWithin
              obtain ⟨zR, hzR1, hzR2, hzR3⟩ := (hev.and hmem).exists
              refine ⟨zR, hzR2.le, hzR3, hzR1.le.trans ?_⟩
              rw [show g zR = (c 0 / (p 0 - zR)) ^ 2 + (c 1 / (p 1 - zR)) ^ 2 +
                (c 2 / (p 2 - zR)) ^ 2 by simp [g, Fin.sum_univ_three]]
              have h1le : (if p 1 = p 0 then (0 : ℝ) else (c 1 / (p 1 - zR)) ^ 2) ≤ (c 1 / (p 1 - zR)) ^ 2 := by
                split_ifs
                · exact sq_nonneg _
                · exact le_rfl
              have h2le : (if p 2 = p 0 then (0 : ℝ) else (c 2 / (p 2 - zR)) ^ 2) ≤ (c 2 / (p 2 - zR)) ^ 2 := by
                split_ifs
                · exact sq_nonneg _
                · exact le_rfl
              linarith [sq_nonneg (c 0 / (p 0 - zR))]
      obtain ⟨zR, hzLR, hzRp, hg_zR⟩ := hex_zR
      have hg_cont : ContinuousOn g (Set.Icc zL zR) :=
        continuousOn_finsetSum _ fun i _ =>
          (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun z hz =>
            ne_of_gt (sub_pos.mpr (lt_of_lt_of_le (lt_of_le_of_lt hz.2 hzRp) (hp_mono (Fin.zero_le i))))).pow 2
      obtain ⟨z0, hz0_mem, hz0_eq⟩ := intermediate_value_Icc hzLR hg_cont ⟨hg_zL, hg_zR⟩
      have hz0_lt : z0 < p 0 := lt_of_le_of_lt hz0_mem.2 hzRp
      refine ⟨z0, fun i => c i / (p i - z0), hz0_lt.le, hz0_eq, fun i =>
        mul_div_cancel₀ _ (ne_of_gt (by
          have h0i : p 0 ≤ p i := hp_mono (Fin.zero_le i)
          linarith))⟩
  obtain ⟨z0, w, hz0_le, hw_unit, hpw⟩ := hex
  have hr_nn (i : T) : 0 ≤ p i - z0 := sub_nonneg.mpr (hz0_le.trans (hp_mono (Fin.zero_le i)))
  have haq_eq : ∑ i : T, c i * w i = ∑ i : T, (p i - z0) * w i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [← hpw i]; ring
  have haq_nn : 0 ≤ ∑ i : T, c i * w i := by
    rw [haq_eq]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hr_nn i) (sq_nonneg _)
  have hPw_eq : ∑ i : T, p i * w i ^ 2 = z0 + ∑ i : T, c i * w i := by
    rw [haq_eq]
    calc ∑ i : T, p i * w i ^ 2
        = ∑ i : T, (z0 * w i ^ 2 + (p i - z0) * w i ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = z0 * (∑ i : T, w i ^ 2) + ∑ i : T, (p i - z0) * w i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = z0 + ∑ i : T, (p i - z0) * w i ^ 2 := by rw [hw_unit, mul_one]
  have hz0_ge_aq : ∑ i : T, c i * w i ≤ z0 := by
    have hd := hdom_c w hw_unit
    rw [abs_of_nonneg haq_nn, hPw_eq] at hd
    linarith
  have hz0_nn : 0 ≤ z0 := haq_nn.trans hz0_ge_aq
  set r0 := p 0 - z0; set r1 := p 1 - z0; set r2 := p 2 - z0
  have hr0 : 0 ≤ r0 := hr_nn 0
  have hr1 : 0 ≤ r1 := hr_nn 1
  have hr2 : 0 ≤ r2 := hr_nn 2
  have htr_r : r0 + r1 + r2 = 2 * b - 3 * z0 := by dsimp only [r0, r1, r2]; linarith
  have ha_bound : ∑ i : T, a i ^ 2 ≤ (2 * b - 3 * z0) * z0 := by
    rw [← hc_norm]
    have h1 : ∑ i : T, c i ^ 2 = ∑ i : T, (p i - z0) ^ 2 * w i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [← hpw i]; ring
    rw [h1]
    have hle_tr (i : T) : p i - z0 ≤ 2 * b - 3 * z0 := by
      fin_cases i
      · change r0 ≤ 2 * b - 3 * z0; linarith
      · change r1 ≤ 2 * b - 3 * z0; linarith
      · change r2 ≤ 2 * b - 3 * z0; linarith
    calc ∑ i : T, (p i - z0) ^ 2 * w i ^ 2
        ≤ ∑ i : T, (2 * b - 3 * z0) * ((p i - z0) * w i ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            have hnn := hr_nn i
            have hle := hle_tr i
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (2 * b - 3 * z0) * ∑ i : T, c i * w i := by rw [← Finset.mul_sum, haq_eq]
      _ ≤ (2 * b - 3 * z0) * z0 := mul_le_mul_of_nonneg_left hz0_ge_aq (by linarith)
  have hP2_bound : ∑ i : T, p i ^ 2 ≤ (2 * b - 2 * z0) ^ 2 + 2 * z0 ^ 2 := by
    rw [Fin.sum_univ_three]
    have hsum_sq : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 ≤ (r0 + r1 + r2) ^ 2 := by
      nlinarith [mul_nonneg hr0 hr1, mul_nonneg hr0 hr2, mul_nonneg hr1 hr2]
    have heq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 =
        (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) + 2 * z0 * (r0 + r1 + r2) + 3 * z0 ^ 2 := by
      dsimp only [r0, r1, r2]; ring
    rw [heq, htr_r]
    nlinarith
  have hP2_eq : ∑ i : T, ∑ j : T, P i j ^ 2 = ∑ i : T, p i ^ 2 := by
    have htr1 : (P * P).trace = ∑ i : T, ∑ j : T, P i j ^ 2 := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, sq]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [show P j i = P i j by simpa [conjTranspose_apply] using hP_herm.apply i j]
    have htr2 : (P * P).trace = ∑ i : T, p i ^ 2 := by
      have hsq : Uᴴ * (P * P) * U = diagonal (fun i => p i ^ 2) := by
        have hx : Uᴴ * (P * P) * U = (Uᴴ * P * U) * (Uᴴ * P * U) := by
          calc Uᴴ * (P * P) * U
              = Uᴴ * (P * (1 * P)) * U := by rw [Matrix.one_mul]
            _ = Uᴴ * (P * ((U * Uᴴ) * P)) * U := by rw [hU2]
            _ = (Uᴴ * P * U) * (Uᴴ * P * U) := by simp only [Matrix.mul_assoc]
        rw [hx, hUPU, diagonal_mul_diagonal]
        ext i j; simp [diagonal_apply, sq]
      have := congrArg Matrix.trace hsq
      rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal] at this
      exact this
    linarith
  have hR2_eq : ∑ i : T, ∑ j : T, R i j ^ 2 = (∑ i : T, ∑ j : T, P i j ^ 2) - b ^ 2 := by
    have htrR : R.trace = R 0 0 + R 1 1 + R 2 2 := by
      simp [Matrix.trace, diag_apply, Fin.sum_univ_three]
    have htrRb : R 0 0 + R 1 1 + R 2 2 = b := by rw [← htrR]
    have hexp : ∑ i : T, ∑ j : T, P i j ^ 2 =
        3 * b ^ 2 - 2 * b * (R 0 0 + R 1 1 + R 2 2) + ∑ i : T, ∑ j : T, R i j ^ 2 := by
      simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [htrRb] at hexp; linarith
  nlinarith [sq_nonneg (z0 - 5 * b / 27)]

/-- `lem:forms`, 3D inequality: `(187/54) (tr H)² - tr H² - (9/4) λ ≥ 0`. -/
theorem lem_forms_H_bound {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (hs : ∀ i : T, 0 ≤ s i) (k : T) : 0 ≤ pairHForm s C k := by
  set i := pairI k; set j := pairJ k
  have hij : i ≠ j := (pair_distinct k).1
  have hH_h : (pairH s C k).IsHermitian := by
    simp only [IsHermitian, pairH, conjTranspose_mul, conjTranspose_conjTranspose,
      hc.1.eq, Matrix.mul_assoc]
  -- Transformation matrix T: columns (1/√2, 1/√2, 0), (i/√2, -i/√2, 0), (0, 0, 1)
  let s2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hs2_sq : s2 * s2 = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ)
    rw [← Complex.ofReal_mul, h]; norm_num
  let Tm : Small := Matrix.of fun r c =>
    match r, c with
    | 0, 0 => s2 | 0, 1 => Complex.I * s2 | 0, 2 => 0
    | 1, 0 => s2 | 1, 1 => -Complex.I * s2 | 1, 2 => 0
    | 2, 0 => 0  | 2, 1 => 0               | 2, 2 => 1
  have hT1 : Tmᴴ * Tm = 1 := by
    have hcs2 : conj s2 = s2 := by simp [s2]
    have hs2_2 : s2 ^ 2 = (1 / 2 : ℂ) := by rw [sq, hs2_sq]
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp only [Tm, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, of_apply,
        Matrix.one_apply, Complex.star_def, map_mul, map_neg, map_zero,
        map_one, Complex.conj_I, hcs2, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
      first
        | (norm_num; done)
        | (rw [hs2_sq]; norm_num; done)
        | (ring_nf; simp only [Complex.I_sq, hs2_2]; norm_num; done)
        | (rw [show -(Complex.I * s2 * (Complex.I * s2)) + -(Complex.I * s2 * (Complex.I * s2)) =
              -(2 : ℂ) * Complex.I ^ 2 * (s2 * s2) by ring, Complex.I_sq, hs2_sq]; norm_num; done)
  have hT2 : Tm * Tmᴴ = 1 := mul_eq_one_comm.mp hT1
  let K : Small := Tmᴴ * pairH s C k * Tm
  have hK_h : K.IsHermitian := by
    dsimp only [K]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH_h.eq, Matrix.mul_assoc]
  -- Positivity of `z† K z` for every complex `z` with `zᵀ z = 0`
  have hK_null (z : Wick.C) (hnull : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0) :
      0 ≤ (star z ⬝ᵥ (K *ᵥ z)).re := by
    let w : T × T → ℂ := (pairB s k * Tm) *ᵥ z
    have hB_Tm (p : T × T) : w p =
        (Real.sqrt (2 * s i * s j) : ℂ) * (s2 * (z 0 + Complex.I * z 1)) * eij i j p +
        (Real.sqrt (2 * s i * s j) : ℂ) * (s2 * (z 0 - Complex.I * z 1)) * eij j i p +
        pairD s k p * z 2 := by
      simp only [w, ← mulVec_mulVec]
      change (pairB s k *ᵥ (Tm *ᵥ z)) p = _
      simp only [mulVec, dotProduct, Fin.sum_univ_three, pairB, of_apply, Fin.isValue, Tm]
      ring
    have heval : star z ⬝ᵥ (K *ᵥ z) = star w ⬝ᵥ (C *ᵥ w) := by
      simp only [K, w, pairH, ← mulVec_mulVec, ← dotProduct_mulVec, star_mulVec,
        conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [heval]
    have hd_eq (a b : T) : pairD s k (a, b) =
        (if a = i ∧ b = i then (s j : ℂ) else 0) -
        (if a = j ∧ b = j then (s i : ℂ) else 0) := by
      simp [pairD, eij, i, j]
    have hd_ij : pairD s k (i, j) = 0 := by rw [hd_eq]; simp [hij, hij.symm]
    have hd_ji : pairD s k (j, i) = 0 := by rw [hd_eq]; simp [hij, hij.symm]
    have hd_ii : pairD s k (i, i) = (s j : ℂ) := by rw [hd_eq]; simp [hij, hij.symm]
    have hd_jj : pairD s k (j, j) = -(s i : ℂ) := by rw [hd_eq]; simp [hij, hij.symm]
    have hdet : (w (i, i)) * (w (j, j)) = (w (i, j)) * (w (j, i)) := by
      have hwii : w (i, i) = (s j : ℂ) * z 2 := by
        rw [hB_Tm]; simp [eij, hij, hij.symm, hd_ii]
      have hwjj : w (j, j) = -(s i : ℂ) * z 2 := by
        rw [hB_Tm]; simp [eij, hij, hij.symm, hd_jj]
      have hwij : w (i, j) = (Real.sqrt (2 * s i * s j) : ℂ) * (s2 * (z 0 + Complex.I * z 1)) := by
        rw [hB_Tm]; simp [eij, hij, hij.symm, hd_ij]
      have hwji : w (j, i) = (Real.sqrt (2 * s i * s j) : ℂ) * (s2 * (z 0 - Complex.I * z 1)) := by
        rw [hB_Tm]; simp [eij, hij, hij.symm, hd_ji]
      rw [hwii, hwjj, hwij, hwji]
      have hsr2 : (Real.sqrt (2 * s i * s j) : ℂ) * (Real.sqrt (2 * s i * s j) : ℂ) =
          ((2 * s i * s j : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (mul_nonneg (by norm_num) (hs i)) (hs j))]
      have hprod : ((Real.sqrt (2 * s i * s j) : ℂ) * s2) * ((Real.sqrt (2 * s i * s j) : ℂ) * s2) =
          (s i : ℂ) * (s j : ℂ) := by
        calc
          _ = ((Real.sqrt (2 * s i * s j) : ℂ) * (Real.sqrt (2 * s i * s j) : ℂ)) * (s2 * s2) := by ring
          _ = ((2 * s i * s j : ℝ) : ℂ) * (1 / 2 : ℂ) := by rw [hsr2, hs2_sq]
          _ = (s i : ℂ) * (s j : ℂ) := by push_cast; ring
      have hz2 : z 2 ^ 2 = -(z 0 ^ 2 + z 1 ^ 2) := by linear_combination hnull
      calc (s j : ℂ) * z 2 * (-(s i : ℂ) * z 2)
          = -((s i : ℂ) * (s j : ℂ)) * z 2 ^ 2 := by ring
        _ = ((s i : ℂ) * (s j : ℂ)) * (z 0 ^ 2 + z 1 ^ 2) := by rw [hz2]; ring
        _ = ((Real.sqrt (2 * s i * s j) : ℂ) * s2) * ((Real.sqrt (2 * s i * s j) : ℂ) * s2) *
            ((z 0 + Complex.I * z 1) * (z 0 - Complex.I * z 1)) := by
              rw [hprod]; ring_nf; rw [Complex.I_sq]; ring
        _ = _ := by ring
    obtain ⟨u2, v2, h00, h01, h10, h11⟩ := rank_one_of_det2_zero hdet
    let x : Wick.C := fun t => if t = i then u2 0 else if t = j then u2 1 else 0
    let y : Wick.C := fun t => if t = i then v2 0 else if t = j then v2 1 else 0
    have hw_eq : w = ket x y := by
      funext ⟨a, b⟩
      by_cases ha_i : a = i
      · subst ha_i
        by_cases hb_i : b = i
        · subst hb_i; simp [ket, x, y, h00.symm]
        · by_cases hb_j : b = j
          · subst hb_j; simp [ket, x, y, hij, hij.symm, h01.symm]
          · rw [hB_Tm, hd_eq]; simp [ket, x, y, eij, hb_i, hb_j]
      · by_cases ha_j : a = j
        · subst ha_j
          by_cases hb_i : b = i
          · subst hb_i; simp [ket, x, y, hij, hij.symm, h10.symm]
          · by_cases hb_j : b = j
            · subst hb_j; simp [ket, x, y, hij, hij.symm, h11.symm]
            · rw [hB_Tm, hd_eq]; simp [ket, x, y, eij, hb_i, hb_j]
        · rw [hB_Tm, hd_eq]; simp [ket, x, y, eij, ha_i, ha_j]
    rw [hw_eq]
    refine hc.2.2 x y ?_
    rw [← hw_eq]
    have hperp : star w ⬝ᵥ schmidtVec s = 0 := by
      fin_cases k <;>
        simp [dotProduct, hB_Tm, pairD, schmidtVec, eij, i, j, pairI, pairJ,
          Fintype.sum_prod_type, Fin.sum_univ_three, Complex.conj_ofReal] <;>
        ring
    exact hperp
  -- Real symmetric part `R` and imaginary vector `a` with `K = R + i [a]_×`
  let R : Matrix T T ℝ := Matrix.of fun p q => (K p q).re
  let a : T → ℝ := ![(K 1 2).im, (K 2 0).im, (K 0 1).im]
  have hR_herm : R.IsHermitian := by
    ext p q; simpa [R, conjTranspose_apply] using congrArg Complex.re (hK_h.apply p q)
  have hK_im (p q : T) : (K p q).im =
      match p, q with
      | 0, 1 => a 2 | 1, 0 => -a 2
      | 2, 0 => a 1 | 0, 2 => -a 1
      | 1, 2 => a 0 | 2, 1 => -a 0
      | _, _ => 0 := by
    have hh := congrArg Complex.im (hK_h.apply p q)
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh
    fin_cases p <;> fin_cases q <;> simp [a] at hh ⊢ <;> linarith
  have hdom : ∀ q : T → ℝ, (∑ t, q t ^ 2) = 1 →
      2 * |∑ t, a t * q t| ≤ R.trace - ∑ p, ∑ q', q p * R p q' * q q' := by
    intro q hq
    -- Construct real orthonormal x, y explicitly by picking a coordinate ≠ 0
    have hex_xy : ∃ x y : T → ℝ,
        (∑ t, x t ^ 2) = 1 ∧ (∑ t, y t ^ 2) = 1 ∧ (∑ t, x t * y t) = 0 ∧
        x 1 * y 2 - x 2 * y 1 = q 0 ∧
        x 2 * y 0 - x 0 * y 2 = q 1 ∧
        x 0 * y 1 - x 1 * y 0 = q 2 := by
      have hq3 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by rwa [Fin.sum_univ_three] at hq
      let r12 := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
      by_cases hr : r12 = 0
      · have h01 : q 0 ^ 2 + q 1 ^ 2 = 0 := by
          have := Real.sq_sqrt (by positivity : 0 ≤ q 0 ^ 2 + q 1 ^ 2)
          dsimp only [r12] at hr; rw [hr, zero_pow (by norm_num)] at this; exact this.symm
        have hq0 : q 0 = 0 := by nlinarith
        have hq1 : q 1 = 0 := by nlinarith
        have hq2 : q 2 = 1 ∨ q 2 = -1 := sq_eq_one_iff.mp (by linarith)
        rcases hq2 with h2 | h2
        · refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [Fin.sum_univ_three, hq0, hq1, h2]
        · refine ⟨![1, 0, 0], ![0, -1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [Fin.sum_univ_three, hq0, hq1, h2]
      · have hrp : 0 < r12 := (Real.sqrt_nonneg _).lt_of_ne' hr
        have hr2 : r12 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := Real.sq_sqrt (by positivity)
        refine ⟨![-q 1 / r12, q 0 / r12, 0],
                ![-q 0 * q 2 / r12, -q 1 * q 2 / r12, r12], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrp.ne']; linarith [hr2]
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrp.ne']; nlinarith [hr2, hq3]
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrp.ne']; ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrp.ne']; ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrp.ne']; ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrp.ne']; linear_combination -q 2 * hr2
    obtain ⟨x, y, hx1, hy1, hxy, hc0, hc1, hc2⟩ := hex_xy
    have htest (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
        0 ≤ (R.trace - ∑ p, ∑ q', q p * R p q' * q q') - 2 * sgn * (∑ t, a t * q t) := by
      let z : Wick.C := fun t => (x t : ℂ) + ((sgn * y t : ℝ) : ℂ) * Complex.I
      have hnull : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by
        have hre : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2).re = 0 := by
          have hs2' : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp [z, pow_two, Complex.mul_re]
          rw [Fin.sum_univ_three] at hx1 hy1
          nlinarith
        have him : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2).im = 0 := by
          simp [z, pow_two, Complex.mul_im]
          rw [Fin.sum_univ_three] at hxy
          linear_combination 2 * sgn * hxy
        exact Complex.ext hre him
      have hnn := hK_null z hnull
      have hxx_yy : ∑ p, ∑ q', (x p * R p q' * x q' + y p * R p q' * y q') =
          R.trace - ∑ p, ∑ q', q p * R p q' * q q' := by
        -- Orthonormal basis `[x, y, q]` has `x xᵀ + y yᵀ + q qᵀ = I`
        let O : Matrix T T ℝ := Matrix.of fun p t => ![x, y, q] t p
        have hxq : ∑ t, x t * q t = 0 := by
          have h : q 0 = x 1 * y 2 - x 2 * y 1 := hc0.symm
          have h1 : q 1 = x 2 * y 0 - x 0 * y 2 := hc1.symm
          have h2 : q 2 = x 0 * y 1 - x 1 * y 0 := hc2.symm
          rw [Fin.sum_univ_three, h, h1, h2]; ring
        have hyq : ∑ t, y t * q t = 0 := by
          have h : q 0 = x 1 * y 2 - x 2 * y 1 := hc0.symm
          have h1 : q 1 = x 2 * y 0 - x 0 * y 2 := hc1.symm
          have h2 : q 2 = x 0 * y 1 - x 1 * y 0 := hc2.symm
          rw [Fin.sum_univ_three, h, h1, h2]; ring
        have hO1 : Oᴴ * O = 1 := by
          ext p t
          have he : (Oᴴ * O) p t = ∑ r, ![x, y, q] p r * ![x, y, q] t r := by
            simp [O, Matrix.mul_apply, conjTranspose_apply]
          rw [he]
          fin_cases p <;> fin_cases t <;>
            simp [Matrix.one_apply, show ∑ r, x r * x r = 1 by simpa [sq] using hx1,
              show ∑ r, y r * y r = 1 by simpa [sq] using hy1,
              show ∑ r, q r * q r = 1 by simpa [sq] using hq, hxy, hxq, hyq,
              show ∑ r, y r * x r = 0 by simpa [mul_comm] using hxy,
              show ∑ r, q r * x r = 0 by simpa [mul_comm] using hxq,
              show ∑ r, q r * y r = 0 by simpa [mul_comm] using hyq]
        have hO2 : O * Oᴴ = 1 := mul_eq_one_comm.mp hO1
        have htr_eq : (Oᴴ * R * O).trace = R.trace := by
          rw [trace_mul_cycle, hO2, Matrix.one_mul]
        have hdiag (t : T) : (Oᴴ * R * O) t t =
            ∑ p, ∑ q', ![x, y, q] t p * R p q' * ![x, y, q] t q' := by
          simp only [O, Matrix.mul_apply, conjTranspose_apply, of_apply, star_trivial,
            Finset.sum_mul]
          rw [Finset.sum_comm]
        have htr3 : (Oᴴ * R * O) 0 0 + (Oᴴ * R * O) 1 1 + (Oᴴ * R * O) 2 2 = R.trace := by
          simpa [Matrix.trace, diag_apply, Fin.sum_univ_three] using htr_eq
        rw [hdiag 0, hdiag 1, hdiag 2] at htr3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at htr3
        simp_rw [Finset.sum_add_distrib]
        linarith
      have heval : (star z ⬝ᵥ (K *ᵥ z)).re =
          (∑ p, ∑ q', (x p * R p q' * x q' + y p * R p q' * y q')) -
          2 * sgn * (∑ t, a t * q t) := by
        have hRs : ∀ p q', R q' p = R p q' := fun p q' => by
          simpa [conjTranspose_apply] using hR_herm.apply p q'
        have hterm (p q' : T) :
            (conj (z p) * (K p q' * z q')).re =
              (x p * x q' + sgn ^ 2 * y p * y q') * R p q' +
              sgn * (x q' * y p - x p * y q') * (K p q').im := by
          simp only [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
            Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.neg_re, Complex.neg_im, show (K p q').re = R p q' from rfl]
          ring
        simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum,
          Complex.re_sum, hterm]
        have hs2' : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [hs2', one_mul, Fin.sum_univ_three, hK_im, hRs 0 1, hRs 0 2, hRs 1 2]
        rw [← hc0, ← hc1, ← hc2]
        ring
      rw [heval, hxx_yy] at hnn
      linarith
    have h1 := htest 1 (Or.inl rfl)
    have h2 := htest (-1) (Or.inr rfl)
    by_cases haq : 0 ≤ ∑ t, a t * q t
    · rw [abs_of_nonneg haq]; linarith
    · push Not at haq; rw [abs_of_neg haq]; linarith
  -- Relate `tr H = tr R`, `frobSq H = frobSq R + 2 ‖a‖²`, `pairLam = 2 ‖a‖²`
  have htr_eq : (pairH s C k).trace.re = R.trace := by
    have ht : K.trace = (pairH s C k).trace := by
      rw [show K = Tmᴴ * pairH s C k * Tm from rfl, trace_mul_cycle, hT2, Matrix.one_mul]
    rw [← ht]
    simp [Matrix.trace, diag_apply, R, Complex.re_sum]
  have hfrob_eq : frobSq (pairH s C k) = (∑ p, ∑ q, R p q ^ 2) + 2 * ∑ t, a t ^ 2 := by
    have hfK : frobSq K = frobSq (pairH s C k) := by
      rw [frobSq_eq_tr2 hK_h, frobSq_eq_tr2 hH_h]
      have hK2 : K * K = Tmᴴ * (pairH s C k * pairH s C k) * Tm := by
        calc K * K = Tmᴴ * pairH s C k * (Tm * Tmᴴ) * pairH s C k * Tm := by
              simp only [K, Matrix.mul_assoc]
          _ = Tmᴴ * (pairH s C k * pairH s C k) * Tm := by
              rw [hT2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [tr2, tr2, hK2, trace_mul_cycle, hT2, Matrix.one_mul]
    rw [← hfK, frobSq_eq_sum]
    simp only [Complex.normSq_apply, show ∀ p q, (K p q).re = R p q from fun _ _ => rfl,
      Fin.sum_univ_three, hK_im, sq]
    ring
  have hlam_eq : pairLam s C k = 2 * ∑ t, a t ^ 2 := by
    have hK_entry (p q : T) : K p q = ∑ u, ∑ v, conj (Tm u p) * pairH s C k u v * Tm v q := by
      simp [K, Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
    have hH00 : (pairH s C k 0 0).im = 0 := by
      have := congrArg Complex.im (hH_h.apply 0 0); simp [conjTranspose_apply] at this; linarith
    have hH11 : (pairH s C k 1 1).im = 0 := by
      have := congrArg Complex.im (hH_h.apply 1 1); simp [conjTranspose_apply] at this; linarith
    have hH10 : pairH s C k 1 0 = conj (pairH s C k 0 1) := by
      simpa [conjTranspose_apply, Complex.star_def] using (hH_h.apply 1 0).symm
    have ha2 : a 2 = ((pairH s C k 0 0).re - (pairH s C k 1 1).re) / 2 := by
      have hK01_eq : K 0 1 =
          s2 * pairH s C k 0 0 * (Complex.I * s2) +
          s2 * pairH s C k 0 1 * (-Complex.I * s2) +
          s2 * conj (pairH s C k 0 1) * (Complex.I * s2) +
          s2 * pairH s C k 1 1 * (-Complex.I * s2) := by
        simp [hK_entry, Fin.sum_univ_three, Tm, show conj s2 = s2 by simp [s2], hH10]; ring
      have hsimp : K 0 1 =
          (s2 * s2) * Complex.I * (pairH s C k 0 0 - pairH s C k 1 1 +
            (conj (pairH s C k 0 1) - pairH s C k 0 1)) := by
        rw [hK01_eq]; ring
      have hcoef : s2 * s2 = (1 / 2 : ℂ) := hs2_sq
      rw [show a 2 = (K 0 1).im from rfl, hsimp, hcoef]
      simp [Complex.mul_im, hH00, hH11]; ring
    have ha01 : a 0 ^ 2 + a 1 ^ 2 = (1 / 2 : ℝ) * Complex.normSq (pairH s C k 0 2 - conj (pairH s C k 1 2)) := by
      have hK12 : K 1 2 = (-Complex.I * s2) * (pairH s C k 0 2 - pairH s C k 1 2) := by
        simp [hK_entry, Fin.sum_univ_three, Tm, show conj s2 = s2 by simp [s2], Complex.conj_I]; ring
      have hK20 : K 2 0 = s2 * (conj (pairH s C k 0 2) + conj (pairH s C k 1 2)) := by
        have h20 : pairH s C k 2 0 = conj (pairH s C k 0 2) := by
          simpa [conjTranspose_apply, Complex.star_def] using (hH_h.apply 2 0).symm
        have h21 : pairH s C k 2 1 = conj (pairH s C k 1 2) := by
          simpa [conjTranspose_apply, Complex.star_def] using (hH_h.apply 2 1).symm
        simp [hK_entry, Fin.sum_univ_three, Tm, h20, h21]; ring
      have hs2r : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have h0im : a 0 = (Real.sqrt 2)⁻¹ * ((pairH s C k 1 2).re - (pairH s C k 0 2).re) := by
        have := congrArg Complex.im hK12
        simp only [s2, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, Complex.sub_im] at this
        change (K 1 2).im = _
        linarith
      have h1im : a 1 = -(Real.sqrt 2)⁻¹ * ((pairH s C k 0 2).im + (pairH s C k 1 2).im) := by
        have := congrArg Complex.im hK20
        simp only [s2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.conj_im] at this
        change (K 2 0).im = _
        linarith
      rw [h0im, h1im, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [hs2r]
    unfold pairLam; dsimp only
    rw [Fin.sum_univ_three, ha2]
    linarith [ha01]
  have hbd := skew_sym_3d_bound hR_herm hdom
  unfold pairHForm; dsimp only
  rw [htr_eq, hfrob_eq, hlam_eq]
  linarith

/-! ### Exact list of 69 nonnegative forms (`main.tex:1076-1086`) -/

/-- The 12 integral triples of sum 4 and max < 4 in lexicographic order. -/
def radii12 : Fin 12 → T → ℕ
  | 0  => ![0, 1, 3]
  | 1  => ![0, 2, 2]
  | 2  => ![0, 3, 1]
  | 3  => ![1, 0, 3]
  | 4  => ![1, 1, 2]
  | 5  => ![1, 2, 1]
  | 6  => ![1, 3, 0]
  | 7  => ![2, 0, 2]
  | 8  => ![2, 1, 1]
  | 9  => ![2, 2, 0]
  | 10 => ![3, 0, 1]
  | 11 => ![3, 1, 0]

/-- The 9 linear pairs `(a_i, b_i)`: for each `k = 0,1,2`,
`(U₀, V₀), (G₀+U₀+V₀, G₀+U₀+V₀), (L, L)`. -/
def linPair (s : T → ℝ) (C : Big) : Fin 9 → ℝ × ℝ
  | 0 => (pairU0 C 0, pairV0 C 0)
  | 1 => (pairG0 s C 0 + pairU0 C 0 + pairV0 C 0, pairG0 s C 0 + pairU0 C 0 + pairV0 C 0)
  | 2 => (pairL s C 0, pairL s C 0)
  | 3 => (pairU0 C 1, pairV0 C 1)
  | 4 => (pairG0 s C 1 + pairU0 C 1 + pairV0 C 1, pairG0 s C 1 + pairU0 C 1 + pairV0 C 1)
  | 5 => (pairL s C 1, pairL s C 1)
  | 6 => (pairU0 C 2, pairV0 C 2)
  | 7 => (pairG0 s C 2 + pairU0 C 2 + pairV0 C 2, pairG0 s C 2 + pairU0 C 2 + pairV0 C 2)
  | 8 => (pairL s C 2, pairL s C 2)

/-- The 45 upper-triangular pairs `(i, j)` with `i ≤ j` in `Fin 9`. -/
def upperPairs45 : Fin 45 → Fin 9 × Fin 9 :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),
    (1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
    (2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),
    (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),
    (4,4),(4,5),(4,6),(4,7),(4,8),
    (5,5),(5,6),(5,7),(5,8),
    (6,6),(6,7),(6,8),
    (7,7),(7,8),
    (8,8)]

/-- The 6 pairs `(i, j)` with `i ≤ j` and `3 ∣ i, 3 ∣ j`. -/
def uvPairs6 : Fin 6 → Fin 9 × Fin 9 :=
  ![(0,0),(0,3),(0,6),(3,3),(3,6),(6,6)]

/-- All 69 nonnegative quadratic forms of `a22886` `lem:forms` in exact order
(`12` cofactor forms + `6` pair forms + `45` products `a_i a_j` + `6` products `a_i b_j`). -/
def forms69 (s : T → ℝ) (C : Big) (m : Fin 69) : ℝ :=
  if h1 : m.val < 12 then
    cofactorForm s C (fun i => (radii12 ⟨m.val, h1⟩ i : ℝ))
  else if h2 : m.val < 18 then
    let q := m.val - 12
    let k : T := ⟨q / 2, by omega⟩
    if q % 2 = 0 then pairHForm s C k else pairMinor C k
  else if h3 : m.val < 63 then
    let p := upperPairs45 ⟨m.val - 18, by omega⟩
    (linPair s C p.1).1 * (linPair s C p.2).1
  else
    let p := uvPairs6 ⟨m.val - 63, by omega⟩
    (linPair s C p.1).1 * (linPair s C p.2).2

theorem forms69_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (hs : ∀ i : T, 0 ≤ s i) (hprod_le : ∀ k : T, s (pairI k) * s (pairJ k) ≤ 1)
    (m : Fin 69) : 0 ≤ forms69 s C m := by
  have hlin_nn (q : Fin 9) : 0 ≤ (linPair s C q).1 ∧ 0 ≤ (linPair s C q).2 := by
    fin_cases q
    · exact ⟨pairU0_nonneg hc 0, pairV0_nonneg hc 0⟩
    · exact ⟨pairGUV_nonneg hc hs 0 (hprod_le 0), pairGUV_nonneg hc hs 0 (hprod_le 0)⟩
    · exact ⟨pairL_nonneg hc hs 0, pairL_nonneg hc hs 0⟩
    · exact ⟨pairU0_nonneg hc 1, pairV0_nonneg hc 1⟩
    · exact ⟨pairGUV_nonneg hc hs 1 (hprod_le 1), pairGUV_nonneg hc hs 1 (hprod_le 1)⟩
    · exact ⟨pairL_nonneg hc hs 1, pairL_nonneg hc hs 1⟩
    · exact ⟨pairU0_nonneg hc 2, pairV0_nonneg hc 2⟩
    · exact ⟨pairGUV_nonneg hc hs 2 (hprod_le 2), pairGUV_nonneg hc hs 2 (hprod_le 2)⟩
    · exact ⟨pairL_nonneg hc hs 2, pairL_nonneg hc hs 2⟩
  unfold forms69
  by_cases h1 : m.val < 12
  · rw [dif_pos h1]; exact lem_forms_cofactor hc
  · rw [dif_neg h1]
    by_cases h2 : m.val < 18
    · rw [dif_pos h2]; dsimp only
      split_ifs
      · exact lem_forms_H_bound hc hs _
      · exact pairMinor_nonneg hc _
    · rw [dif_neg h2]
      by_cases h3 : m.val < 63
      · rw [dif_pos h3]; dsimp only
        exact mul_nonneg (hlin_nn _).1 (hlin_nn _).1
      · rw [dif_neg h3]; dsimp only
        exact mul_nonneg (hlin_nn _).1 (hlin_nn _).2

/-! ### Lemma `lem:admissible`: admissible lists and six convex weights -/

/-- A list `b = (b₁, …, b₈)` is admissible if `∑ k, g_k b_k ≤ λ₉` for every APPT spectrum
`lam` (where `lam` is descending: `lam 0 = λ₁ ≥ ... ≥ lam 8 = λ₉`). -/
def Admissible (b : Fin 8 → ℝ) : Prop :=
  ∀ lam : Spec, Feasible lam →
    ∑ k : Fin 8, (lam k.castSucc - lam k.succ) * b k ≤ lam 8

/-- Negative partial sums `b_k = -∑_{i ≤ k} p_i`. -/
def negPartialSums (p : Spec) : Fin 8 → ℝ :=
  fun k => -∑ i ∈ Finset.univ.filter (fun i : Fin 9 => i.val ≤ k.val), p i

/-- Summation by parts: `∑_{k < 8} (lam k - lam (k+1)) (-∑_{i ≤ k} p_i) ≤ lam 8`
is equivalent to `0 ≤ ∑_{i < 9} lam i * p_i` when `∑ p_i = 1`. -/
theorem sum_by_parts_admissible {lam p : Spec} (hp : ∑ i : Fin 9, p i = 1) :
    lam 8 - ∑ k : Fin 8, (lam k.castSucc - lam k.succ) * negPartialSums p k =
      ∑ i : Fin 9, lam i * p i := by
  simp only [negPartialSums, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  have expand :
      ∑ k : Fin 8, (lam k.castSucc - lam k.succ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin 9 => i.val ≤ k.val), p i =
      ∑ i : Fin 9, p i * (lam i - lam 8) := by
    simp only [Finset.mul_sum]
    calc
      ∑ k : Fin 8, ∑ i ∈ Finset.univ.filter (fun i : Fin 9 => i.val ≤ k.val),
          (lam k.castSucc - lam k.succ) * p i
        = ∑ k : Fin 8, ∑ i : Fin 9,
            if i.val ≤ k.val then (lam k.castSucc - lam k.succ) * p i else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
      _ = ∑ i : Fin 9, ∑ k : Fin 8,
            if i.val ≤ k.val then (lam k.castSucc - lam k.succ) * p i else 0 := Finset.sum_comm
      _ = ∑ i : Fin 9, p i * (lam i - lam 8) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_eight]
          fin_cases i <;> simp <;> ring
  rw [expand]
  calc
    lam 8 + ∑ i : Fin 9, p i * (lam i - lam 8)
      = lam 8 + (∑ i : Fin 9, lam i * p i - lam 8 * ∑ i : Fin 9, p i) := by
          congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i : Fin 9, lam i * p i := by rw [hp, mul_one]; ring

/-- The ascending pure partial-transpose spectrum `eq:pure` for `x₀ ≥ x₁ ≥ x₂ ≥ 0`. -/
def pureSpec (x : T → ℝ) : Spec :=
  ![-(x 0 * x 1), -(x 0 * x 2), -(x 1 * x 2),
    x 2 ^ 2, x 1 * x 2, min (x 0 * x 2) (x 1 ^ 2),
    max (x 0 * x 2) (x 1 ^ 2), x 0 * x 1, x 0 ^ 2]

private theorem sum_univ_nine {α : Type} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem pureSpec_sum (x : T → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    ∑ i : Fin 9, pureSpec x i = 1 := by
  rw [sum_univ_nine]
  have h0 : pureSpec x 0 = -(x 0 * x 1) := rfl
  have h1 : pureSpec x 1 = -(x 0 * x 2) := rfl
  have h2 : pureSpec x 2 = -(x 1 * x 2) := rfl
  have h3 : pureSpec x 3 = x 2 ^ 2 := rfl
  have h4 : pureSpec x 4 = x 1 * x 2 := rfl
  have h5 : pureSpec x 5 = min (x 0 * x 2) (x 1 ^ 2) := rfl
  have h6 : pureSpec x 6 = max (x 0 * x 2) (x 1 ^ 2) := rfl
  have h7 : pureSpec x 7 = x 0 * x 1 := rfl
  have h8 : pureSpec x 8 = x 0 ^ 2 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have hm := min_add_max (x 0 * x 2) (x 1 ^ 2)
  linarith

theorem pureSpec_monotone {x : T → ℝ} (hx2 : 0 ≤ x 2) (h12 : x 2 ≤ x 1) (h01 : x 1 ≤ x 0) :
    Monotone (pureSpec x) := by
  intro i j hij
  have hx1 : 0 ≤ x 1 := hx2.trans h12
  have hx0 : 0 ≤ x 0 := hx1.trans h01
  have h0 : pureSpec x 0 = -(x 0 * x 1) := rfl
  have h1 : pureSpec x 1 = -(x 0 * x 2) := rfl
  have h2 : pureSpec x 2 = -(x 1 * x 2) := rfl
  have h3 : pureSpec x 3 = x 2 ^ 2 := rfl
  have h4 : pureSpec x 4 = x 1 * x 2 := rfl
  have h5 : pureSpec x 5 = min (x 0 * x 2) (x 1 ^ 2) := rfl
  have h6 : pureSpec x 6 = max (x 0 * x 2) (x 1 ^ 2) := rfl
  have h7 : pureSpec x 7 = x 0 * x 1 := rfl
  have h8 : pureSpec x 8 = x 0 ^ 2 := rfl
  have hstep : ∀ (k : Fin 8), pureSpec x k.castSucc ≤ pureSpec x k.succ := fun k => by
    fin_cases k
    · change pureSpec x 0 ≤ pureSpec x 1; rw [h0, h1]; nlinarith
    · change pureSpec x 1 ≤ pureSpec x 2; rw [h1, h2]; nlinarith
    · change pureSpec x 2 ≤ pureSpec x 3; rw [h2, h3]; nlinarith
    · change pureSpec x 3 ≤ pureSpec x 4; rw [h3, h4]; nlinarith
    · change pureSpec x 4 ≤ pureSpec x 5; rw [h4, h5]; exact le_min (by nlinarith) (by nlinarith)
    · change pureSpec x 5 ≤ pureSpec x 6; rw [h5, h6]; exact min_le_max
    · change pureSpec x 6 ≤ pureSpec x 7; rw [h6, h7]; exact max_le (by nlinarith) (by nlinarith)
    · change pureSpec x 7 ≤ pureSpec x 8; rw [h7, h8]; nlinarith
  have hwalk : ∀ d : ℕ, ∀ (a : Fin 9), (hd : a.val + d < 9) →
      pureSpec x a ≤ pureSpec x ⟨a.val + d, hd⟩ := by
    intro d; induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih =>
      intro a hd
      refine (ih a (by omega)).trans ?_
      have hs := hstep ⟨a.val + d, by omega⟩
      exact hs
  have hval : i.val ≤ j.val := hij
  have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 9) = j := Fin.ext (by dsimp; omega)
  exact heq ▸ hwalk (j.val - i.val) i (by omega)

theorem feasible_pure_pairing_nonneg {lam : Spec} (hl : Feasible lam)
    {x : T → ℝ} (hx2 : 0 ≤ x 2) (h12 : x 2 ≤ x 1) (h01 : x 1 ≤ x 0) :
    0 ≤ ∑ i : Fin 9, lam i * pureSpec x i := by
  let v : T → ℝ := ![x 0, x 1, x 2]
  have hM7 : 0 ≤ v ⬝ᵥ (H lam 5 6 *ᵥ v) := by
    have := hl.2.2.1.dotProduct_mulVec_nonneg v; simpa using this
  have hM6 : 0 ≤ v ⬝ᵥ (H lam 6 5 *ᵥ v) := by
    have := hl.2.2.2.dotProduct_mulVec_nonneg v; simpa using this
  have hexp7 : v ⬝ᵥ (H lam 5 6 *ᵥ v) / 2 =
      lam 0 * (-(x 0 * x 1)) + lam 1 * (-(x 0 * x 2)) + lam 2 * (-(x 1 * x 2)) +
      lam 3 * (x 2 ^ 2) + lam 4 * (x 1 * x 2) + lam 5 * (x 0 * x 2) +
      lam 6 * (x 1 ^ 2) + lam 7 * (x 0 * x 1) + lam 8 * (x 0 ^ 2) := by
    simp [v, H, dotProduct, mulVec, Fin.sum_univ_three]; ring
  have hexp6 : v ⬝ᵥ (H lam 6 5 *ᵥ v) / 2 =
      lam 0 * (-(x 0 * x 1)) + lam 1 * (-(x 0 * x 2)) + lam 2 * (-(x 1 * x 2)) +
      lam 3 * (x 2 ^ 2) + lam 4 * (x 1 * x 2) + lam 5 * (x 1 ^ 2) +
      lam 6 * (x 0 * x 2) + lam 7 * (x 0 * x 1) + lam 8 * (x 0 ^ 2) := by
    simp [v, H, dotProduct, mulVec, Fin.sum_univ_three]; ring
  rw [sum_univ_nine]
  have hp0 : pureSpec x 0 = -(x 0 * x 1) := rfl
  have hp1 : pureSpec x 1 = -(x 0 * x 2) := rfl
  have hp2 : pureSpec x 2 = -(x 1 * x 2) := rfl
  have hp3 : pureSpec x 3 = x 2 ^ 2 := rfl
  have hp4 : pureSpec x 4 = x 1 * x 2 := rfl
  have hp5 : pureSpec x 5 = min (x 0 * x 2) (x 1 ^ 2) := rfl
  have hp6 : pureSpec x 6 = max (x 0 * x 2) (x 1 ^ 2) := rfl
  have hp7 : pureSpec x 7 = x 0 * x 1 := rfl
  have hp8 : pureSpec x 8 = x 0 ^ 2 := rfl
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  by_cases hcmp : x 0 * x 2 ≤ x 1 ^ 2
  · rw [min_eq_left hcmp, max_eq_right hcmp]; linarith
  · push Not at hcmp
    rw [min_eq_right hcmp.le, max_eq_left hcmp.le]; linarith

/-- Elementary finite rearrangement inequality: if `f` is antitone and `g` is monotone on `Fin n`,
then `∑ i, f i * g i ≤ ∑ i, f i * g (σ i)` for every permutation `σ`. -/
private theorem antitone_monotone_rearrangement {n : ℕ} {f g : Fin n → ℝ}
    (hf : Antitone f) (hg : Monotone g) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, f i * g i ≤ ∑ i : Fin n, f i * g (σ i) := by
  let invSet (τ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ τ p.2 < τ p.1
  have hmain : ∀ m : ℕ, ∀ τ : Equiv.Perm (Fin n), (invSet τ).card ≤ m →
      ∑ i : Fin n, f i * g i ≤ ∑ i : Fin n, f i * g (τ i) := by
    intro m; induction m with
    | zero =>
      intro τ hm
      have hmono : StrictMono τ := by
        intro a b hab
        rcases lt_or_gt_of_ne (τ.injective.ne hab.ne) with h | h
        · exact h
        · exfalso
          have hmem : (a, b) ∈ invSet τ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, h⟩
          have := Finset.card_pos.mpr ⟨(a, b), hmem⟩
          omega
      have hid : ∀ i : Fin n, τ i = i := fun i => by
        have h1 : ∀ k : ℕ, (hk : k < n) → k ≤ (τ ⟨k, hk⟩).val := by
          intro k; induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have := hmono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by simp)
            have := ih (by omega); omega
        have h2 : ∀ k : ℕ, (hk : k < n) → (τ ⟨k, hk⟩).val ≤ k := by
          intro k
          suffices hrev : ∀ d : ℕ, (hd : d < n) → (τ ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d by
            intro hk; simpa [Nat.sub_sub_self (by omega : k ≤ n - 1)] using hrev (n - 1 - k) (by omega)
          intro d; induction d with
          | zero => intro hd; omega
          | succ d ih =>
            intro hd
            have := hmono (show (⟨n - 1 - (d + 1), by omega⟩ : Fin n) < ⟨n - 1 - d, by omega⟩ by
              simp only [Fin.lt_def]; omega)
            have := ih (by omega); omega
        exact Fin.ext (le_antisymm (h2 i.val i.isLt) (h1 i.val i.isLt))
      simp [hid]
    | succ m ih =>
      intro τ hm
      by_cases h0 : (invSet τ).card = 0
      · exact ih τ (by omega)
      · have hex_adj : ∃ a : Fin n, ∃ h : a.val + 1 < n, τ ⟨a.val + 1, h⟩ < τ a := by
          by_contra hno; push Not at hno
          have hmono : ∀ a b : Fin n, a < b → τ a ≤ τ b := fun a b hab => by
            have hwalk : ∀ d : ℕ, ∀ x : Fin n, (hx : x.val + d < n) →
                τ x ≤ τ ⟨x.val + d, hx⟩ := by
              intro d; induction d with
              | zero => intro x _; exact le_rfl
              | succ d ihd =>
                intro x hx
                refine (ihd x (by omega)).trans ?_
                exact hno ⟨x.val + d, by omega⟩ (by omega)
            have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
            exact heq ▸ hwalk (b.val - a.val) a (by omega)
          obtain ⟨⟨a, b⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          obtain ⟨_, hab, hba⟩ := Finset.mem_filter.mp hmem
          exact not_le_of_gt hba (hmono a b hab)
        obtain ⟨a, ha1, hinv⟩ := hex_adj
        let b : Fin n := ⟨a.val + 1, ha1⟩
        have hab_lt : a < b := Fin.lt_iff_val_lt_val.mpr (by dsimp [b]; omega)
        have hab_ne : a ≠ b := hab_lt.ne
        let sw : Equiv.Perm (Fin n) := Equiv.swap a b
        let τ' : Equiv.Perm (Fin n) := τ * sw
        have hswap_step : ∑ i : Fin n, f i * g (τ' i) ≤ ∑ i : Fin n, f i * g (τ i) := by
          have hτ'a : τ' a = τ b := by simp [τ', sw, Equiv.Perm.mul_apply]
          have hτ'b : τ' b = τ a := by simp [τ', sw, Equiv.Perm.mul_apply]
          have hτ'o (i : Fin n) (hia : i ≠ a) (hib : i ≠ b) : τ' i = τ i := by
            simp [τ', sw, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
          have hdiff : ∑ i : Fin n, f i * g (τ i) - ∑ i : Fin n, f i * g (τ' i) =
              (f a - f b) * (g (τ a) - g (τ b)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩)]
            have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, (f i * g (τ i) - f i * g (τ' i)) = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hib := (Finset.mem_erase.mp hi).1
                have hia := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                rw [hτ'o i hia hib, sub_self]
            rw [hrest, add_zero, hτ'a, hτ'b]; ring
          have hfa : f b ≤ f a := hf hab_lt.le
          have hga : g (τ b) ≤ g (τ a) := hg hinv.le
          nlinarith
        have hdrop : (invSet τ').card < (invSet τ).card := by
          have hmem_ab : (a, b) ∈ invSet τ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_lt, hinv⟩
          have hcard_le : (invSet τ').card ≤ ((invSet τ).erase (a, b)).card := by
            refine Finset.card_le_card_of_injOn (fun p => (sw p.1, sw p.2)) ?_ ?_
            · rintro ⟨x, y⟩ hxy
              obtain ⟨_, hlt, hval⟩ := Finset.mem_filter.mp hxy
              have hτeq : τ (sw y) = τ' y ∧ τ (sw x) = τ' x := ⟨rfl, rfl⟩
              have hne_ab : (sw x, sw y) ≠ (a, b) := by
                intro he
                have hx' : x = b := by
                  have := congrArg sw (congrArg Prod.fst he)
                  simpa [sw] using this
                have hy' : y = a := by
                  have := congrArg sw (congrArg Prod.snd he)
                  simpa [sw] using this
                subst hx'; subst hy'
                exact not_lt_of_gt hab_lt hlt
              have hsw_lt : sw x < sw y := by
                by_cases hxa : x = a
                · have hyb : y ≠ b := by
                    intro hyb; subst hxa; subst hyb
                    simp only [τ', sw, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                      Equiv.swap_apply_right] at hval
                    exact not_lt_of_gt hinv hval
                  have hya : y ≠ a := by rw [← hxa]; exact hlt.ne'
                  have hax_lt : a.val < y.val := by rw [← hxa]; exact hlt
                  rw [hxa, show sw a = b from Equiv.swap_apply_left a b,
                    Equiv.swap_apply_of_ne_of_ne hya hyb]
                  exact Fin.lt_def.mpr (by
                    have : y.val ≠ a.val + 1 := fun hv => hyb (Fin.ext hv)
                    dsimp [b]; omega)
                · by_cases hxb : x = b
                  · have hya : y ≠ a := fun hy => by
                      rw [hxb, hy] at hlt; exact not_lt_of_gt hab_lt hlt
                    have hyb : y ≠ b := by rw [← hxb]; exact hlt.ne'
                    rw [hxb, show sw b = a from Equiv.swap_apply_right a b,
                      Equiv.swap_apply_of_ne_of_ne hya hyb]
                    exact hab_lt.trans (hxb ▸ hlt)
                  · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
                    by_cases hya : y = a
                    · rw [hya, show sw a = b from Equiv.swap_apply_left a b]
                      exact (hya ▸ hlt).trans hab_lt
                    · by_cases hyb : y = b
                      · rw [hyb, show sw b = a from Equiv.swap_apply_right a b]
                        exact Fin.lt_def.mpr (by
                          have h1 : x.val < a.val + 1 := Fin.lt_def.mp (by simpa [hyb, b] using hlt)
                          have h2 : x.val ≠ a.val := fun hv => hxa (Fin.ext hv)
                          omega)
                      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hlt
              exact Finset.mem_erase.mpr ⟨hne_ab,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw_lt, by simpa [τ', sw] using hval⟩⟩
            · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ he
              have h1 := congrArg sw (congrArg Prod.fst he)
              have h2 := congrArg sw (congrArg Prod.snd he)
              exact Prod.ext (by simpa [sw] using h1) (by simpa [sw] using h2)
          have hlt := Finset.card_erase_lt_of_mem hmem_ab
          omega
        exact (ih τ' (by omega)).trans hswap_step
  exact hmain (invSet σ).card σ le_rfl

/-- `lem:admissible`, first assertion: negative partial sums of any permutation of `eq:pure`
for a unit triple (`x₀ ≥ x₁ ≥ x₂ ≥ 0`) are admissible. -/
theorem lem_admissible_pure {x : T → ℝ} (hx2 : 0 ≤ x 2) (h12 : x 2 ≤ x 1) (h01 : x 1 ≤ x 0)
    (hunit : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (σ : Equiv.Perm (Fin 9)) :
    Admissible (negPartialSums (pureSpec x ∘ σ)) := by
  intro lam hl
  have hsum : ∑ i : Fin 9, (pureSpec x ∘ σ) i = 1 := by
    simpa [Function.comp] using (Equiv.sum_comp σ (pureSpec x)).trans (pureSpec_sum x hunit)
  have hsbp := sum_by_parts_admissible (lam := lam) hsum
  have hmin : ∑ i : Fin 9, lam i * pureSpec x i ≤ ∑ i : Fin 9, lam i * pureSpec x (σ i) :=
    antitone_monotone_rearrangement hl.1 (pureSpec_monotone hx2 h12 h01) σ
  have hnn := feasible_pure_pairing_nonneg hl hx2 h12 h01
  dsimp only [Function.comp_apply] at hsbp
  linarith [hsbp, hmin, hnn]

/-- The fixed triple proportional to `(50, 47, 16)` used in the `six` table (`main.tex:1194`). -/
def fixedSixTriple : T → ℝ :=
  fun i => (![50, 47, 16] i : ℝ) / Real.sqrt (50 ^ 2 + 47 ^ 2 + 16 ^ 2)

theorem fixedSix_admissible (σ : Equiv.Perm (Fin 9)) :
    Admissible (negPartialSums (pureSpec fixedSixTriple ∘ σ)) := by
  have hd : 0 < Real.sqrt (50 ^ 2 + 47 ^ 2 + 16 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  refine lem_admissible_pure ?_ ?_ ?_ ?_ σ
  · simp [fixedSixTriple]; positivity
  · simp [fixedSixTriple]; exact div_le_div_of_nonneg_right (by norm_num) hd.le
  · simp [fixedSixTriple]; exact div_le_div_of_nonneg_right (by norm_num) hd.le
  · simp only [fixedSixTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50 ^ 2 + 47 ^ 2 + 16 ^ 2)]
    norm_num

/-- Direct proof of signed pure pairing nonnegativity via `H lam 5 6` / `H lam 6 5`:
for any real vector `u` (arbitrary signs and order), pairing `lam` with
`(-u0 u1, -u0 u2, -u1 u2, u2², u1 u2, u0 u2, u1², u0 u1, u0²)` is nonnegative. -/
theorem signed_pure_pairing_nonneg {lam : Spec} (hl : Feasible lam) (u : T → ℝ) :
    0 ≤ lam 0 * (-(u 0 * u 1)) + lam 1 * (-(u 0 * u 2)) + lam 2 * (-(u 1 * u 2)) +
      lam 3 * (u 2 ^ 2) + lam 4 * (u 1 * u 2) + lam 5 * (u 0 * u 2) +
      lam 6 * (u 1 ^ 2) + lam 7 * (u 0 * u 1) + lam 8 * (u 0 ^ 2) := by
  -- Step 1: Replacing each pair `(-t, +t)` at positions `i ≤ j` with `(-|t|, +|t|)` only decreases `lam i * (-t) + lam j * t`.
  have hflip {i j : Fin 9} (hij : i ≤ j) (t : ℝ) :
      lam i * (-|t|) + lam j * |t| ≤ lam i * (-t) + lam j * t := by
    have hlam : lam j ≤ lam i := hl.1 hij
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
    · push Not at ht; rw [abs_of_neg ht]; nlinarith
  have h1 := hflip (show (0 : Fin 9) ≤ 7 by decide) (u 0 * u 1)
  have h2 := hflip (show (1 : Fin 9) ≤ 5 by decide) (u 0 * u 2)
  have h3 := hflip (show (2 : Fin 9) ≤ 4 by decide) (u 1 * u 2)
  -- Step 2: Now all coordinates are nonnegative: `a = |u 0|, b = |u 1|, c = |u 2|`!
  set a := |u 0|; set b := |u 1|; set c := |u 2|
  have ha : 0 ≤ a := abs_nonneg _; have hb : 0 ≤ b := abs_nonneg _; have hc : 0 ≤ c := abs_nonneg _
  have hab : |u 0 * u 1| = a * b := abs_mul _ _
  have hac : |u 0 * u 2| = a * c := abs_mul _ _
  have hbc : |u 1 * u 2| = b * c := abs_mul _ _
  have hsq0 : u 0 ^ 2 = a ^ 2 := (sq_abs _).symm
  have hsq1 : u 1 ^ 2 = b ^ 2 := (sq_abs _).symm
  have hsq2 : u 2 ^ 2 = c ^ 2 := (sq_abs _).symm
  -- Step 3: Sort `(a, b, c)` into `x₀ ≥ x₁ ≥ x₂ ≥ 0` using `hswap` on adjacent indices!
  have hpos_sorted (p0 p1 p2 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
      (hord : p2 ≤ p1 ∧ p1 ≤ p0) :
      0 ≤ lam 0 * (-(p0 * p1)) + lam 1 * (-(p0 * p2)) + lam 2 * (-(p1 * p2)) +
        lam 3 * p2 ^ 2 + lam 4 * (p1 * p2) + lam 5 * (p0 * p2) +
        lam 6 * p1 ^ 2 + lam 7 * (p0 * p1) + lam 8 * p0 ^ 2 := by
    have hnn := feasible_pure_pairing_nonneg hl (x := ![p0, p1, p2]) hp2 hord.1 hord.2
    rw [sum_univ_nine] at hnn
    have h0 : pureSpec ![p0, p1, p2] 0 = -(p0 * p1) := rfl
    have h1 : pureSpec ![p0, p1, p2] 1 = -(p0 * p2) := rfl
    have h2 : pureSpec ![p0, p1, p2] 2 = -(p1 * p2) := rfl
    have h3 : pureSpec ![p0, p1, p2] 3 = p2 ^ 2 := rfl
    have h4 : pureSpec ![p0, p1, p2] 4 = p1 * p2 := rfl
    have h5 : pureSpec ![p0, p1, p2] 5 = min (p0 * p2) (p1 ^ 2) := rfl
    have h6 : pureSpec ![p0, p1, p2] 6 = max (p0 * p2) (p1 ^ 2) := rfl
    have h7 : pureSpec ![p0, p1, p2] 7 = p0 * p1 := rfl
    have h8 : pureSpec ![p0, p1, p2] 8 = p0 ^ 2 := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8] at hnn
    have h56 : lam 6 ≤ lam 5 := hl.1 (by decide)
    by_cases hcmp : p0 * p2 ≤ p1 ^ 2
    · rw [min_eq_left hcmp, max_eq_right hcmp] at hnn; linarith
    · push Not at hcmp; rw [min_eq_right hcmp.le, max_eq_left hcmp.le] at hnn; nlinarith
  -- Compare any permutation of `(a, b, c)` against the descending order by `Antitone lam`.
  have hsort_ineq :
      ∃ x0 x1 x2 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ x2 ≤ x1 ∧ x1 ≤ x0 ∧
      lam 0 * (-(x0 * x1)) + lam 1 * (-(x0 * x2)) + lam 2 * (-(x1 * x2)) +
        lam 3 * x2 ^ 2 + lam 4 * (x1 * x2) + lam 5 * (x0 * x2) +
        lam 6 * x1 ^ 2 + lam 7 * (x0 * x1) + lam 8 * x0 ^ 2 ≤
      lam 0 * (-(a * b)) + lam 1 * (-(a * c)) + lam 2 * (-(b * c)) +
        lam 3 * c ^ 2 + lam 4 * (b * c) + lam 5 * (a * c) +
        lam 6 * b ^ 2 + lam 7 * (a * b) + lam 8 * a ^ 2 := by
    have hl01 : lam 1 ≤ lam 0 := hl.1 (by decide)
    have hl12 : lam 2 ≤ lam 1 := hl.1 (by decide)
    have hl36 : lam 6 ≤ lam 3 := hl.1 (by decide)
    have hl45 : lam 5 ≤ lam 4 := hl.1 (by decide)
    have hl57 : lam 7 ≤ lam 5 := hl.1 (by decide)
    have hl68 : lam 8 ≤ lam 6 := hl.1 (by decide)
    -- Step A: swap `(b, c)` if `b < c` (only indices `(1,2), (3,6), (4,5)` swap!)
    have hbc_step : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
        lam 0 * (-(x * max y z)) + lam 1 * (-(x * min y z)) + lam 2 * (-(max y z * min y z)) +
          lam 3 * (min y z) ^ 2 + lam 4 * (max y z * min y z) + lam 5 * (x * min y z) +
          lam 6 * (max y z) ^ 2 + lam 7 * (x * max y z) + lam 8 * x ^ 2 ≤
        lam 0 * (-(x * y)) + lam 1 * (-(x * z)) + lam 2 * (-(y * z)) +
          lam 3 * z ^ 2 + lam 4 * (y * z) + lam 5 * (x * z) +
          lam 6 * y ^ 2 + lam 7 * (x * y) + lam 8 * x ^ 2 := by
      intro x y z hx hy hz
      by_cases hyz : z ≤ y
      · rw [max_eq_left hyz, min_eq_right hyz]
      · push Not at hyz
        rw [max_eq_right hyz.le, min_eq_left hyz.le]
        have hl01' : lam 1 ≤ lam 0 := hl.1 (by decide)
        have hl36' : lam 6 ≤ lam 3 := hl.1 (by decide)
        have hl57' : lam 7 ≤ lam 5 := hl.1 (by decide)
        have hdiff_nn : 0 ≤ ((lam 0 - lam 1) + (lam 5 - lam 7)) * (x * (z - y)) +
            (lam 3 - lam 6) * ((y + z) * (z - y)) :=
          add_nonneg
            (mul_nonneg (add_nonneg (sub_nonneg.mpr hl01') (sub_nonneg.mpr hl57'))
              (mul_nonneg hx (sub_nonneg.mpr hyz.le)))
            (mul_nonneg (sub_nonneg.mpr hl36')
              (mul_nonneg (add_nonneg hy hz) (sub_nonneg.mpr hyz.le)))
        linarith
    -- Step B: swap `(a, b)` if `a < b` (only indices `(1,2), (4,5), (6,8)` swap!)
    have hab_step : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
        lam 0 * (-(max x y * min x y)) + lam 1 * (-(max x y * z)) + lam 2 * (-(min x y * z)) +
          lam 3 * z ^ 2 + lam 4 * (min x y * z) + lam 5 * (max x y * z) +
          lam 6 * (min x y) ^ 2 + lam 7 * (max x y * min x y) + lam 8 * (max x y) ^ 2 ≤
        lam 0 * (-(x * y)) + lam 1 * (-(x * z)) + lam 2 * (-(y * z)) +
          lam 3 * z ^ 2 + lam 4 * (y * z) + lam 5 * (x * z) +
          lam 6 * y ^ 2 + lam 7 * (x * y) + lam 8 * x ^ 2 := by
      intro x y z hx hy hz
      by_cases hxy : y ≤ x
      · rw [max_eq_left hxy, min_eq_right hxy]
      · push Not at hxy
        rw [max_eq_right hxy.le, min_eq_left hxy.le]
        have hdiff_nn : 0 ≤ ((lam 1 - lam 2) + (lam 4 - lam 5)) * (z * (y - x)) +
            (lam 6 - lam 8) * ((x + y) * (y - x)) :=
          add_nonneg
            (mul_nonneg (add_nonneg (sub_nonneg.mpr hl12) (sub_nonneg.mpr hl45))
              (mul_nonneg hz (sub_nonneg.mpr hxy.le)))
            (mul_nonneg (sub_nonneg.mpr hl68)
              (mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr hxy.le)))
        linarith
    -- Bubble-sort 3 elements explicitly using `max`/`min`
    let b1 := max b c; let c1 := min b c
    let a2 := max a b1; let b2 := min a b1
    let b3 := max b2 c1; let c3 := min b2 c1
    have hS1 := hbc_step a b c ha hb hc
    have hS2 := hab_step a b1 c1 ha (le_max_of_le_left hb) (le_min hb hc)
    have hS3 := hbc_step a2 b2 c1 (le_max_of_le_left ha) (le_min ha (le_max_of_le_left hb)) (le_min hb hc)
    refine ⟨a2, b3, c3, le_max_of_le_left ha, le_max_of_le_left (le_min ha (le_max_of_le_left hb)),
      le_min (le_min ha (le_max_of_le_left hb)) (le_min hb hc), min_le_max, ?_, le_trans hS3 (le_trans hS2 hS1)⟩
    exact max_le (min_le_right a b1 |>.trans (le_max_right a b1))
      ((min_le_max (a := b) (b := c)).trans (le_max_right a b1))
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, h21, h10, hle⟩ := hsort_ineq
  have hnn := hpos_sorted x0 x1 x2 hx0 hx1 hx2 ⟨h21, h10⟩
  rw [hab] at h1; rw [hac] at h2; rw [hbc] at h3
  rw [hsq0, hsq1, hsq2]
  linarith

/-- `lem:admissible`, second assertion: list `(x, x+y, x+y+z, x+y+z-c, x+y-c, x-c, x-b-c, a-1)`
is admissible for every real symmetric PSD trace-1 matrix `[[a,x,y],[x,b,z],[y,z,c]]`. -/
theorem lem_admissible_real_psd {A : Matrix T T ℝ}
    (hA : A.PosSemidef) (htr : A.trace = 1) :
    let a := A 0 0; let b := A 1 1; let c := A 2 2
    let x := A 0 1; let y := A 0 2; let z := A 1 2
    Admissible ![x, x + y, x + y + z, x + y + z - c,
                 x + y - c, x - c, x - b - c, a - 1] := by
  dsimp only
  let a := A 0 0; let b := A 1 1; let c := A 2 2
  let x := A 0 1; let y := A 0 2; let z := A 1 2
  intro lam hl
  let U : Matrix T T ℝ := hA.1.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := hA.1.eigenvectorUnitary.property.1
  have hU2 : U * Uᴴ = 1 := hA.1.eigenvectorUnitary.property.2
  let d : T → ℝ := hA.1.eigenvalues
  have hA_eq : A = U * diagonal d * Uᴴ := by
    have hraw := hA.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal d * Uᴴ := by rw [hraw]; rfl
  have hA_entry (p q : T) : A p q = ∑ r : T, d r * (U p r * U q r) := by
    rw [hA_eq]
    simp [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hd_nn (r : T) : 0 ≤ d r := by
    have := hA.dotProduct_mulVec_nonneg (U.col r)
    have heq : U.col r ⬝ᵥ (A *ᵥ U.col r) = d r := by
      have hraw := hA.1.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
      have h := congrArg (fun M : Matrix T T ℝ => M r r) hraw
      simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at h
      change (Uᴴ * A * U) r r = d r at h
      rw [← h]
      simp [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, col_apply,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simpa [heq] using this
  have hsum_d : ∑ r : T, d r = 1 := by
    have hraw := hA.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    have h := congrArg Matrix.trace hraw
    rw [trace_mul_cycle, hU2, Matrix.one_mul, htr, Matrix.trace_diagonal] at h
    exact h.symm
  have hcol_sum : ∑ r : T, d r * (U 0 r ^ 2 + U 1 r ^ 2 + U 2 r ^ 2) = 1 := by
    have h := htr
    simp only [Matrix.trace, diag_apply, Fin.sum_univ_three] at h
    rw [← h, hA_entry 0 0, hA_entry 1 1, hA_entry 2 2]
    simp only [← Finset.sum_add_distrib, sq]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrank1 (r : T) :
      0 ≤ lam 0 * (-(U 0 r * U 1 r)) + lam 1 * (-(U 0 r * U 2 r)) + lam 2 * (-(U 1 r * U 2 r)) +
        lam 3 * (U 2 r ^ 2) + lam 4 * (U 1 r * U 2 r) + lam 5 * (U 0 r * U 2 r) +
        lam 6 * (U 1 r ^ 2) + lam 7 * (U 0 r * U 1 r) + lam 8 * (U 0 r ^ 2) :=
    signed_pure_pairing_nonneg hl (U.col r)
  have htot := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => mul_nonneg (hd_nn r) (hrank1 r)
  have hexp : ∑ r : T, d r *
      (lam 0 * (-(U 0 r * U 1 r)) + lam 1 * (-(U 0 r * U 2 r)) + lam 2 * (-(U 1 r * U 2 r)) +
       lam 3 * (U 2 r ^ 2) + lam 4 * (U 1 r * U 2 r) + lam 5 * (U 0 r * U 2 r) +
       lam 6 * (U 1 r ^ 2) + lam 7 * (U 0 r * U 1 r) + lam 8 * (U 0 r ^ 2)) =
      lam 8 - ∑ k : Fin 8, (lam k.castSucc - lam k.succ) *
        (![x, x + y, x + y + z, x + y + z - c,
           x + y - c, x - c, x - b - c, a - 1] k) := by
    have htr_eq : a + b + c = 1 := by
      simpa [a, b, c, Matrix.trace, diag_apply, Fin.sum_univ_three] using htr
    have hsum8 : ∑ k : Fin 8, (lam k.castSucc - lam k.succ) *
        (![x, x + y, x + y + z, x + y + z - c,
           x + y - c, x - c, x - b - c, a - 1] k) =
      (lam 0 - lam 1) * x + (lam 1 - lam 2) * (x + y) +
      (lam 2 - lam 3) * (x + y + z) + (lam 3 - lam 4) * (x + y + z - c) +
      (lam 4 - lam 5) * (x + y - c) + (lam 5 - lam 6) * (x - c) +
      (lam 6 - lam 7) * (x - b - c) + (lam 7 - lam 8) * (a - 1) := by
      rw [Fin.sum_univ_eight]; rfl
    rw [hsum8]
    dsimp only [a, b, c, x, y, z]
    rw [hA_entry 0 0, hA_entry 1 1, hA_entry 2 2, hA_entry 0 1, hA_entry 0 2, hA_entry 1 2]
    have htr_exp : (∑ r : T, d r * (U 0 r * U 0 r)) + (∑ r : T, d r * (U 1 r * U 1 r)) +
        (∑ r : T, d r * (U 2 r * U 2 r)) = 1 := by
      rw [← hA_entry 0 0, ← hA_entry 1 1, ← hA_entry 2 2]; exact htr_eq
    simp only [Fin.sum_univ_three, sq] at htr_exp ⊢
    linear_combination lam 7 * htr_exp
  linarith

/-- The six convex weights `ℓ₁(k) = (1 - s_i s_j / d_s)(U₀ + V₀)` and `ℓ₂(k) = L / d_s`. -/
def weight1 (s : T → ℝ) (C : Big) (k : T) : ℝ :=
  (1 - s (pairI k) * s (pairJ k) / schmidtNormSq s) * (pairU0 C k + pairV0 C k)

def weight2 (s : T → ℝ) (C : Big) (k : T) : ℝ :=
  pairL s C k / schmidtNormSq s

theorem weights_nonneg {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (hs : ∀ i : T, 0 ≤ s i) (hd : 0 < schmidtNormSq s) (k : T) :
    0 ≤ weight1 s C k ∧ 0 ≤ weight2 s C k := by
  have hle : s (pairI k) * s (pairJ k) ≤ schmidtNormSq s := by
    have hi := pairI k; have hj := pairJ k
    have hne : pairI k ≠ pairJ k := (pair_distinct k).1
    have hsum : s (pairI k) ^ 2 + s (pairJ k) ^ 2 ≤ schmidtNormSq s := by
      unfold schmidtNormSq
      have := Finset.sum_le_sum_of_subset_of_nonneg (s := {pairI k, pairJ k}) (t := Finset.univ)
        (f := fun i => s i ^ 2) (by intro x _; exact Finset.mem_univ x) (fun x _ _ => sq_nonneg _)
      rwa [Finset.sum_pair hne] at this
    nlinarith [sq_nonneg (s (pairI k) - s (pairJ k))]
  exact ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hle))
    (add_nonneg (pairU0_nonneg hc k) (pairV0_nonneg hc k)),
    div_nonneg (pairL_nonneg hc hs k) hd.le⟩

theorem weights_sum_eq_trace {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (hd : 0 < schmidtNormSq s) :
    (∑ k : T, (weight1 s C k + weight2 s C k)) = C.trace.re := by
  have hpair (k : T) : weight1 s C k + weight2 s C k =
      pairU0 C k + pairV0 C k + pairG0 s C k / schmidtNormSq s := by
    unfold weight1 weight2 pairL
    field_simp [hd.ne']; ring
  simp_rw [hpair, Finset.sum_add_distrib, ← Finset.sum_div]
  -- Off-diagonal sum `∑ k, (U₀ + V₀)` gives all 6 off-diagonal diagonal entries of `C`.
  have hoff : ∑ k : T, (pairU0 C k + pairV0 C k) =
      (C (0, 1) (0, 1)).re + (C (0, 2) (0, 2)).re + (C (1, 0) (1, 0)).re +
      (C (1, 2) (1, 2)).re + (C (2, 0) (2, 0)).re + (C (2, 1) (2, 1)).re := by
    rw [Fin.sum_univ_three]
    simp [pairU0, pairV0, pairI, pairJ]; ring
  -- Diagonal sum `∑ k, G₀(k) = d_s * ∑ i, C_{ii, ii}` because `∑_k d_k d_k† = d_s I - ζ ζ†` and `C ζ = 0`!
  have hdiag : ∑ k : T, pairG0 s C k =
      schmidtNormSq s * ((C (0, 0) (0, 0)).re + (C (1, 1) (1, 1)).re + (C (2, 2) (2, 2)).re) := by
    have hcz : star (schmidtVec s) ⬝ᵥ (C *ᵥ schmidtVec s) = 0 := by rw [hc.2.1, dotProduct_zero]
    have hexp : ∑ k : T, star (pairD s k) ⬝ᵥ (C *ᵥ pairD s k) +
        star (schmidtVec s) ⬝ᵥ (C *ᵥ schmidtVec s) =
        ((schmidtNormSq s : ℝ) : ℂ) * (C (0, 0) (0, 0) + C (1, 1) (1, 1) + C (2, 2) (2, 2)) := by
      have hd_eval (k : T) : star (pairD s k) ⬝ᵥ (C *ᵥ pairD s k) =
          (s (pairJ k) : ℂ) ^ 2 * C (pairI k, pairI k) (pairI k, pairI k) -
          (s (pairI k) : ℂ) * (s (pairJ k) : ℂ) *
            (C (pairI k, pairI k) (pairJ k, pairJ k) + C (pairJ k, pairJ k) (pairI k, pairI k)) +
          (s (pairI k) : ℂ) ^ 2 * C (pairJ k, pairJ k) (pairJ k, pairJ k) := by
        fin_cases k <;> simp [pairD, eij, dotProduct, mulVec, Fintype.sum_prod_type,
          Fin.sum_univ_three, pairI, pairJ] <;> ring
      have hzeta_eval : star (schmidtVec s) ⬝ᵥ (C *ᵥ schmidtVec s) =
          ∑ a : T, ∑ b : T, (s a : ℂ) * (s b : ℂ) * C (a, a) (b, b) := by
        simp [schmidtVec, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum,
          mul_assoc, apply_ite]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [Fin.sum_univ_three, hd_eval 0, hd_eval 1, hd_eval 2, hzeta_eval]
      simp only [Fin.sum_univ_three, pairI, pairJ, schmidtNormSq]
      push_cast; ring
    rw [hcz, add_zero] at hexp
    have hre := congrArg Complex.re hexp
    simp only [Complex.re_sum, Complex.add_re, Complex.re_ofReal_mul] at hre
    simpa [pairG0] using hre
  rw [← Finset.sum_add_distrib, hoff, hdiag, mul_div_cancel_left₀ _ hd.ne']
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Complex.add_re]
  ring

/-- `lem:admissible`, final assertion: the six weights form a nonnegative combination summing to
`tr C`, so applied to any six admissible lists `b₁, …, b₆` they satisfy
`∑ g_k (∑_m w_m b_{m,k}) ≤ tr C * λ₉`. -/
theorem lem_admissible_weights {s : T → ℝ} {C : Big} (hc : ConditionalAt s C)
    (hs : ∀ i : T, 0 ≤ s i) (hd : 0 < schmidtNormSq s)
    (b : Fin 6 → Fin 8 → ℝ) (hb : ∀ m : Fin 6, Admissible (b m))
    {lam : Spec} (hl : Feasible lam) :
    let w : Fin 6 → ℝ := ![weight1 s C 0, weight2 s C 0,
                            weight1 s C 1, weight2 s C 1,
                            weight1 s C 2, weight2 s C 2]
    (∀ m : Fin 6, 0 ≤ w m) ∧ (∑ m : Fin 6, w m) = C.trace.re ∧
    ∑ m : Fin 6, w m * ∑ k : Fin 8, (lam k.castSucc - lam k.succ) * b m k ≤
      C.trace.re * lam 8 := by
  dsimp only
  let w : Fin 6 → ℝ := ![weight1 s C 0, weight2 s C 0,
                          weight1 s C 1, weight2 s C 1,
                          weight1 s C 2, weight2 s C 2]
  have hw_nn : ∀ m : Fin 6, 0 ≤ w m := by
    intro m; fin_cases m
    · exact (weights_nonneg hc hs hd 0).1
    · exact (weights_nonneg hc hs hd 0).2
    · exact (weights_nonneg hc hs hd 1).1
    · exact (weights_nonneg hc hs hd 1).2
    · exact (weights_nonneg hc hs hd 2).1
    · exact (weights_nonneg hc hs hd 2).2
  have hw_sum : ∑ m : Fin 6, w m = C.trace.re := by
    have h := weights_sum_eq_trace hc hd
    rw [Fin.sum_univ_three] at h
    rw [show (∑ m : Fin 6, w m) =
      weight1 s C 0 + weight2 s C 0 + (weight1 s C 1 + weight2 s C 1) +
        (weight1 s C 2 + weight2 s C 2) by simp [w, Fin.sum_univ_six]; ring]
    exact h
  refine ⟨hw_nn, hw_sum, ?_⟩
  calc
    ∑ m : Fin 6, w m * ∑ k : Fin 8, (lam k.castSucc - lam k.succ) * b m k
      ≤ ∑ m : Fin 6, w m * lam 8 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hb m lam hl) (hw_nn m)
    _ = C.trace.re * lam 8 := by rw [← Finset.sum_mul, hw_sum]

#print axioms lem_forms_cofactor
#print axioms lem_forms_cofactor_expansion
#print axioms lem_forms_H_bound
#print axioms forms69_nonneg
#print axioms lem_admissible_pure
#print axioms fixedSix_admissible
#print axioms lem_admissible_real_psd
#print axioms lem_admissible_weights
end Qutrit.Six
