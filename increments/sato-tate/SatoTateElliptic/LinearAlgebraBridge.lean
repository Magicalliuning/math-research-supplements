/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Instances.Matrix

/-!
# Linear Algebra Bridges for Elliptic Sato–Tate

Pure-Mathlib finite-dimensional linear algebra and algebraic-group bridges used by
`CMExclusion.lean` and `NonCMBridge.lean`:

1. `isMaxCompact_SU2_of_pred`: `SU(2)` is a maximal compact subgroup of `SL(2, ℂ)` via
   explicit `2 × 2` Hermitian diagonalization and compactness bounds on diagonal powers.
2. `overQ_eq_top_of_congruence_lattice`: a subgroup `M ≤ GL(2, ℂ)` cut out by rational
   polynomial equations that contains the congruence lattice `I + ℓ · M₂(ℤ)` (`ℓ ≥ 2`)
   equals all of `GL(2, ℂ)`.
3. `trace_eq_of_jordan`: for `2 × 2` complex matrices, if `y` acts as `z • ·` on every
   generalized `z`-eigenspace of `x`, then `tr(x) = tr(y)`.
4. `quadratic_sub_one_sq_eq_zero`: in a characteristic-0 étale quadratic algebra
   (`b² + 4a ≠ 0`), `(x - 1)² = 0 → x = 1` (kills Tate-curve unipotent inertia for CM curves).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.LinearAlgebraBridge

open Matrix Complex Filter Topology
open scoped ComplexConjugate

/-! ### 1. Maximality and compactness of `SU(2)` inside `SL(2, ℂ)` -/

private lemma conj_mul_eq (z : ℂ) : conj z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma mul_conjTranspose_of_conjTranspose_mul {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : A.det = 1) (h : A.conjTranspose * A = 1) : A * A.conjTranspose = 1 := by
  have hunit : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hinv : A.conjTranspose = A⁻¹ := by
    calc A.conjTranspose = A.conjTranspose * 1 := (Matrix.mul_one _).symm
      _ = A.conjTranspose * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hunit]
      _ = (A.conjTranspose * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = A⁻¹ := by rw [h, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv A hunit]

private lemma isCompact_SU2_pred {U : Subgroup (GL (Fin 2) ℂ)}
    (hU : ∀ g, g ∈ U ↔ g.val.det = 1 ∧ g.val.conjTranspose * g.val = 1) :
    IsCompact (U : Set (GL (Fin 2) ℂ)) := by
  let K : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
    {A | A.det = 1 ∧ A.conjTranspose * A = 1}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have hct : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.conjTranspose) := by
      refine continuous_matrix fun i j => ?_
      exact Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    have h2 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A.conjTranspose * A = 1} :=
      isClosed_eq (hct.mul continuous_id) continuous_const
    exact h1.inter h2
  -- Show `K` is contained in the compact cube `{A | ∀ i j, A i j ∈ closedBall 0 1}`.
  let boxPi : Set (Fin 2 → Fin 2 → ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hboxPi_comp : IsCompact boxPi :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  let ofMat : (Fin 2 → Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
  have hofMat_cont : Continuous ofMat :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hK_sub : K ⊆ ofMat '' boxPi := by
    intro A hA
    refine ⟨fun i j => A i j, ?_, rfl⟩
    intro i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcol : (A.conjTranspose * A) j j = 1 := by rw [hA.2]; simp
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hcol
    simp only [Matrix.conjTranspose_apply, Complex.star_def, conj_mul_eq] at hcol
    have hre := congrArg Complex.re hcol
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    have hsq0 : 0 ≤ Complex.normSq (A 0 j) := Complex.normSq_nonneg _
    have hsq1 : 0 ≤ Complex.normSq (A 1 j) := Complex.normSq_nonneg _
    have hsq_le : Complex.normSq (A i j) ≤ 1 := by
      fin_cases i
      · change Complex.normSq (A 0 j) ≤ 1; linarith
      · change Complex.normSq (A 1 j) ≤ 1; linarith
    have hn2 : ‖A i j‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm]; exact hsq_le
    nlinarith only [hn2, norm_nonneg (A i j)]
  have hK_compact : IsCompact K := (hboxPi_comp.image hofMat_cont).of_isClosed_subset hK_closed hK_sub
  let toGL : K → GL (Fin 2) ℂ := fun A =>
    ⟨A.1, A.1.conjTranspose, mul_conjTranspose_of_conjTranspose_mul A.2.1 A.2.2, A.2.2⟩
  have htoGL_cont : Continuous toGL := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    refine Continuous.prodMk continuous_subtype_val ?_
    refine MulOpposite.continuous_op.comp (continuous_matrix fun i j => ?_)
    exact Complex.continuous_conj.comp (continuous_subtype_val.matrix_elem j i)
  have hrange : Set.range toGL = (U : Set (GL (Fin 2) ℂ)) := by
    ext g
    simp only [Set.mem_range, SetLike.mem_coe, hU]
    constructor
    · rintro ⟨⟨A, hA1, hA2⟩, rfl⟩; exact ⟨hA1, hA2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨g.val, h1, h2⟩, Units.ext rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  rw [← hrange]
  exact isCompact_range htoGL_cont

/-- Explicit `2 × 2` Hermitian diagonalization: for `g ∈ SL(2, ℂ)`, there exist `u ∈ SU(2)`
and positive reals `λ₁, λ₂` with `λ₁ * λ₂ = 1` such that `(g u)ᴴ (g u) = diag(λ₁, λ₂)`. -/
private lemma exists_su2_diag_hermitian (g : GL (Fin 2) ℂ) (hg : g.val.det = 1) :
    ∃ (u : GL (Fin 2) ℂ) (l1 l2 : ℝ),
      u.val.det = 1 ∧ u.val.conjTranspose * u.val = 1 ∧
      0 < l1 ∧ 0 < l2 ∧ l1 * l2 = 1 ∧
      (g.val * u.val).conjTranspose * (g.val * u.val) = !![(l1 : ℂ), 0; 0, (l2 : ℂ)] := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := g.val.conjTranspose * g.val
  have hP00_eq : P 0 0 = ((Complex.normSq (g.val 0 0) + Complex.normSq (g.val 1 0) : ℝ) : ℂ) := by
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, conj_mul_eq, Complex.ofReal_add]
  have hP11_eq : P 1 1 = ((Complex.normSq (g.val 0 1) + Complex.normSq (g.val 1 1) : ℝ) : ℂ) := by
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, conj_mul_eq, Complex.ofReal_add]
  have hP10_eq : P 1 0 = conj (P 0 1) := by
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, map_add, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  let a : ℝ := Complex.normSq (g.val 0 0) + Complex.normSq (g.val 1 0)
  let d : ℝ := Complex.normSq (g.val 0 1) + Complex.normSq (g.val 1 1)
  let w : ℂ := P 0 1
  have hP_mat : P = !![(a : ℂ), w; conj w, (d : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j
    · exact hP00_eq
    · rfl
    · exact hP10_eq
    · exact hP11_eq
  have hdetP : P.det = 1 := by
    dsimp [P]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hg]
    simp
  have had_w : a * d - Complex.normSq w = 1 := by
    have hd := hdetP
    rw [hP_mat, Matrix.det_fin_two] at hd
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    rw [Complex.mul_conj w] at hd
    have hre := congrArg Complex.re hd
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.one_re] at hre
    exact hre
  have ha_nonneg : 0 ≤ a := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hd_nonneg : 0 ≤ d := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have had_pos : 0 < a * d := by linarith [Complex.normSq_nonneg w]
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg fun h => by rw [← h, zero_mul] at had_pos; exact lt_irrefl 0 had_pos
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg fun h => by rw [← h, mul_zero] at had_pos; exact lt_irrefl 0 had_pos
  by_cases hw : w = 0
  · refine ⟨1, a, d, by simp, by simp, ha_pos, hd_pos, ?_, ?_⟩
    · rw [hw, Complex.normSq_zero, sub_zero] at had_w; exact had_w
    · simp only [Units.val_one, mul_one]
      change P = !![(a : ℂ), 0; 0, (d : ℂ)]
      rw [hP_mat, hw, map_zero]
  · have hnw_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    let disc : ℝ := (a - d) ^ 2 + 4 * Complex.normSq w
    have hdisc_pos : 0 < disc := by dsimp [disc]; positivity
    let Δ : ℝ := Real.sqrt disc
    have hΔ_sq : Δ ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
    let l1 : ℝ := (a + d + Δ) / 2
    let l2 : ℝ := (a + d - Δ) / 2
    have hl1_add_l2 : l1 + l2 = a + d := by dsimp [l1, l2]; ring
    have hl1_mul_l2 : l1 * l2 = 1 := by
      dsimp [l1, l2]
      have : ((a + d + Δ) / 2) * ((a + d - Δ) / 2) = ((a + d) ^ 2 - Δ ^ 2) / 4 := by ring
      rw [this, hΔ_sq]
      dsimp [disc]
      linarith
    have hl1_pos : 0 < l1 := by dsimp [l1]; linarith
    have hl2_pos : 0 < l2 := by
      by_contra hle; push Not at hle
      have : l1 * l2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl1_pos.le hle
      linarith
    have hquad1 : (l1 - a) * (l1 - d) = Complex.normSq w := by
      have h1 : l1 ^ 2 - (a + d) * l1 + 1 = 0 := by
        linear_combination l1 * hl1_add_l2 - hl1_mul_l2
      linear_combination h1 + had_w
    let Rsq : ℝ := Complex.normSq w + (l1 - a) ^ 2
    have hRsq_pos : 0 < Rsq := by dsimp [Rsq]; positivity
    let R : ℝ := Real.sqrt Rsq
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hRsq_pos
    have hR_sq : R ^ 2 = Rsq := Real.sq_sqrt hRsq_pos.le
    have hRC_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    let v0 : ℂ := w / (R : ℂ)
    let v1 : ℂ := ((l1 - a : ℝ) : ℂ) / (R : ℂ)
    have hv_norm : v0 * conj v0 + v1 * conj v1 = 1 := by
      dsimp [v0, v1]
      simp only [map_div₀, Complex.conj_ofReal]
      have hw_mul : w * conj w = (Complex.normSq w : ℂ) := Complex.mul_conj w
      field_simp [hRC_ne]
      rw [hw_mul]
      have hcast : (Complex.normSq w : ℂ) + ((l1 - a : ℝ) : ℂ) * ((l1 - a : ℝ) : ℂ) =
          ((R ^ 2 : ℝ) : ℂ) := by
        rw [hR_sq]; dsimp [Rsq]; push_cast; ring
      simpa [pow_two] using hcast
    let uMat : Matrix (Fin 2) (Fin 2) ℂ := !![v0, -conj v1; v1, conj v0]
    have hu_det : uMat.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [uMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hv_norm
    have hu_unit : uMat.conjTranspose * uMat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      · linear_combination hv_norm
      · ring
      · ring
      · linear_combination hv_norm
    let u : GL (Fin 2) ℂ := ⟨uMat, uMat.conjTranspose,
      mul_conjTranspose_of_conjTranspose_mul hu_det hu_unit, hu_unit⟩
    refine ⟨u, l1, l2, hu_det, hu_unit, hl1_pos, hl2_pos, hl1_mul_l2, ?_⟩
    have hassoc : (g.val * u.val).conjTranspose * (g.val * u.val) =
        uMat.conjTranspose * (P * uMat) := by
      dsimp [P, u]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hassoc]
    have hw_mul : conj w * w = (Complex.normSq w : ℂ) := conj_mul_eq w
    have hw_mul' : w * conj w = (Complex.normSq w : ℂ) := Complex.mul_conj w
    have hq1C : ((l1 : ℂ) - (a : ℂ)) * ((l1 : ℂ) - (d : ℂ)) = (Complex.normSq w : ℂ) := by
      exact_mod_cast hquad1
    have hsumC : (l1 : ℂ) + (l2 : ℂ) = (a : ℂ) + (d : ℂ) := by exact_mod_cast hl1_add_l2
    have hPu : P * uMat =
        !![(l1 : ℂ) * v0, (l2 : ℂ) * (-conj v1);
           (l1 : ℂ) * v1, (l2 : ℂ) * conj v0] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [hP_mat, uMat, Matrix.mul_apply, Fin.sum_univ_two, v0, v1]
        field_simp [hRC_ne]; ring
      · simp [hP_mat, uMat, Matrix.mul_apply, Fin.sum_univ_two, v0, v1]
        field_simp [hRC_ne]
        linear_combination hw_mul' - hq1C + ((l1 : ℂ) - (a : ℂ)) * hsumC
      · simp [hP_mat, uMat, Matrix.mul_apply, Fin.sum_univ_two, v0, v1]
        field_simp [hRC_ne]
        linear_combination hw_mul - hq1C
      · simp [hP_mat, uMat, Matrix.mul_apply, Fin.sum_univ_two, v0, v1]
        field_simp [hRC_ne]
        linear_combination -conj w * hsumC
    rw [hPu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · linear_combination (l1 : ℂ) * hv_norm
    · ring
    · ring
    · linear_combination (l2 : ℂ) * hv_norm

/-- `SU(2)` is a maximal compact subgroup of `SL(2, ℂ)`. -/
theorem isMaxCompact_SU2_of_pred {M U : Subgroup (GL (Fin 2) ℂ)}
    (hM : ∀ g, g ∈ M ↔ g.val.det = 1)
    (hU : ∀ g, g ∈ U ↔ g.val.det = 1 ∧ g.val.conjTranspose * g.val = 1) :
    U ≤ M ∧ IsCompact (U : Set (GL (Fin 2) ℂ)) ∧
      ∀ H : Subgroup (GL (Fin 2) ℂ), H ≤ M → IsCompact (H : Set (GL (Fin 2) ℂ)) →
        U ≤ H → H ≤ U := by
  refine ⟨fun g hg => (hM g).mpr ((hU g).mp hg).1, isCompact_SU2_pred hU, ?_⟩
  intro H hHM hHcomp hUH g hgH
  have hg_det : g.val.det = 1 := (hM g).mp (hHM hgH)
  obtain ⟨u, l1, l2, hu_det, hu_unit, hl1, hl2, hl12, hdiag⟩ :=
    exists_su2_diag_hermitian g hg_det
  have huU : u ∈ U := (hU u).mpr ⟨hu_det, hu_unit⟩
  have huH : u ∈ H := hUH huU
  let h : GL (Fin 2) ℂ := g * u
  have hhH : h ∈ H := H.mul_mem hgH huH
  have hh_det : h.val.det = 1 := by
    simp only [h, Units.val_mul, Matrix.det_mul, hg_det, hu_det, mul_one]
  let s1 : ℝ := Real.sqrt l1
  let s2 : ℝ := Real.sqrt l2
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hl1
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hl2
  have hs1_sq : s1 ^ 2 = l1 := Real.sq_sqrt hl1.le
  have hs2_sq : s2 ^ 2 = l2 := Real.sq_sqrt hl2.le
  have hs12 : s1 * s2 = 1 := by
    have hsq : (s1 * s2) ^ 2 = 1 := by
      rw [mul_pow, hs1_sq, hs2_sq, hl12]
    have hpos : 0 < s1 * s2 := mul_pos hs1_pos hs2_pos
    have hfac : (s1 * s2 - 1) * (s1 * s2 + 1) = 0 := by linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith))
  have hs1C_ne : (s1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1_pos.ne'
  have hs2C_ne : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_pos.ne'
  let dMat : Matrix (Fin 2) (Fin 2) ℂ := !![(s1 : ℂ), 0; 0, (s2 : ℂ)]
  let dInvMat : Matrix (Fin 2) (Fin 2) ℂ := !![(s1 : ℂ)⁻¹, 0; 0, (s2 : ℂ)⁻¹]
  have hd_mul_inv : dMat * dInvMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dMat, dInvMat, Matrix.mul_apply, Fin.sum_univ_two, hs1C_ne, hs2C_ne]
  have hd_inv_mul : dInvMat * dMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dMat, dInvMat, Matrix.mul_apply, Fin.sum_univ_two, hs1C_ne, hs2C_ne]
  let dGL : GL (Fin 2) ℂ := ⟨dMat, dInvMat, hd_mul_inv, hd_inv_mul⟩
  let v : GL (Fin 2) ℂ := h * dGL⁻¹
  have hv_det : v.val.det = 1 := by
    have hdet_dInv : dInvMat.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [dInvMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero]
      rw [← mul_inv, ← Complex.ofReal_mul, hs12, Complex.ofReal_one, inv_one]
    change (h.val * dInvMat).det = 1
    rw [Matrix.det_mul, hh_det, hdet_dInv, one_mul]
  have hv_unit : v.val.conjTranspose * v.val = 1 := by
    change (h.val * dInvMat).conjTranspose * (h.val * dInvMat) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h.val.conjTranspose]
    have hdiag' : h.val.conjTranspose * h.val = !![(l1 : ℂ), 0; 0, (l2 : ℂ)] := hdiag
    rw [hdiag']
    have hl1C : (l1 : ℂ) = (s1 : ℂ) * (s1 : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hs1_sq]
    have hl2C : (l2 : ℂ) = (s2 : ℂ) * (s2 : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hs2_sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dInvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        hl1C, hl2C, hs1C_ne, hs2C_ne]
  have hvU : v ∈ U := (hU v).mpr ⟨hv_det, hv_unit⟩
  have hvH : v ∈ H := hUH hvU
  have hdGL_eq : dGL = v⁻¹ * h := by dsimp [v]; group
  have hdGL_H : dGL ∈ H := hdGL_eq ▸ H.mul_mem (H.inv_mem hvH) hhH
  have hcont00 : Continuous (fun x : GL (Fin 2) ℂ => ‖x.val 0 0‖) :=
    (Units.continuous_val.matrix_elem 0 0).norm
  have himg_comp : IsCompact ((fun x : GL (Fin 2) ℂ => ‖x.val 0 0‖) '' (H : Set (GL (Fin 2) ℂ))) :=
    hHcomp.image hcont00
  obtain ⟨C, hC⟩ := himg_comp.isBounded.subset_closedBall (0 : ℝ)
  have hbound : ∀ x ∈ H, ‖x.val 0 0‖ ≤ C := by
    intro x hx
    have hmem : ‖x.val 0 0‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem
  have hd_pow : ∀ n : ℕ, (dGL ^ n).val = !![(s1 : ℂ) ^ n, 0; 0, (s2 : ℂ) ^ n] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dGL, dMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  have hd_inv_pow : ∀ n : ℕ, (dGL⁻¹ ^ n).val = !![((s1 : ℂ)⁻¹) ^ n, 0; 0, ((s2 : ℂ)⁻¹) ^ n] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dGL, dInvMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  have hs1_le_one : s1 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have htend := tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨n, hn⟩ := (htend.eventually (Filter.eventually_gt_atTop C)).exists
    have hbn := hbound (dGL ^ n) (H.pow_mem hdGL_H n)
    rw [hd_pow n] at hbn
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs1_pos] at hbn
    linarith
  have hs1_ge_one : 1 ≤ s1 := by
    by_contra hlt
    push Not at hlt
    have hinv_gt : 1 < s1⁻¹ := (one_lt_inv₀ hs1_pos).mpr hlt
    have htend := tendsto_pow_atTop_atTop_of_one_lt hinv_gt
    obtain ⟨n, hn⟩ := (htend.eventually (Filter.eventually_gt_atTop C)).exists
    have hbn := hbound (dGL⁻¹ ^ n) (H.pow_mem (H.inv_mem hdGL_H) n)
    rw [hd_inv_pow n] at hbn
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs1_pos] at hbn
    linarith
  have hs1_eq : s1 = 1 := le_antisymm hs1_le_one hs1_ge_one
  have hs2_eq : s2 = 1 := by rw [hs1_eq, one_mul] at hs12; exact hs12
  have hdGL_one : dGL = 1 := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [dGL, dMat, hs1_eq, hs2_eq]
  have hhU : h ∈ U := by
    have : h = v * dGL := by dsimp [v]; group
    rw [this, hdGL_one, mul_one]
    exact hvU
  have hg_eq : g = h * u⁻¹ := by dsimp [h]; group
  rw [hg_eq]
  exact U.mul_mem hhU (U.inv_mem huU)

/-! ### 2. Zariski density of `I + ℓ · M₂(ℤ)` in `GL(2, ℂ)` -/

private lemma mvPoly_eq_zero_of_eval_int {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℚ)
    (h : ∀ v : ι → ℤ, MvPolynomial.eval (fun i => (v i : ℚ)) P = 0) :
    P = 0 := by
  classical
  suffices ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (P : MvPolynomial ι ℚ),
        (∀ v : ι → ℤ, MvPolynomial.eval (fun i => (v i : ℚ)) P = 0) → P = 0 from
    this (Fintype.card ι) ι rfl P h
  intro n
  induction n with
  | zero =>
    intro ι _ _ hcard P hP
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hconst := MvPolynomial.eq_C_of_isEmpty P
    rw [hconst]
    have h0 := hP (fun i => isEmptyElim i)
    rw [hconst, MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | succ n ih =>
    intro ι _ _ hcard P hP
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i0⟩ := hne
    let e : ι ≃ Option {j : ι // j ≠ i0} := (Equiv.optionSubtypeNe i0).symm
    have hcard' : Fintype.card {j : ι // j ≠ i0} = n := by
      have := Fintype.card_congr e
      rw [hcard, Fintype.card_option] at this
      omega
    let Q : Polynomial (MvPolynomial {j : ι // j ≠ i0} ℚ) :=
      (MvPolynomial.optionEquivLeft ℚ {j : ι // j ≠ i0}) (MvPolynomial.rename e P)
    suffices hQ : Q = 0 by
      have hren : MvPolynomial.rename e P = 0 :=
        (MvPolynomial.optionEquivLeft ℚ {j : ι // j ≠ i0}).injective (by simpa [Q] using hQ)
      exact (MvPolynomial.rename_injective e e.injective) (by simpa using hren)
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply ih {j : ι // j ≠ i0} hcard' (Q.coeff k)
    intro w
    let evW : MvPolynomial {j : ι // j ≠ i0} ℚ →+* ℚ :=
      MvPolynomial.eval (fun j => (w j : ℚ))
    let r : Polynomial ℚ := Q.map evW
    have hr_eval : ∀ m : ℤ, r.eval (m : ℚ) = 0 := by
      intro m
      let v : ι → ℤ := fun j => if hj : j = i0 then m else w ⟨j, hj⟩
      have hstep : r.eval (m : ℚ) = MvPolynomial.eval (fun j => (v j : ℚ)) P := by
        dsimp [r, Q]
        rw [Polynomial.eval_map]
        have hcomp : (Polynomial.eval₂RingHom evW (m : ℚ)).comp
            ((MvPolynomial.optionEquivLeft ℚ {j : ι // j ≠ i0}).toRingHom.comp
              (MvPolynomial.rename e).toRingHom) =
            MvPolynomial.eval (fun j => (v j : ℚ)) := by
          apply MvPolynomial.ringHom_ext
          · intro q; simp [evW]
          · intro j
            change Polynomial.eval₂ evW (m : ℚ)
              ((MvPolynomial.optionEquivLeft ℚ {j : ι // j ≠ i0})
                (MvPolynomial.rename e (MvPolynomial.X j))) = _
            rw [MvPolynomial.rename_X, MvPolynomial.eval_X]
            by_cases hj : j = i0
            · subst hj
              have he0 : e j = none := by simp [e]
              rw [he0]
              simp [v]
            · have hes : e j = some ⟨j, hj⟩ := by simp [e, hj]
              rw [hes]
              simp [v, hj, evW]
        exact RingHom.congr_fun hcomp P
      rw [hstep]
      exact hP v
    have hr_zero : r = 0 := by
      by_contra hne_r
      have hfin : (Set.range (Int.cast : ℤ → ℚ)).Finite := by
        refine (r.roots.toFinset.finite_toSet).subset ?_
        rintro _ ⟨m, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne_r, Polynomial.IsRoot.def]
        exact hr_eval m
      exact Set.infinite_range_of_injective Int.cast_injective hfin
    have hcoeff : r.coeff k = 0 := by rw [hr_zero, Polynomial.coeff_zero]
    simpa [r, Polynomial.coeff_map, evW] using hcoeff

/-- Congruence-lattice Zariski density: if `M ≤ GL(2, ℂ)` is cut out by rational polynomial
equations and contains `I + ℓ · M₂(ℤ)` for some `ℓ ≥ 2`, then `M = ⊤`. -/
theorem overQ_eq_top_of_congruence_lattice {M : Subgroup (GL (Fin 2) ℂ)}
    (hOverQ : ∀ x : GL (Fin 2) ℂ,
      (∀ f ∈ Algebra.adjoin ℚ (Set.range fun ij : Fin 2 × Fin 2 =>
        fun g : GL (Fin 2) ℂ => g.val ij.1 ij.2),
        (∀ g ∈ M, f g = 0) → f x = 0) → x ∈ M)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hlat : ∀ (a b c d : ℤ) (g : GL (Fin 2) ℂ),
      g.val = !![(1 + (ℓ : ℤ) * a : ℂ), ((ℓ : ℤ) * b : ℂ);
                 ((ℓ : ℤ) * c : ℂ), (1 + (ℓ : ℤ) * d : ℂ)] → g ∈ M) :
    M = ⊤ := by
  rw [eq_top_iff]
  intro x _
  apply hOverQ x
  intro f hf hvan
  let Φ : MvPolynomial (Fin 2 × Fin 2) ℚ →ₐ[ℚ] (GL (Fin 2) ℂ → ℂ) :=
    MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => fun g : GL (Fin 2) ℂ => g.val ij.1 ij.2)
  have hrange_eq : Φ.range =
      Algebra.adjoin ℚ (Set.range fun ij : Fin 2 × Fin 2 =>
        fun g : GL (Fin 2) ℂ => g.val ij.1 ij.2) := by
    rw [MvPolynomial.aeval_range]
  rw [← hrange_eq] at hf
  obtain ⟨P, rfl⟩ := hf
  -- Affine substitution `X (i,j) ↦ δ_{ij} + ℓ * X (i,j)` via `MvPolynomial.aeval`.
  let aff : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℚ := fun ij =>
    if ij.1 = ij.2 then 1 + MvPolynomial.C (ℓ : ℚ) * MvPolynomial.X ij
    else MvPolynomial.C (ℓ : ℚ) * MvPolynomial.X ij
  let Q : MvPolynomial (Fin 2 × Fin 2) ℚ := MvPolynomial.aeval aff P
  have hQ_zero : Q = 0 := by
    apply mvPoly_eq_zero_of_eval_int Q
    intro v
    let a := v (0, 0); let b := v (0, 1); let c := v (1, 0); let d := v (1, 1)
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(1 + (ℓ : ℤ) * a : ℂ), ((ℓ : ℤ) * b : ℂ);
         ((ℓ : ℤ) * c : ℂ), (1 + (ℓ : ℤ) * d : ℂ)]
    have hdet_int : (1 + (ℓ : ℤ) * a) * (1 + (ℓ : ℤ) * d) -
        ((ℓ : ℤ) * b) * ((ℓ : ℤ) * c) ≠ 0 := by
      intro h0
      have hmod : ((1 + (ℓ : ℤ) * a) * (1 + (ℓ : ℤ) * d) -
          ((ℓ : ℤ) * b) * ((ℓ : ℤ) * c)) % (ℓ : ℤ) = 1 % (ℓ : ℤ) := by
        have hrew : (1 + (ℓ : ℤ) * a) * (1 + (ℓ : ℤ) * d) -
            ((ℓ : ℤ) * b) * ((ℓ : ℤ) * c) =
            1 + (ℓ : ℤ) * (a + d + (ℓ : ℤ) * a * d - (ℓ : ℤ) * b * c) := by ring
        rw [hrew, Int.add_mul_emod_self_left]
      rw [h0, Int.zero_emod] at hmod
      have h1 : (1 : ℤ) % (ℓ : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hdet_ne : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      exact_mod_cast hdet_int
    let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet_ne
    have hgM : g ∈ M := hlat a b c d g rfl
    have hfg : Φ P g = 0 := hvan g hgM
    have hcast : ((MvPolynomial.eval (fun i => (v i : ℚ)) Q : ℚ) : ℂ) = Φ P g := by
      have hcomp : ∀ R : MvPolynomial (Fin 2 × Fin 2) ℚ,
          ((MvPolynomial.eval (fun i => (v i : ℚ)) (MvPolynomial.aeval aff R) : ℚ) : ℂ) =
            Φ R g := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C q => simp [Φ]
        | add p1 p2 hp1 hp2 => simp only [map_add, Rat.cast_add, Pi.add_apply, hp1, hp2]
        | mul_X p ij hp =>
          simp only [map_mul, MvPolynomial.aeval_X, Rat.cast_mul, Pi.mul_apply, hp]
          congr 1
          rcases ij with ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> simp [aff, Φ, g, A, a, b, c, d]
      exact hcomp P
    rw [hfg] at hcast
    exact Rat.cast_eq_zero.mp hcast
  -- Invert `aff` via `MvPolynomial.aeval affInv`.
  have hℓQ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  let affInv : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℚ := fun ij =>
    if ij.1 = ij.2 then MvPolynomial.C (ℓ : ℚ)⁻¹ * (MvPolynomial.X ij - 1)
    else MvPolynomial.C (ℓ : ℚ)⁻¹ * MvPolynomial.X ij
  have hP_eq : P = MvPolynomial.aeval affInv Q := by
    dsimp [Q]
    have hcomp : (MvPolynomial.aeval affInv).comp (MvPolynomial.aeval aff) =
        AlgHom.id ℚ (MvPolynomial (Fin 2 × Fin 2) ℚ) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hij : i = j
      · simp only [aff, affInv, hij, ↓reduceIte, map_add, map_one, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hℓQ, map_one, one_mul, add_sub_cancel]
      · simp only [aff, affInv, hij, ↓reduceIte, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hℓQ, map_one, one_mul]
    exact (AlgHom.congr_fun hcomp P).symm
  rw [hQ_zero, map_zero] at hP_eq
  rw [hP_eq, map_zero]
  rfl

/-! ### 3. Trace equality for `2 × 2` Jordan semisimple parts -/

/-- Explicit rectangular square root of any complex number (no `IsAlgClosed` import needed). -/
private lemma complex_exists_sq (z : ℂ) : ∃ δ : ℂ, δ ^ 2 = z := by
  let r : ℝ := ‖z‖
  have hr_ge : |z.re| ≤ r := Complex.abs_re_le_norm z
  have hplus : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.mp hr_ge).1]
  have hminus : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hr_ge).2]
  let u : ℝ := Real.sqrt ((r + z.re) / 2)
  let v : ℝ := Real.sqrt ((r - z.re) / 2)
  have hu2 : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hplus
  have hv2 : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hminus
  have huv_sq : (2 * u * v) ^ 2 = z.im ^ 2 := by
    have hnorm_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hu2, hv2]
      _ = r ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith
  have huv_nonneg : 0 ≤ 2 * u * v := by positivity
  by_cases him : 0 ≤ z.im
  · refine ⟨⟨u, v⟩, ?_⟩
    have huv : 2 * u * v = z.im := by
      have hfac : (2 * u * v - z.im) * (2 * u * v + z.im) = 0 := by linear_combination huv_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact sub_eq_zero.mp h1
      · linarith
    apply Complex.ext
    · simp only [sq, Complex.mul_re]; linarith [hu2, hv2]
    · simp only [sq, Complex.mul_im]; linarith
  · push Not at him
    refine ⟨⟨u, -v⟩, ?_⟩
    have huv : 2 * u * v = -z.im := by
      have hfac : (2 * u * v + z.im) * (2 * u * v - z.im) = 0 := by linear_combination huv_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    apply Complex.ext
    · simp only [sq, Complex.mul_re, neg_mul, mul_neg, neg_neg]; linarith [hu2, hv2]
    · simp only [sq, Complex.mul_im, neg_mul, mul_neg]; linarith

/-- For `2 × 2` complex matrices, if `y` acts as `z • ·` on every generalized `z`-eigenspace
of `x`, then `x.trace = y.trace`. -/
theorem trace_eq_of_jordan {x y : GL (Fin 2) ℂ}
    (hj : ∀ z : ℂ, ∀ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' x.val) z,
      (Matrix.toLin' y.val) v = z • v) :
    x.val.trace = y.val.trace := by
  let a := x.val 0 0; let b := x.val 0 1
  let c := x.val 1 0; let d := x.val 1 1
  obtain ⟨δ, hδ⟩ := complex_exists_sq ((a - d) ^ 2 + 4 * b * c)
  let l1 : ℂ := (a + d + δ) / 2
  let l2 : ℂ := (a + d - δ) / 2
  have hsum : l1 + l2 = a + d := by dsimp [l1, l2]; ring
  have hprod : l1 * l2 = a * d - b * c := by
    dsimp [l1, l2]
    linear_combination -hδ / 4
  have htr_x : x.val.trace = l1 + l2 := by
    rw [Matrix.trace_fin_two, hsum]
  by_cases h12 : l1 = l2
  · have hch : (x.val - l1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 := by
      have ha_d : a + d = 2 * l1 := by rw [← hsum, h12]; ring
      have hdet_eq : a * d - b * c = l1 ^ 2 := by rw [← hprod, h12, sq]
      have hmat : x.val - l1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) = !![a - l1, b; c, d - l1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
      rw [hmat, sq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination a * ha_d - hdet_eq
      · linear_combination b * ha_d
      · linear_combination c * ha_d
      · linear_combination d * ha_d - hdet_eq
    have hy_all : ∀ v : Fin 2 → ℂ, Matrix.toLin' y.val v = l1 • v := by
      intro v
      apply hj l1 v
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      change ((Matrix.toLin' x.val - l1 • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) ^ 2) v = 0
      have hlin : (Matrix.toLin' x.val - l1 • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) ^ 2 =
          Matrix.toLin' ((x.val - l1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2) := by
        rw [Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
      rw [hlin, hch, map_zero, LinearMap.zero_apply]
    have hy_eq : y.val = l1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      have h := congrFun (hy_all (Pi.single j 1)) i
      simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, mul_one] at h
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact h
    rw [htr_x, hy_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, h12]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  · -- Transfer both simple eigenvalues by their kernels, avoiding a choice
    -- of a diagonalizing matrix. Subtracting the two determinant equations
    -- cancels the unknown determinant of y.
    have hroot (l : ℂ) (hl : l ^ 2 - (a + d) * l + (a * d - b * c) = 0) :
        l ^ 2 - y.val.trace * l + y.val.det = 0 := by
      have hx : (x.val - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
        simp [Matrix.det_fin_two]
        change (a - l) * (d - l) - b * c = 0
        linear_combination hl
      obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero
      have hm : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' x.val) l := by
        rw [Module.End.mem_maxGenEigenspace]
        refine ⟨1, ?_⟩
        change ((Matrix.toLin' x.val - l • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) ^ 1) v = 0
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Matrix.toLin'_apply, hzero, sub_self]
      have hy : (y.val - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
        exact hj l v hm
      simp [Matrix.det_fin_two] at hy
      rw [Matrix.trace_fin_two, Matrix.det_fin_two]
      linear_combination hy
    have h1 := hroot l1 (by linear_combination l1 * hsum - hprod)
    have h2 := hroot l2 (by linear_combination l2 * hsum - hprod)
    rw [htr_x]
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12)
    linear_combination h1 - h2

/-! ### 4. Reducedness of characteristic-0 étale quadratic algebras -/

/-- In `QuadraticAlgebra F (a : F) (b : F)` over a characteristic-0 field `F` with
discriminant `b^2 + 4 * a ≠ 0`, any element satisfying `(x - 1)^2 = 0` equals `1`. -/
theorem quadratic_sub_one_sq_eq_zero {F : Type*} [Field F] [CharZero F]
    {a b : ℤ} (hdisc : b ^ 2 + 4 * a ≠ 0)
    (x : QuadraticAlgebra F (a : F) (b : F)) (h : (x - 1) ^ 2 = 0) :
    x = 1 := by
  let u : QuadraticAlgebra F (a : F) (b : F) := x - 1
  have hu2 : u * u = 0 := by simpa [u, sq] using h
  have hre : u.re * u.re + (a : F) * u.im * u.im = 0 := by
    have := congrArg QuadraticAlgebra.re hu2
    simpa [QuadraticAlgebra.re_mul] using this
  have him : u.re * u.im + u.im * u.re + (b : F) * u.im * u.im = 0 := by
    have := congrArg QuadraticAlgebra.im hu2
    simpa [QuadraticAlgebra.im_mul] using this
  have hdiscF : ((b : F) ^ 2 + 4 * (a : F)) ≠ 0 := by exact_mod_cast hdisc
  have him0 : u.im = 0 := by
    by_contra hne
    have h2re : 2 * u.re = -(b : F) * u.im := by
      have hfac : u.im * (2 * u.re + (b : F) * u.im) = 0 := by linear_combination him
      have := (mul_eq_zero.mp hfac).resolve_left hne
      linear_combination this
    have hcomb : ((b : F) ^ 2 + 4 * (a : F)) * (u.im * u.im) = 0 := by
      linear_combination 4 * hre - (2 * u.re - (b : F) * u.im) * h2re
    exact hne (mul_self_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hdiscF))
  have hre0 : u.re = 0 := by
    rw [him0, mul_zero, add_zero] at hre
    exact mul_self_eq_zero.mp hre
  have hu0 : u = 0 := QuadraticAlgebra.ext hre0 him0
  exact sub_eq_zero.mp hu0

end SatoTateElliptic.LinearAlgebraBridge
