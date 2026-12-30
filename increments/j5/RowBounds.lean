import Arc711
import JointContact
import CasesCoverage
import ConeImage
import OperatorDual
import Schmidt

/-! Section 2 remaining bounds (`a22886/low-dim-ASEP-APPT`):
1. Immediate contact-pair consequences of `Arc711.first_seven` & `Arc711.top_pair`:
   - `u 7 + u 8 ≤ (1 + √2) / 2` (`eq:rank-two` corollary)
   - Every `Joint.ContactPair V u x` satisfies `x 6 < x 0`, eliminating `gapSet x ∈ {[7], [8], [7, 8]}`
     (discharging `CasesCoverage.CoveredResidual.separateSingleton`).
2. Woronowicz's `2 × 3` decomposability theorem (`decomposable_two_three`):
   every block-positive Hermitian operator on `Fin 2 × Fin 3` is `A + rev B` with `A, B ≥ 0`,
   derived directly from `Zeta2.ppt_of_two_three`, `ConeImage.cone_alternative`, and `OperatorDual.operator_dual`.
3. Complete algebraic inequalities of Lemma `lem:row` (`eq:row`) and operator-level
   Lemma `lem:row-product` (`eq:row-product`). -/
noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder Real Kronecker ComplexConjugate BigOperators Matrix.Norms.Frobenius
namespace Qutrit.RowBounds
open Qutrit Qutrit.U117 Qutrit.U711 Qutrit.CasesCoverage

/-! ### 1. Rank-two sum bound and `CasesCoverage` elimination of `[7], [8], [7, 8]` -/

/-- `a22886` Theorem `thm:rank-two` corollary: `u 7 + u 8 ≤ (1 + √2) / 2`. -/
theorem rank_two_top_sum_le {V : Frame} {u : Spec} (hw : Joint.Witness V u) :
    u 7 + u 8 ≤ (1 + Real.sqrt 2) / 2 := by
  let b : ℝ := Real.sqrt 2 - 1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith
  have h2b : 1 - b ^ 2 = 2 * b := by
    dsimp only [b]; nlinarith only [hsq2]
  have htp := U711.top_pair hb0 h2b.ge hw.1 hw.2.2.1 hw.2.2.2
  rw [h2b] at htp
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hmul : (2 * b) * ((1 + Real.sqrt 2) / 2) = 1 := by
    dsimp only [b]; nlinarith only [hsq2]
  nlinarith only [htp, hb_pos, hmul]

/-- Every `Joint.ContactPair V u x` satisfies `x 6 < x 0` (by `Arc711.first_seven`). -/
theorem contact_x6_lt_x0 {V : Frame} {u x : Spec} (hc : Joint.ContactPair V u x) :
    x 6 < x 0 := by
  have hx_feas : Feasible x := hc.2.2.2.2.1.1
  have hle : x 6 ≤ x 0 := hx_feas.1 (show (0 : Fin 9) ≤ 6 by decide)
  refine lt_of_le_of_ne hle fun heq => ?_
  exact hc.bad (U711.first_seven hx_feas heq.symm V hc.1.1)

/-- Consequently `gapSet x` of a `ContactPair` cannot be `[7]`, `[8]`, or `[7, 8]`,
discharging `CoveredResidual.separateSingleton` in `CasesCoverage`. -/
theorem contact_exists_gap_le_six {V : Frame} {u x : Spec} (hc : Joint.ContactPair V u x) :
    ∃ k ∈ gapSet x, 1 ≤ k ∧ k ≤ 6 := by
  have hlt := contact_x6_lt_x0 hc
  have hfeas : Feasible x := hc.2.2.2.2.1.1
  by_contra hnone
  push Not at hnone
  have hzero (j : Fin 6) : x ⟨j.val, by omega⟩ = x ⟨j.val + 1, by omega⟩ := by
    have hle : x ⟨j.val + 1, by omega⟩ ≤ x ⟨j.val, by omega⟩ :=
      hfeas.1 (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    refine le_antisymm ?_ hle
    by_contra hltj
    push Not at hltj
    have hmem : j.val + 1 ∈ gapSet x := by
      rw [mem_gapSet_iff]
      refine ⟨by omega, by omega, ?_⟩
      simpa [show (⟨(j.val + 1) - 1, by omega⟩ : Fin 9) = ⟨j.val, by omega⟩ from rfl,
             show (⟨j.val + 1, by omega⟩ : Fin 9) = ⟨j.val + 1, by omega⟩ from rfl] using hltj
    have := hnone (j.val + 1) hmem (by omega)
    omega
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2
  have h3 := hzero 3; have h4 := hzero 4; have h5 := hzero 5
  change x 0 = x 1 at h0; change x 1 = x 2 at h1; change x 2 = x 3 at h2
  change x 3 = x 4 at h3; change x 4 = x 5 at h4; change x 5 = x 6 at h5
  linarith only [hlt, h0, h1, h2, h3, h4, h5]

theorem contact_gapSet_ne_7 {V : Frame} {u x : Spec} (hc : Joint.ContactPair V u x) :
    gapSet x ≠ [7] := by
  intro h
  obtain ⟨k, hk, h1, h6⟩ := contact_exists_gap_le_six hc
  rw [h] at hk; simp at hk; omega

theorem contact_gapSet_ne_78 {V : Frame} {u x : Spec} (hc : Joint.ContactPair V u x) :
    gapSet x ≠ [7, 8] := by
  intro h
  obtain ⟨k, hk, h1, h6⟩ := contact_exists_gap_le_six hc
  rw [h] at hk; simp at hk; omega

/-! ### 2. Woronowicz `2 × 3` decomposability (`C = A + B^Γ`) from `Zeta2.ppt_of_two_three` -/

/-- A `2 × 3` Hermitian operator is block-positive if it is nonnegative on all product vectors. -/
def BlockPos23 (C : Two) : Prop :=
  C.IsHermitian ∧ ∀ (x : Fin 2 → ℂ) (y : LocalVec),
    0 ≤ energy C (fun p : Fin 2 × Fin 3 => x p.1 * y p.2)

private theorem rev_apply (A : Two) (a c : Fin 2) (b d : Fin 3) :
    rev A (a, b) (c, d) = A (c, b) (a, d) := rfl

private def decompMap : (Two × Two) →ₗ[ℝ] Two where
  toFun p := p.1 + rev p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' t p := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

private theorem trace_rev (B : Two) : (rev B).trace = B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, rev_apply]

private theorem dualEval_rev (M B : Two) : dualEval M (rev B) = dualEval (rev M) B := by
  change (M * rev B).trace.re = (rev M * B).trace.re
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, rev_apply]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext c
    rw [Finset.sum_comm]

private theorem rev_herm {M : Two} (hM : M.IsHermitian) : (rev M).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  change star (rev M (c, d) (a, b)) = rev M (a, b) (c, d)
  rw [rev_apply, rev_apply]
  simpa [Matrix.conjTranspose_apply] using hM.apply (c, b) (a, d)

private theorem psd_zero_of_trace_re_zero {A : Two} (hA : A.PosSemidef)
    (htr : A.trace.re = 0) : A = 0 := by
  have hdiag : ∀ i : Fin 2 × Fin 3, (A i i).re = 0 := by
    have hnn : ∀ i : Fin 2 × Fin 3, 0 ≤ (A i i).re := fun i => by
      have h := energy_nonneg hA (Pi.single i 1)
      simpa [energy, mulVec, dotProduct, Pi.single_apply] using h
    have hsum : ∑ i : Fin 2 × Fin 3, (A i i).re = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum |> fun h i => h i (Finset.mem_univ i)
  have hzero_vec : ∀ i : Fin 2 × Fin 3, A *ᵥ Pi.single i 1 = 0 := fun i => by
    apply (hA.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp
    have hre : (star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single i 1)).re = 0 := by
      simpa [mulVec, dotProduct, Pi.single_apply] using hdiag i
    have him : (star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single i 1)).im = 0 :=
      (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (Pi.single i 1))).2.symm
    exact Complex.ext hre him
  ext i j
  have := congrFun (hzero_vec j) i
  simpa [mulVec, dotProduct, Pi.single_apply] using this

set_option maxHeartbeats 600000 in
/-- Woronowicz's theorem on `ℂ² ⊗ ℂ³`: every block-positive Hermitian operator decomposes as
`C = A + rev B` with `A, B` positive semidefinite. -/
theorem decomposable_two_three {C : Two} (hC : BlockPos23 C) :
    ∃ A B : Two, A.PosSemidef ∧ B.PosSemidef ∧ C = A + rev B := by
  let P : Set Two := {M : Two | M.PosSemidef}
  let K : Set (Two × Two) := P ×ˢ P
  have hK_closed : IsClosed K := closed_psd.prod closed_psd
  have hK_conv : Convex ℝ K := convex_psd.prod convex_psd
  have hK_zero : (0 : Two × Two) ∈ K := ⟨PosSemidef.zero, PosSemidef.zero⟩
  have hK_cone : ∀ p ∈ K, ∀ t : ℝ, 0 ≤ t → t • p ∈ K := fun _ ⟨ha, hb⟩ _ ht =>
    ⟨ha.smul ht, hb.smul ht⟩
  have hK_ker : ∀ p ∈ K, decompMap p = 0 → p = 0 := by
    rintro ⟨A, B⟩ ⟨hA, hB⟩ h0
    have htr : (A + rev B).trace.re = 0 := by
      change (decompMap (A, B)).trace.re = 0; rw [h0]; simp
    rw [trace_add, trace_rev, Complex.add_re] at htr
    have htrA : 0 ≤ A.trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by
        simpa [energy, mulVec, dotProduct, Pi.single_apply] using energy_nonneg hA (Pi.single i 1)
    have htrB : 0 ≤ B.trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by
        simpa [energy, mulVec, dotProduct, Pi.single_apply] using energy_nonneg hB (Pi.single i 1)
    have hA0 : A = 0 := psd_zero_of_trace_re_zero hA (by linarith)
    have hB0 : B = 0 := psd_zero_of_trace_re_zero hB (by linarith)
    exact Prod.ext hA0 hB0
  have hmem : C ∈ decompMap '' K := by
    refine (cone_alternative decompMap hK_closed hK_conv hK_zero hK_cone hK_ker C).mpr ?_
    intro f hf
    have hfA : PosForm f := fun A hA => by
      have h := hf (A, 0) ⟨hA, PosSemidef.zero⟩
      simpa [decompMap, rev] using h
    obtain ⟨M, hM_psd, hM_rep⟩ := operator_dual f hfA
    have hM_ppt : (rev M).PosSemidef := by
      rw [eval_iff (rev_herm hM_psd.1)]
      intro u
      have hmu : (mark u).PosSemidef := posSemidef_vecMulVec_self_star u
      have h := hf (0, mark u) ⟨PosSemidef.zero, hmu⟩
      have hrev_h : (rev (mark u)).IsHermitian := rev_herm hmu.1
      have h0 : decompMap (0, mark u) = rev (mark u) := by simp [decompMap]
      rw [h0, hM_rep _ hrev_h, dualEval_rev] at h
      exact h
    have hM_sep := Zeta2.ppt23_complete M hM_psd hM_ppt
    -- `dualEval M C = dualEval C M ≥ 0` since `M` is in the separable cone and `C` is block-positive!
    rw [hM_rep C hC.1]
    have hcomm : dualEval M C = dualEval C M := by
      change (M * C).trace.re = (C * M).trace.re; rw [Matrix.trace_mul_comm]
    rw [hcomm]
    -- Apply `hM_sep` to the predicate `fun X => 0 ≤ dualEval C X`!
    refine hM_sep (fun X => 0 ≤ dualEval C X) ?_ ?_ ?_
    · intro A B hA hB
      -- Spectral decomposition of `A` (`2×2` PSD) and `B` (`3×3` PSD) writes `A ⊗ₖ B` as sum of rank-1 products!
      let eA := hA.1.eigenvalues
      let UA : Matrix (Fin 2) (Fin 2) ℂ := hA.1.eigenvectorUnitary
      let eB := hB.1.eigenvalues
      let UB : Matrix (Fin 3) (Fin 3) ℂ := hB.1.eigenvectorUnitary
      have hA_eq : A = ∑ i : Fin 2, eA i • mark (UA.col i) := by
        have hspec := hA.1.spectral_theorem
        ext a b
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) hspec
        simpa [eA, UA, mark, vecMulVec_apply, col_apply, Matrix.mul_apply, diagonal_apply,
          conjTranspose_apply, Matrix.sum_apply, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using this
      have hB_eq : B = ∑ j : Fin 3, eB j • mark (UB.col j) := by
        have hspec := hB.1.spectral_theorem
        ext a b
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) hspec
        simpa [eB, UB, mark, vecMulVec_apply, col_apply, Matrix.mul_apply, diagonal_apply,
          conjTranspose_apply, Matrix.sum_apply, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using this
      have hAB : A ⊗ₖ B = ∑ i : Fin 2, ∑ j : Fin 3,
          (eA i * eB j) • mark (fun p : Fin 2 × Fin 3 => UA.col i p.1 * UB.col j p.2) := by
        rw [hA_eq, hB_eq]
        ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, mark,
          vecMulVec_apply, Pi.star_apply, Complex.real_smul, star_mul']
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [hAB, map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [map_smul, smul_eq_mul, eval_mark]
      exact mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j))
        (hC.2 (UA.col i) (UB.col j))
    · intro X Y hX hY; rw [map_add]; exact add_nonneg hX hY
    · intro r X hr hX; rw [map_smul, smul_eq_mul]; exact mul_nonneg hr hX
  obtain ⟨⟨A, B⟩, ⟨hA, hB⟩, hEq⟩ := hmem
  exact ⟨A, B, hA, hB, hEq.symm⟩

/-! ### 3. Pure algebraic inequalities of `a22886` Lemma `lem:row` (`eq:row`) -/

def rowC : ℝ := (1 + Real.sqrt 2) / 2

theorem rowC_sq_eq : rowC * (rowC - 1) = 1 / 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold rowC; nlinarith only [h2]

theorem rowC_bounds : 1.2071 < rowC ∧ rowC < 1.2072 := by
  have hlo : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold rowC; constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem lem_row_algebra {r v : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let s := 1 - r
    let b := rowC * (1 + v ^ 2) - s * (1 + v)
    let D := s * (1 - v ^ 2)
    let H := r * s / b
    let κ := D / (b + 2 * s * (1 + v))
    let R := rowC - r - 2 * H + H * κ
    0 < b ∧ 0 ≤ R ∧ 0 ≤ H * κ ∧
      (0.32 ≤ r → 0.061 * r ≤ R) ∧
      (r ≤ 0.32 → 0.0421 * r / s ≤ R ∧ 0.145 ≤ R + H * κ) := by
  intro s b D H κ R
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hc_eq : rowC * (rowC - 1) = 1 / 4 := rowC_sq_eq
  have ⟨hc_lo, hc_hi⟩ := rowC_bounds
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_lo : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1v2 : 1 ≤ 1 + v ^ 2 := by nlinarith
  have hcv : rowC * (1 + v ^ 2) - (1 + v) = rowC * (v - (Real.sqrt 2 - 1)) ^ 2 := by
    unfold rowC
    linear_combination (v + (1 - Real.sqrt 2) / 2) * h2
  have hb_pos : 0 < b := by
    have h1 : 0 ≤ rowC * (v - (Real.sqrt 2 - 1)) ^ 2 := by positivity
    have h2' : b = rowC * (v - (Real.sqrt 2 - 1)) ^ 2 + r * (1 + v) := by
      dsimp only [b, s]; linarith only [hcv]
    nlinarith only [h1, h2', hr0, hv0]
  have hbd_pos : 0 < b + 2 * s * (1 + v) := by nlinarith only [hb_pos, hs0, hv0]
  have hHk_nn : 0 ≤ H * κ := by
    dsimp only [H, κ, D]
    have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith only [hv0, hv1]
    have hD : 0 ≤ s * (1 - v ^ 2) := mul_nonneg hs0.le h1v
    exact mul_nonneg (div_nonneg (by positivity) hb_pos.le) (div_nonneg hD hbd_pos.le)
  -- Setup `α, β₀, u, y, P₀` from `main.tex:721-728`.
  let α := (1 - v) / (1 + v ^ 2)
  let β₀ := (1 + v) / (1 + v ^ 2)
  let u := 1 / 2 - α
  let y := rowC - β₀
  let P₀ := rowC ^ 2 - s ^ 2 * β₀ ^ 2
  have hα_nn : 0 ≤ α := div_nonneg (by linarith) (by positivity)
  have hα_le1 : α ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hβ_pos : 0 < β₀ := div_pos (by linarith) (by positivity)
  have hcirc : u ^ 2 + (β₀ - 1 / 2) ^ 2 = 1 / 2 := by
    dsimp only [u, α, β₀]
    field_simp [(by positivity : (1 + v ^ 2) ≠ 0)]
    ring
  have hβ_le_c : β₀ ≤ rowC := by
    have : 0 ≤ rowC * (1 + v ^ 2) - (1 + v) := by rw [hcv]; positivity
    dsimp only [β₀]; rw [div_le_iff₀ (by positivity)]; linarith
  have hy_nn : 0 ≤ y := by dsimp only [y]; linarith
  have hy_le_c : y ≤ rowC := by dsimp only [y]; linarith
  have hy_quad : u ^ 2 / Real.sqrt 2 ≤ y := by
    have hsum_pos : 0 < Real.sqrt 2 / 2 + (β₀ - 1 / 2) := by
      have : (β₀ - 1 / 2) ^ 2 ≤ 1 / 2 := by nlinarith only [hcirc, sq_nonneg u]
      have : -(Real.sqrt 2 / 2) < β₀ - 1 / 2 := by nlinarith only [hβ_pos, hrt2_lo]
      linarith
    have hsum_le : Real.sqrt 2 / 2 + (β₀ - 1 / 2) ≤ Real.sqrt 2 := by
      unfold rowC at hβ_le_c; linarith
    have hprod : y * (Real.sqrt 2 / 2 + (β₀ - 1 / 2)) = u ^ 2 := by
      have hy_eq : y = Real.sqrt 2 / 2 - (β₀ - 1 / 2) := by dsimp only [y, rowC]; ring
      rw [hy_eq]; nlinarith only [hcirc, h2]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hprod, hsum_le, hy_nn]
  have hy_707 : 0.707 * u ^ 2 ≤ y := by
    have h707 : (0.707 : ℝ) * Real.sqrt 2 ≤ 1 := by nlinarith only [hrt2_hi]
    have h1 : 0.707 * u ^ 2 ≤ u ^ 2 / Real.sqrt 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h707, sq_nonneg u]
    linarith only [h1, hy_quad]
  have hP0_eq1 : P₀ = rowC ^ 2 * r * (1 + s) + s ^ 2 * y * (2 * rowC - y) := by
    dsimp only [P₀, y, s]; ring
  have hP0_pos : 0 < P₀ := by
    have h2cy : 0 ≤ 2 * rowC - y := by linarith only [hy_le_c, hc_lo]
    have h1 : 0 < rowC ^ 2 * r * (1 + s) := by positivity
    have h2 : 0 ≤ s ^ 2 * y * (2 * rowC - y) := by positivity
    linarith only [hP0_eq1, h1, h2]
  have hP0_prod : (1 + v ^ 2) ^ 2 * P₀ = b * (b + 2 * s * (1 + v)) := by
    dsimp only [P₀, β₀, b]
    field_simp [(by positivity : (1 + v ^ 2) ≠ 0)]
    ring
  have hP0R : P₀ * R = rowC * ((r / 2 + s * u) ^ 2 + s * y) := by
    have hden1 : (1 + v ^ 2) ^ 2 ≠ 0 := by positivity
    have hkey : (1 + v ^ 2) ^ 2 * (P₀ * R) = (1 + v ^ 2) ^ 2 * (rowC * ((r / 2 + s * u) ^ 2 + s * y)) := by
      have h1 : (1 + v ^ 2) ^ 2 * (P₀ * R) = b * (b + 2 * s * (1 + v)) * R := by
        rw [← mul_assoc, hP0_prod]
      rw [h1]
      dsimp only [R, H, κ]
      field_simp [hb_pos.ne', hbd_pos.ne']
      dsimp only [D, b, u, α, y, β₀, s]
      field_simp [(by positivity : (1 + v ^ 2) ≠ 0)]
      have hc2 : rowC ^ 2 = rowC + 1 / 4 := by linarith only [hc_eq]
      have hc3 : rowC ^ 3 = 5 / 4 * rowC + 1 / 4 := by linear_combination rowC * hc2 + hc2
      ring_nf
      rw [hc3, hc2]
      ring
    exact mul_left_cancel₀ hden1 hkey
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ P₀ * R := by
      rw [hP0R]
      have hc_nn : 0 ≤ rowC := by linarith only [hc_lo]
      have hsq_nn : 0 ≤ (r / 2 + s * u) ^ 2 + s * y := by positivity
      exact mul_nonneg hc_nn hsq_nn
    exact nonneg_of_mul_nonneg_right h1 hP0_pos
  have hP0Hk : P₀ * (H * κ) = r * s ^ 2 * α * β₀ := by
    have hden1 : (1 + v ^ 2) ^ 2 ≠ 0 := by positivity
    have hkey : (1 + v ^ 2) ^ 2 * (P₀ * (H * κ)) = (1 + v ^ 2) ^ 2 * (r * s ^ 2 * α * β₀) := by
      have h1 : (1 + v ^ 2) ^ 2 * (P₀ * (H * κ)) = b * (b + 2 * s * (1 + v)) * (H * κ) := by
        rw [← mul_assoc, hP0_prod]
      rw [h1]
      dsimp only [H, κ, D, α, β₀]
      field_simp [hb_pos.ne', hbd_pos.ne', (by positivity : (1 + v ^ 2) ≠ 0)]
      ring
    exact mul_left_cancel₀ hden1 hkey
  -- Completing-the-square helper for `λ ≤ R` when `0 ≤ λ` and `2 s λ < 1`.
  have hR_ge_of_lam (lam : ℝ) (hlam0 : 0 ≤ lam) (hd_pos : 0 < 0.707 * (1 - 2 * s * lam))
      (hchk : rowC * lam * r * (1 + s) ≤ (0.707 * (1 - 2 * s * lam)) * r ^ 2 / (4 * (s + 0.707 * (1 - 2 * s * lam)))) :
      lam ≤ R := by
    set d := 0.707 * (1 - 2 * s * lam)
    have hsd_pos : 0 < s + d := by linarith
    have h1 : (r / 2 + s * u) ^ 2 + s * d * u ^ 2 - rowC * lam * r * (1 + s) ≤ P₀ * (R - lam) / rowC := by
      have hsub : P₀ * (R - lam) / rowC =
          (r / 2 + s * u) ^ 2 + s * y - lam * (rowC * r * (1 + s) + s ^ 2 * y * (2 * rowC - y) / rowC) := by
        have hc0 : rowC ≠ 0 := by linarith
        field_simp [hc0]
        rw [mul_sub, hP0R, hP0_eq1]; ring
      rw [hsub]
      have hy_term : s * d * u ^ 2 ≤ s * y * (1 - 2 * s * lam) := by
        have h1' : 0 ≤ 1 - 2 * s * lam := by dsimp only [d] at hd_pos; linarith only [hd_pos]
        have heq1 : s * d * u ^ 2 = (s * (1 - 2 * s * lam)) * (0.707 * u ^ 2) := by dsimp only [d]; ring
        have heq2 : s * y * (1 - 2 * s * lam) = (s * (1 - 2 * s * lam)) * y := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left hy_707 (mul_nonneg hs0.le h1')
      have h2cy : (2 * rowC - y) / rowC ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h2' : lam * (s ^ 2 * y * (2 * rowC - y) / rowC) ≤ 2 * s ^ 2 * y * lam := by
        have hnn : 0 ≤ lam * (s ^ 2 * y) := by positivity
        have : lam * (s ^ 2 * y * (2 * rowC - y) / rowC) = (lam * (s ^ 2 * y)) * ((2 * rowC - y) / rowC) := by ring
        rw [this]; nlinarith only [hnn, h2cy]
      nlinarith only [hy_term, h2']
    have h2 : d * r ^ 2 / (4 * (s + d)) ≤ (r / 2 + s * u) ^ 2 + s * d * u ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hid : 4 * (s + d) * ((r / 2 + s * u) ^ 2 + s * d * u ^ 2) - d * r ^ 2 =
          s * (2 * (s + d) * u + r) ^ 2 := by ring
      nlinarith only [hid, hs0, sq_nonneg (2 * (s + d) * u + r)]
    have h3 : 0 ≤ P₀ * (R - lam) / rowC := by linarith only [h1, h2, hchk]
    have h4 : 0 ≤ P₀ * (R - lam) := by
      have := mul_nonneg h3 (by linarith : 0 ≤ rowC)
      rwa [div_mul_cancel₀ _ (by linarith : rowC ≠ 0)] at this
    nlinarith only [h4, hP0_pos]
  refine ⟨hb_pos, hR_nn, hHk_nn, ?_, ?_⟩
  · -- Range 1: `0.32 ≤ r < 1` => `0.061 * r ≤ R`.
    intro hr32
    refine hR_ge_of_lam (0.061 * r) (by positivity) ?_ ?_
    · have : r * s ≤ 1 / 4 := by dsimp only [s]; nlinarith [sq_nonneg (r - 1 / 2)]
      nlinarith
    · set d := 0.707 * (1 - 2 * s * (0.061 * r))
      have hrs : r * s ≤ 1 / 4 := by dsimp only [s]; nlinarith [sq_nonneg (r - 1 / 2)]
      have hd_ge : 0.685 ≤ d := by dsimp only [d]; nlinarith only [hrs]
      have hs_le : s ≤ 0.68 := by dsimp only [s]; linarith
      rw [le_div_iff₀ (by linarith)]
      have hmono : 4 * (0.061 : ℝ) * 1.2072 * (1 + s) * (s + d) ≤ d := by
        have hsd1 : 1 + s ≤ 1.68 := by linarith
        have hsd2 : s + d ≤ 0.68 + d := by linarith
        have hmul : (1 + s) * (s + d) ≤ 1.68 * (0.68 + d) :=
          mul_le_mul hsd1 hsd2 (by linarith) (by norm_num)
        linarith only [hd_ge, hmul]
      have hfactor : rowC * (0.061 * r) * r * (1 + s) * (4 * (s + d)) ≤ d * r ^ 2 := by
        have : rowC * (0.061 * r) * r * (1 + s) * (4 * (s + d)) =
            r ^ 2 * (4 * 0.061 * rowC * (1 + s) * (s + d)) := by ring
        rw [this]
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        have hc1 : 4 * 0.061 * rowC * (1 + s) * (s + d) ≤ d := by
          have : 0 ≤ (1 + s) * (s + d) := by positivity
          nlinarith only [hc_hi, hmono, this]
        nlinarith only [hr2, hc1]
      linarith only [hfactor]
  · -- Range 2: `0 < r ≤ 0.32` => `0.0421 * r / s ≤ R ∧ 0.145 ≤ R + H * κ`.
    intro hr32
    constructor
    · refine hR_ge_of_lam (0.0421 * r / s) (by positivity) ?_ ?_
      · have : 2 * s * (0.0421 * r / s) = 0.0842 * r := by field_simp [hs0.ne']; ring
        rw [this]; linarith
      · set d := 0.707 * (1 - 2 * s * (0.0421 * r / s))
        have hd_eq : d = 0.707 * (1 - 0.0842 * r) := by
          dsimp only [d]; congr 1; field_simp [hs0.ne']; ring
        have hd_pos : 0 < d := by rw [hd_eq]; linarith
        rw [le_div_iff₀ (by linarith)]
        -- Concave quadratic `q(r) = s*d - 4*(1.2072)*(0.0421)*(1+s)*(s+d) > 0` on `[0, 0.32]`.
        have hq : 0 < s * d - 4 * 1.2072 * 0.0421 * (1 + s) * (s + d) := by
          rw [hd_eq]; dsimp only [s]
          nlinarith only [hr0, hr32, mul_nonneg hr0.le (sub_nonneg.mpr hr32)]
        have hfac : rowC * (0.0421 * r / s) * r * (1 + s) * (4 * (s + d)) ≤ d * r ^ 2 := by
          have h1 : rowC * (0.0421 * r / s) * r * (1 + s) * (4 * (s + d)) =
              (r ^ 2 / s) * (4 * rowC * 0.0421 * (1 + s) * (s + d)) := by
            field_simp [hs0.ne']
          rw [h1]
          have h2 : 4 * rowC * 0.0421 * (1 + s) * (s + d) ≤ s * d := by
            have : 0 ≤ (1 + s) * (s + d) := by positivity
            nlinarith only [hc_hi, hq, this]
          have hr2s : 0 ≤ r ^ 2 / s := by positivity
          have h3 : (r ^ 2 / s) * (4 * rowC * 0.0421 * (1 + s) * (s + d)) ≤ (r ^ 2 / s) * (s * d) :=
            mul_le_mul_of_nonneg_left h2 hr2s
          have h4 : (r ^ 2 / s) * (s * d) = d * r ^ 2 := by field_simp [hs0.ne']
          linarith only [h3, h4]
        linarith only [hfac]
    · -- `0.145 ≤ R + H * κ` (`main.tex:736-745`).
      have hsplit : P₀ * (R + H * κ - 0.145) =
          s * y * (rowC - r * s * α - 0.145 * s * (2 * rowC - y)) +
          rowC * (r ^ 2 / 4 + r * s ^ 2 / 2 + r ^ 2 * s * u + s ^ 2 * u ^ 2 - 0.145 * rowC * r * (1 + s)) := by
        have hβ_sub : β₀ = rowC - y := by dsimp only [y]; ring
        have hα_sub : α = 1 / 2 - u := by dsimp only [u]; ring
        rw [mul_sub, mul_add, hP0R, hP0Hk, hP0_eq1, hβ_sub]
        have hs1' : 1 - s = r := by dsimp only [s]; ring
        linear_combination (rowC * r * s ^ 2) * hα_sub + (r * s * u * rowC) * hs1'
      have hterm1 : 0 ≤ s * y * (rowC - r * s * α - 0.145 * s * (2 * rowC - y)) := by
        have hinner : 0 ≤ rowC - r * s * α - 0.145 * s * (2 * rowC - y) := by
          have hrs : r * s ≤ 0.32 := by nlinarith only [hr0, hr32, hs0, hs1]
          have hrsa : r * s * α ≤ 0.32 := by nlinarith only [hrs, hα_nn, hα_le1]
          have h2cy : 0.145 * s * (2 * rowC - y) ≤ 0.145 * (2 * 1.2072) := by
            nlinarith only [hs0, hs1, hy_nn, hy_le_c, hc_lo, hc_hi]
          linarith only [hc_lo, hrsa, h2cy]
        exact mul_nonneg (mul_nonneg hs0.le hy_nn) hinner
      have hterm2 : 0 ≤ r ^ 2 / 4 + r * s ^ 2 / 2 + r ^ 2 * s * u + s ^ 2 * u ^ 2 - 0.145 * rowC * r * (1 + s) := by
        have hsq_u : r ^ 2 / 4 + r * s ^ 2 / 2 + r ^ 2 * s * u + s ^ 2 * u ^ 2 =
            (s * u + r ^ 2 / 2) ^ 2 + r * s * (2 - r + r ^ 2) / 4 := by
          dsimp only [s]; ring
        have hs_ge : 0.68 ≤ s := by dsimp only [s]; linarith
        have hpoly_ge : 1.75 ≤ 2 - r + r ^ 2 := by nlinarith only [sq_nonneg (r - 1 / 2)]
        have hrem : 0 ≤ s * (2 - r + r ^ 2) / 4 - 0.145 * rowC * (1 + s) := by
          have h1 : 1.75 * s ≤ s * (2 - r + r ^ 2) := by nlinarith only [hs0, hpoly_ge]
          have h2 : 4 * 0.145 * rowC * (1 + s) ≤ 4 * 0.145 * 1.2072 * (1 + s) := by
            nlinarith only [hc_hi, hs0]
          linarith only [h1, h2, hs_ge]
        nlinarith only [hsq_u, sq_nonneg (s * u + r ^ 2 / 2), hr0, hrem]
      have hpos_tot : 0 ≤ P₀ * (R + H * κ - 0.145) := by
        rw [hsplit]; nlinarith only [hterm1, hterm2, hc_lo]
      nlinarith only [hpos_tot, hP0_pos]

/-! ### 4. Operator-level Lemma `lem:row-product` (`a22886` §2 `eq:row-product`) -/

private theorem prod_ket_orthonorm {a0 a1 : Fin 2 → ℂ} {b0 b1 b2 : LocalVec}
    (ha : ∀ i j : Fin 2, star (if i = 0 then a0 else a1) ⬝ᵥ (if j = 0 then a0 else a1) = if i = j then 1 else 0)
    (hb : ∀ i j : Fin 3, star (match i with | 0 => b0 | 1 => b1 | 2 => b2) ⬝ᵥ
      (match j with | 0 => b0 | 1 => b1 | 2 => b2) = if i = j then 1 else 0) :
    let U : Two := Matrix.of fun (p q : Fin 2 × Fin 3) =>
      star ((if q.1 = 0 then a0 else a1) p.1) * (match q.2 with | 0 => b0 | 1 => b1 | 2 => b2) p.2
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have h1 : Uᴴ * U = 1 := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
      star_mul', star_star]
    have hfact : ∑ x : Fin 2, ∑ y : Fin 3,
        (if i1 = 0 then a0 else a1) x *
          star ((match j1 with | 0 => b0 | 1 => b1 | 2 => b2) y) *
          (star ((if i2 = 0 then a0 else a1) x) *
            (match j2 with | 0 => b0 | 1 => b1 | 2 => b2) y) =
        (star (star (if i1 = 0 then a0 else a1)) ⬝ᵥ star (if i2 = 0 then a0 else a1)) *
        (star (match j1 with | 0 => b0 | 1 => b1 | 2 => b2) ⬝ᵥ
          (match j2 with | 0 => b0 | 1 => b1 | 2 => b2)) := by
      simp only [dotProduct, Pi.star_apply, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hfact]
    have ha_star : star (star (if i1 = 0 then a0 else a1)) ⬝ᵥ star (if i2 = 0 then a0 else a1) =
        if i1 = i2 then 1 else 0 := by
      have hs := congrArg star (ha i1 i2)
      have hlhs : star (star (if i1 = 0 then a0 else a1) ⬝ᵥ (if i2 = 0 then a0 else a1)) =
          star (star (if i1 = 0 then a0 else a1)) ⬝ᵥ star (if i2 = 0 then a0 else a1) := by
        simp [dotProduct, star_mul']
      rw [hlhs] at hs
      by_cases h : i1 = i2 <;> simp [h] at hs ⊢ <;> exact hs
    rw [ha_star, hb j1 j2, one_apply]
    by_cases hi : i1 = i2 <;> by_cases hj : j1 = j2 <;> simp [hi, hj]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Schmidt `2 × 3` pure-state partial-transpose bound (`eq:pure` for `2 × 3`):
if `0 ≤ P' ≤ 1` and `tr P' ≤ 2` on `ℂ² ⊗ ℂ³`, and `ψ = s0 (a0 ⊗ b0) + s1 (a1 ⊗ b1)` with
orthonormal `{a0, a1}` and `{b0, b1}` and `s0 ≥ s1 ≥ 0`, `s0² + s1² = 1`, then
`energy (rev P') ψ ≤ s0² + s0 * s1 ≤ 1 + s0² / 4`. -/
theorem two_row_schmidt_pt_bound {P' : Two} (hP_psd : P'.PosSemidef) (hP_le1 : (1 - P').PosSemidef)
    (hP_tr : P'.trace.re ≤ 2)
    {a0 a1 : Fin 2 → ℂ} {b0 b1 : LocalVec} {s0 s1 : ℝ}
    (ha0 : star a0 ⬝ᵥ a0 = 1) (ha1 : star a1 ⬝ᵥ a1 = 1) (ha01 : star a0 ⬝ᵥ a1 = 0)
    (hb0 : star b0 ⬝ᵥ b0 = 1) (hb1 : star b1 ⬝ᵥ b1 = 1) (hb01 : star b0 ⬝ᵥ b1 = 0)
    (hs1 : 0 ≤ s1) (hs10 : s1 ≤ s0) (hsum : s0 ^ 2 + s1 ^ 2 = 1) :
    let ψ : PlaneVec := fun q => (s0 : ℂ) * (a0 q.1 * b0 q.2) + (s1 : ℂ) * (a1 q.1 * b1 q.2)
    energy (rev P') ψ ≤ s0 ^ 2 + s0 * s1 ∧ s0 ^ 2 + s0 * s1 ≤ 1 + s0 ^ 2 / 4 := by
  intro ψ
  have hs0 : 0 ≤ s0 := hs1.trans hs10
  have hquarter : s0 ^ 2 + s0 * s1 ≤ 1 + s0 ^ 2 / 4 := by
    nlinarith only [hsum, sq_nonneg (s0 / 2 - s1)]
  refine ⟨?_, hquarter⟩
  -- Complete `{b0, b1}` to an orthonormal basis `{b0, b1, b2}` of `ℂ³` using `Schmidt.normalized_rows`.
  have ha10 : star a1 ⬝ᵥ a0 = 0 := by
    have := congrArg star ha01
    simpa [dotProduct, star_sum, star_mul', mul_comm] using this
  have hb10 : star b1 ⬝ᵥ b0 = 0 := by
    have := congrArg star hb01
    simpa [dotProduct, star_sum, star_mul', mul_comm] using this
  let rawB : Tri → LocalVec := fun i => match i with | 0 => b0 | 1 => b1 | 2 => 0
  have horthB : OrthRows rawB := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [rawB, ip]
  obtain ⟨fB, hfB_iso, hfB_eq⟩ := Schmidt.normalized_rows rawB horthB
  have hfb0 : fB 0 = b0 := by
    have h1 : weight b0 = 1 := by
      have h := ip_weight b0; change star b0 ⬝ᵥ b0 = _ at h; rw [hb0] at h
      exact_mod_cast h.symm
    have h := hfB_eq 0
    simpa [rawB, h1] using h.symm
  have hfb1 : fB 1 = b1 := by
    have h1 : weight b1 = 1 := by
      have h := ip_weight b1; change star b1 ⬝ᵥ b1 = _ at h; rw [hb1] at h
      exact_mod_cast h.symm
    have h := hfB_eq 1
    simpa [rawB, h1] using h.symm
  let b2 : LocalVec := fB 2
  have ha_all : ∀ i j : Fin 2, star (if i = 0 then a0 else a1) ⬝ᵥ (if j = 0 then a0 else a1) =
      if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ha0, ha1, ha01, ha10]
  have hb_all : ∀ i j : Fin 3, star (match i with | 0 => b0 | 1 => b1 | 2 => b2) ⬝ᵥ
      (match j with | 0 => b0 | 1 => b1 | 2 => b2) = if i = j then 1 else 0 := by
    intro i j
    have hm (k : Fin 3) : (match k with | 0 => b0 | 1 => b1 | 2 => b2) = fB k := by
      fin_cases k <;> simp [hfb0, hfb1, b2]
    rw [hm i, hm j]; simpa [ip] using hfB_iso i j
  let U : Two := Matrix.of fun (p q : Fin 2 × Fin 3) =>
    star ((if q.1 = 0 then a0 else a1) p.1) * (match q.2 with | 0 => b0 | 1 => b1 | 2 => b2) p.2
  obtain ⟨hU1, hU2⟩ := prod_ket_orthonorm ha_all hb_all
  -- Define `u_{ij} = star a_i ⊗ b_j = U.col (i, j)` and `x_{ij} = energy P' u_{ij}`.
  let uvec (i : Fin 2) (j : Fin 3) : PlaneVec := U.col (i, j)
  let xval (i : Fin 2) (j : Fin 3) : ℝ := energy P' (uvec i j)
  have hx_nn (i : Fin 2) (j : Fin 3) : 0 ≤ xval i j := energy_nonneg hP_psd _
  have hx_le1 (i : Fin 2) (j : Fin 3) : xval i j ≤ 1 := by
    have h1 := energy_nonneg hP_le1 (uvec i j)
    have hunit : star (uvec i j) ⬝ᵥ uvec i j = 1 := by
      have := congrArg (fun M : Two => M (i, j) (i, j)) hU1
      simpa [uvec, U, Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct,
        Pi.star_apply, one_apply] using this
    have he : energy (1 - P') (uvec i j) = 1 - xval i j := by
      simp [energy, sub_mulVec, one_mulVec, dotProduct_sub, hunit, xval]
    linarith only [h1, he]
  have hx_sum : ∑ p : Fin 2 × Fin 3, xval p.1 p.2 = P'.trace.re := by
    have htr : (Uᴴ * P' * U).trace.re = P'.trace.re := by
      rw [trace_mul_cycle, hU2, Matrix.one_mul]
    rw [← htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [xval, energy, uvec]
    congr 1
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, mulVec,
      Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hx_four : xval 0 0 + xval 1 1 + xval 1 0 + xval 0 1 ≤ 2 := by
    have hsum6 : ∑ p : Fin 2 × Fin 3, xval p.1 p.2 =
        xval 0 0 + xval 0 1 + xval 0 2 + (xval 1 0 + xval 1 1 + xval 1 2) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    linarith only [hP_tr, hx_sum, hsum6, hx_nn 0 2, hx_nn 1 2]
  -- Expand `energy (rev P') ψ = s0² xval 0 0 + s1² xval 1 1 + 2 s0 s1 Re ⟨uvec 1 0, P' *ᵥ uvec 0 1⟩`.
  have hrev_pair (x1 x2 : Fin 2 → ℂ) (y1 y2 : LocalVec) :
      star (fun q : Fin 2 × Fin 3 => x1 q.1 * y1 q.2) ⬝ᵥ
        (rev P' *ᵥ fun q : Fin 2 × Fin 3 => x2 q.1 * y2 q.2) =
      star (fun q : Fin 2 × Fin 3 => star (x2 q.1) * y1 q.2) ⬝ᵥ
        (P' *ᵥ fun q : Fin 2 × Fin 3 => star (x1 q.1) * y2 q.2) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_mul', star_star,
      Fintype.sum_prod_type, Finset.mul_sum, rev_apply]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  let p0 : PlaneVec := fun q => a0 q.1 * b0 q.2
  let p1 : PlaneVec := fun q => a1 q.1 * b1 q.2
  have hψ_eq : ψ = (s0 : ℂ) • p0 + (s1 : ℂ) • p1 := by
    ext q; simp [ψ, p0, p1]
  have hrev_herm : (rev P').IsHermitian := rev_herm hP_psd.1
  have hexpand : energy (rev P') ψ =
      s0 ^ 2 * xval 0 0 + s1 ^ 2 * xval 1 1 +
      2 * s0 * s1 * (star (uvec 1 0) ⬝ᵥ (P' *ᵥ uvec 0 1)).re := by
    have hu00 : uvec 0 0 = fun q => star (a0 q.1) * b0 q.2 := by ext ⟨r, c⟩; simp [uvec, U, col_apply]
    have hu11 : uvec 1 1 = fun q => star (a1 q.1) * b1 q.2 := by ext ⟨r, c⟩; simp [uvec, U, col_apply]
    have hu10 : uvec 1 0 = fun q => star (a1 q.1) * b0 q.2 := by ext ⟨r, c⟩; simp [uvec, U, col_apply]
    have hu01 : uvec 0 1 = fun q => star (a0 q.1) * b1 q.2 := by ext ⟨r, c⟩; simp [uvec, U, col_apply]
    have h00 : star p0 ⬝ᵥ (rev P' *ᵥ p0) = star (uvec 0 0) ⬝ᵥ (P' *ᵥ uvec 0 0) := by
      rw [hu00]; exact hrev_pair a0 a0 b0 b0
    have h11 : star p1 ⬝ᵥ (rev P' *ᵥ p1) = star (uvec 1 1) ⬝ᵥ (P' *ᵥ uvec 1 1) := by
      rw [hu11]; exact hrev_pair a1 a1 b1 b1
    have h01 : star p0 ⬝ᵥ (rev P' *ᵥ p1) = star (uvec 1 0) ⬝ᵥ (P' *ᵥ uvec 0 1) := by
      rw [hu10, hu01]; exact hrev_pair a0 a1 b0 b1
    have h10 : star p1 ⬝ᵥ (rev P' *ᵥ p0) = star (star p0 ⬝ᵥ (rev P' *ᵥ p1)) := by
      conv_rhs => rw [star_dotProduct, star_star, star_mulVec, hrev_herm.eq]
      rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    dsimp only [energy, xval]
    rw [hψ_eq, mulVec_add, mulVec_smul, mulVec_smul, star_add, star_smul, star_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      h00, h11, h10, h01]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  -- Elementary bound `2 Re ⟨uvec 1 0, P' *ᵥ uvec 0 1⟩ ≤ xval 1 0 + xval 0 1` from `energy P' (uvec 1 0 - uvec 0 1) ≥ 0`!
  have hcross : 2 * (star (uvec 1 0) ⬝ᵥ (P' *ᵥ uvec 0 1)).re ≤ xval 1 0 + xval 0 1 := by
    have hnn := energy_nonneg hP_psd (uvec 1 0 - uvec 0 1)
    have hsym : star (uvec 0 1) ⬝ᵥ (P' *ᵥ uvec 1 0) = star (star (uvec 1 0) ⬝ᵥ (P' *ᵥ uvec 0 1)) := by
      conv_rhs => rw [star_dotProduct, star_star, star_mulVec, hP_psd.1.eq]
      rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    dsimp only [energy, xval] at hnn ⊢
    rw [mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym] at hnn
    simp only [Complex.sub_re, Complex.star_def, Complex.conj_re] at hnn
    linarith only [hnn]
  -- Finish by splitting on `t = xval 1 0 + xval 0 1 ≤ 1` vs `1 ≤ t`.
  set t := xval 1 0 + xval 0 1
  have hbound : s0 ^ 2 * xval 0 0 + s1 ^ 2 * xval 1 1 + s0 * s1 * t ≤ s0 ^ 2 + s0 * s1 := by
    by_cases ht1 : t ≤ 1
    · have h1 : (s0 ^ 2 - s1 ^ 2) * xval 0 0 ≤ s0 ^ 2 - s1 ^ 2 := by
        have hsd : 0 ≤ s0 ^ 2 - s1 ^ 2 := by nlinarith only [hs1, hs10]
        nlinarith only [hsd, hx_le1 0 0]
      have h2 : s1 ^ 2 * (xval 0 0 + xval 1 1) ≤ s1 ^ 2 * (2 - t) := by
        have hs12 : 0 ≤ s1 ^ 2 := sq_nonneg s1
        have hx2 : xval 0 0 + xval 1 1 ≤ 2 - t := by linarith only [hx_four]
        exact mul_le_mul_of_nonneg_left hx2 hs12
      have h3 : (s0 * s1 - s1 ^ 2) * t ≤ s0 * s1 - s1 ^ 2 := by
        have hd : 0 ≤ s0 * s1 - s1 ^ 2 := by nlinarith only [hs1, hs10]
        nlinarith only [hd, ht1]
      linarith only [h1, h2, h3]
    · push Not at ht1
      have h1 : s0 ^ 2 * xval 0 0 + s1 ^ 2 * xval 1 1 ≤ s0 ^ 2 * (xval 0 0 + xval 1 1) := by
        have hsd : 0 ≤ s0 ^ 2 - s1 ^ 2 := by nlinarith only [hs1, hs10]
        nlinarith only [hsd, hx_nn 1 1]
      have h2 : s0 ^ 2 * (xval 0 0 + xval 1 1) ≤ s0 ^ 2 * (2 - t) := by
        have hs02 : 0 ≤ s0 ^ 2 := sq_nonneg s0
        have hx2 : xval 0 0 + xval 1 1 ≤ 2 - t := by linarith only [hx_four]
        exact mul_le_mul_of_nonneg_left hx2 hs02
      have h3 : s0 ^ 2 * (2 - t) + s0 * s1 * t ≤ s0 ^ 2 + s0 * s1 := by
        have hd : 0 ≤ s0 * (s0 - s1) := by nlinarith only [hs0, hs10]
        nlinarith only [hd, ht1]
      linarith only [h1, h2, h3]
  have h2s : 0 ≤ s0 * s1 := mul_nonneg hs0 hs1
  nlinarith only [hexpand, hcross, hbound, h2s]

/-- `2 × 3` Schmidt decomposition of a unit vector `ψ : Fin 2 × Fin 3 → ℂ`. -/
theorem schmidt_two_three (ψ : PlaneVec) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (a0 a1 : Fin 2 → ℂ) (b0 b1 : LocalVec) (s0 s1 : ℝ),
      star a0 ⬝ᵥ a0 = 1 ∧ star a1 ⬝ᵥ a1 = 1 ∧ star a0 ⬝ᵥ a1 = 0 ∧
      star b0 ⬝ᵥ b0 = 1 ∧ star b1 ⬝ᵥ b1 = 1 ∧ star b0 ⬝ᵥ b1 = 0 ∧
      0 ≤ s1 ∧ s1 ≤ s0 ∧ s0 ^ 2 + s1 ^ 2 = 1 ∧
      ψ = fun q => (s0 : ℂ) * (a0 q.1 * b0 q.2) + (s1 : ℂ) * (a1 q.1 * b1 q.2) := by
  -- Form the `2 × 3` matrix `M_{ij} = ψ (i, j)` and diagonalize `M * Mᴴ` (`2 × 2` PSD!).
  let M : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun i j => ψ (i, j)
  let G : Matrix (Fin 2) (Fin 2) ℂ := M * Mᴴ
  have hG_psd : G.PosSemidef := by
    have : G = (Mᴴ)ᴴ * Mᴴ := by simp [G]
    rw [this]; exact posSemidef_conjTranspose_mul_self Mᴴ
  let ev := hG_psd.1.eigenvalues
  let U : Matrix (Fin 2) (Fin 2) ℂ := hG_psd.1.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using hG_psd.1.eigenvectorUnitary.property.1
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using hG_psd.1.eigenvectorUnitary.property.2
  have htrG : ev 0 + ev 1 = 1 := by
    have hraw := hG_psd.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    have ht := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.trace.re) hraw
    rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum] at ht
    have htrM : G.trace = 1 := by
      have : G.trace = star ψ ⬝ᵥ ψ := by
        simp only [G, M, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
          dotProduct, Pi.star_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [this, hψ]
    rw [htrM, Complex.one_re, Fin.sum_univ_two] at ht
    simpa [ev] using ht.symm
  -- Pick `i0, i1 : Fin 2` with `ev i1 ≤ ev i0` and `i0 ≠ i1`.
  obtain ⟨i0, i1, hne, hge⟩ : ∃ i0 i1 : Fin 2, i0 ≠ i1 ∧ ev i1 ≤ ev i0 := by
    by_cases h : ev 1 ≤ ev 0
    · exact ⟨0, 1, by decide, h⟩
    · exact ⟨1, 0, by decide, le_of_not_ge h⟩
  have hev0 : 0 ≤ ev i0 := hG_psd.eigenvalues_nonneg i0
  have hev1 : 0 ≤ ev i1 := hG_psd.eigenvalues_nonneg i1
  have hsum_ev : ev i0 + ev i1 = 1 := by
    fin_cases i0 <;> fin_cases i1 <;> simp_all
    all_goals linarith
  let s0 : ℝ := Real.sqrt (ev i0)
  let s1 : ℝ := Real.sqrt (ev i1)
  have hs0_sq : s0 ^ 2 = ev i0 := Real.sq_sqrt hev0
  have hs1_sq : s1 ^ 2 = ev i1 := Real.sq_sqrt hev1
  have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs10 : s1 ≤ s0 := Real.sqrt_le_sqrt hge
  let a0 : Fin 2 → ℂ := U.col i0
  let a1 : Fin 2 → ℂ := U.col i1
  have ha_dot (k l : Fin 2) : star (U.col k) ⬝ᵥ U.col l = if k = l then 1 else 0 := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A k l) hU1
    simpa [Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, one_apply] using this
  have ha0 : star a0 ⬝ᵥ a0 = 1 := by simpa [a0] using ha_dot i0 i0
  have ha1 : star a1 ⬝ᵥ a1 = 1 := by simpa [a1] using ha_dot i1 i1
  have ha01 : star a0 ⬝ᵥ a1 = 0 := by simpa [a0, a1, hne] using ha_dot i0 i1
  -- Right vectors `w_k = Mᵀ *ᵥ star (U.col k)` satisfy `star w_k ⬝ᵥ w_l = (Uᴴ * G * U)_{k l} = ev k * δ_{kl}`!
  let w (k : Fin 2) : LocalVec := Mᵀ *ᵥ star (U.col k)
  have hw_dot (k l : Fin 2) : star (w k) ⬝ᵥ w l = if k = l then (ev k : ℂ) else 0 := by
    have hraw := hG_psd.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    have hkl := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A l k) hraw
    have hstar : star (w k) ⬝ᵥ w l = (Uᴴ * G * U) l k := by
      simp only [w, G, dotProduct, mulVec, transpose_apply, Pi.star_apply, Matrix.mul_apply,
        conjTranspose_apply, col_apply, star_sum, star_mul', star_star]
      have hlhs : ∑ j : Fin 3,
          (∑ p : Fin 2, star (M p j) * U p k) * (∑ q : Fin 2, M q j * star (U q l)) =
          ∑ q : Fin 2, ∑ p : Fin 2, ∑ j : Fin 3,
            star (U q l) * M q j * star (M p j) * U p k := by
        calc ∑ j : Fin 3, (∑ p : Fin 2, star (M p j) * U p k) * (∑ q : Fin 2, M q j * star (U q l))
            = ∑ j : Fin 3, ∑ q : Fin 2, ∑ p : Fin 2,
                star (U q l) * M q j * star (M p j) * U p k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ q : Fin 2, ∑ j : Fin 3, ∑ p : Fin 2,
                star (U q l) * M q j * star (M p j) * U p k := Finset.sum_comm
          _ = ∑ q : Fin 2, ∑ p : Fin 2, ∑ j : Fin 3,
                star (U q l) * M q j * star (M p j) * U p k :=
              Finset.sum_congr rfl fun q _ => Finset.sum_comm
      have hrhs : ∑ p : Fin 2, (∑ q : Fin 2, star (U q l) * ∑ j : Fin 3, M q j * star (M p j)) * U p k =
          ∑ q : Fin 2, ∑ p : Fin 2, ∑ j : Fin 3,
            star (U q l) * M q j * star (M p j) * U p k := by
        calc ∑ p : Fin 2, (∑ q : Fin 2, star (U q l) * ∑ j : Fin 3, M q j * star (M p j)) * U p k
            = ∑ p : Fin 2, ∑ q : Fin 2, ∑ j : Fin 3,
                star (U q l) * M q j * star (M p j) * U p k := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ q : Fin 2, ∑ p : Fin 2, ∑ j : Fin 3,
                star (U q l) * M q j * star (M p j) * U p k := Finset.sum_comm
      exact hlhs.trans hrhs.symm
    rw [hstar, hkl, diagonal_apply]
    by_cases h : l = k
    · subst h; simp [ev]
    · simp [h, Ne.symm h]
  have hs0_pos : 0 < s0 := by
    have : 0 < ev i0 := by nlinarith only [hge, hsum_ev]
    exact Real.sqrt_pos.mpr this
  let b0 : LocalVec := (s0⁻¹ : ℝ) • w i0
  have hb0 : star b0 ⬝ᵥ b0 = 1 := by
    simp only [b0, star_smul, smul_dotProduct, dotProduct_smul, hw_dot i0 i0, ↓reduceIte,
      Complex.real_smul, star_trivial]
    have : ((s0⁻¹ : ℝ) : ℂ) * (((s0⁻¹ : ℝ) : ℂ) * (ev i0 : ℂ)) = (((s0⁻¹) ^ 2 * ev i0 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, inv_pow, hs0_sq, inv_mul_cancel₀ (by nlinarith : ev i0 ≠ 0), Complex.ofReal_one]
  -- Pick `b1` orthogonal to `b0` with `s1 • b1 = w i1`!
  have hb1_ex : ∃ b1 : LocalVec, star b1 ⬝ᵥ b1 = 1 ∧ star b0 ⬝ᵥ b1 = 0 ∧
      (s1 : ℂ) • b1 = w i1 := by
    by_cases hs1_zero : s1 = 0
    · -- Complete `{b0}` to an orthonormal triple using `Schmidt.normalized_rows`!
      let raw : Tri → LocalVec := fun t => if t = 0 then b0 else 0
      have ho : OrthRows raw := fun t1 t2 ht => by
        fin_cases t1 <;> fin_cases t2 <;> simp_all [raw, ip]
      obtain ⟨f, hf_iso, hf_eq⟩ := Schmidt.normalized_rows raw ho
      have hf0 : f 0 = b0 := by
        have h1 : weight b0 = 1 := by
          have h := ip_weight b0; change star b0 ⬝ᵥ b0 = _ at h; rw [hb0] at h
          exact_mod_cast h.symm
        have h := hf_eq 0
        simpa [raw, h1] using h.symm
      have hw1_zero : w i1 = 0 := by
        apply dotProduct_star_self_eq_zero.mp
        rw [hw_dot i1 i1, if_pos rfl, ← hs1_sq, hs1_zero]; simp
      refine ⟨f 1, by simpa [ip] using hf_iso 1 1,
        by rw [← hf0]; simpa [ip] using hf_iso 0 1, by simp [hs1_zero, hw1_zero]⟩
    · have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs1_zero)
      let b1 : LocalVec := (s1⁻¹ : ℝ) • w i1
      refine ⟨b1, ?_, ?_, ?_⟩
      · simp only [b1, star_smul, smul_dotProduct, dotProduct_smul, hw_dot i1 i1, ↓reduceIte,
          Complex.real_smul, star_trivial]
        have : ((s1⁻¹ : ℝ) : ℂ) * (((s1⁻¹ : ℝ) : ℂ) * (ev i1 : ℂ)) = (((s1⁻¹) ^ 2 * ev i1 : ℝ) : ℂ) := by
          push_cast; ring
        have hev1_pos : 0 < ev i1 := by rw [← hs1_sq]; positivity
        rw [this, inv_pow, hs1_sq, inv_mul_cancel₀ hev1_pos.ne', Complex.ofReal_one]
      · simp only [b0, b1, star_smul, smul_dotProduct, dotProduct_smul, hw_dot i0 i1, if_neg hne,
          smul_zero]
      · ext t
        simp only [b1, Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul, mul_inv_cancel₀ hs1_pos.ne', Complex.ofReal_one, one_mul]
  obtain ⟨b1, hb1, hb01, hs1b1⟩ := hb1_ex
  have hs0b0 : (s0 : ℂ) • b0 = w i0 := by
    ext t
    simp only [b0, Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hs0_pos.ne', Complex.ofReal_one, one_mul]
  refine ⟨a0, a1, b0, b1, s0, s1, ha0, ha1, ha01, hb0, hb1, hb01, hs1_nn, hs10,
    by rw [hs0_sq, hs1_sq, hsum_ev], ?_⟩
  ext ⟨r, c⟩
  -- `U * Uᴴ = 1` gives `M = U * (Uᴴ * M) = a0 ⊗ (w i0) + a1 ⊗ (w i1)`!
  have hreconst : (U * (Uᴴ * M)) r c = M r c := by
    rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [show ψ (r, c) = M r c from rfl, ← hreconst]
  have hsum2 : (U * (Uᴴ * M)) r c = U r i0 * (Uᴴ * M) i0 c + U r i1 * (Uᴴ * M) i1 c := by
    simp only [Matrix.mul_apply]
    fin_cases i0 <;> fin_cases i1 <;> simp_all [Fin.sum_univ_two]
    all_goals ring
  rw [hsum2]
  have hwk (k : Fin 2) : (Uᴴ * M) k c = w k c := by
    simp only [w, Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, transpose_apply,
      col_apply, Pi.star_apply, mul_comm]
  rw [hwk i0, hwk i1, ← hs0b0, ← hs1b1]
  simp only [a0, a1, col_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `a22886` Lemma `lem:row-product` (lower bound core): for any `2 × 3` block-positive `C0`
and rank-two orthogonal projection `P'` (`P'ᴴ = P'`, `P' * P' = P'`, `P'.trace.re = 2`),
there exist unit vectors `x : Fin 2 → ℂ`, `y : Fin 3 → ℂ` with
`4 * ((C0 * P').trace.re - C0.trace.re) ≤ energy C0 (fun q => x q.1 * y q.2)`. -/
theorem lem_row_product_lower {C0 P' : Two} (hC0 : BlockPos23 C0)
    (hP_herm : P'.IsHermitian) (hP_idem : P' * P' = P') (hP_tr : P'.trace.re = 2) :
    ∃ (x : Fin 2 → ℂ) (y : LocalVec), star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      4 * ((C0 * P').trace.re - C0.trace.re) ≤ energy C0 (fun q => x q.1 * y q.2) := by
  by_cases hle : (C0 * P').trace.re ≤ C0.trace.re
  · refine ⟨Pi.single 0 1, Pi.single 0 1, by simp [dotProduct, Pi.single_apply],
      by simp [dotProduct, Pi.single_apply], ?_⟩
    have hnn := hC0.2 (Pi.single 0 1) (Pi.single 0 1)
    linarith only [hle, hnn]
  push Not at hle
  -- `P'` is a projection so `0 ≤ P' ≤ 1`.
  have hP_psd : P'.PosSemidef := by
    have : P' = P'ᴴ * P' := by rw [hP_herm.eq, hP_idem]
    rw [this]; exact posSemidef_conjTranspose_mul_self P'
  have hP_le1 : (1 - P').PosSemidef := by
    have : 1 - P' = (1 - P')ᴴ * (1 - P') := by
      rw [conjTranspose_sub, conjTranspose_one, hP_herm.eq, sub_mul, mul_sub, mul_sub,
        Matrix.one_mul, Matrix.mul_one, hP_idem]
      ext i j; simp
    rw [this]; exact posSemidef_conjTranspose_mul_self (1 - P')
  -- Decompose `C0 = A + rev B` with `A, B ≥ 0` by Woronowicz's theorem (`decomposable_two_three`).
  obtain ⟨A, B, hA, hB, hC0_eq⟩ := decomposable_two_three hC0
  -- Diagonalize `B`: `B = ∑ k, b_k • mark (ψ_k)`.
  let b := hB.1.eigenvalues
  let UB : Two := hB.1.eigenvectorUnitary
  have hUB1 : UBᴴ * UB = 1 := by
    simpa [UB, star_eq_conjTranspose] using hB.1.eigenvectorUnitary.property.1
  have hUB2 : UB * UBᴴ = 1 := by
    simpa [UB, star_eq_conjTranspose] using hB.1.eigenvectorUnitary.property.2
  let ψ (k : Fin 2 × Fin 3) : PlaneVec := UB.col k
  have hψ_unit (k : Fin 2 × Fin 3) : star (ψ k) ⬝ᵥ ψ k = 1 := by
    have := congrArg (fun M : Two => M k k) hUB1
    simpa [ψ, Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, one_apply] using this
  have hB_eq : B = ∑ k : Fin 2 × Fin 3, b k • mark (ψ k) := by
    have hspec := hB.1.spectral_theorem
    ext p q
    have := congrArg (fun M : Two => M p q) hspec
    simpa [b, UB, ψ, mark, vecMulVec_apply, col_apply, Matrix.mul_apply, diagonal_apply,
      conjTranspose_apply, Matrix.sum_apply, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using this
  let d (k : Fin 2 × Fin 3) : ℝ := energy (rev P') (ψ k)
  -- `∑ d_k² ≤ tr((rev P')²) = tr(P'²) = tr(P') = 2`.
  have hd_sq_sum : ∑ k : Fin 2 × Fin 3, d k ^ 2 ≤ 2 := by
    let R : Two := UBᴴ * rev P' * UB
    have hR_herm : R.IsHermitian := by
      dsimp only [R]
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (rev_herm hP_herm).eq, Matrix.mul_assoc]
    have hR_diag (k : Fin 2 × Fin 3) : (R k k).re = d k := by
      dsimp only [R, d, energy, ψ]
      congr 1
      simp only [Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hR_tr2 : (R * R).trace.re = 2 := by
      have h1 : (R * R).trace = (rev P' * rev P').trace := by
        dsimp only [R]
        calc (UBᴴ * rev P' * UB * (UBᴴ * rev P' * UB)).trace
            = (UBᴴ * (rev P' * (UB * UBᴴ) * rev P') * UB).trace := by simp only [Matrix.mul_assoc]
          _ = (UBᴴ * (rev P' * rev P') * UB).trace := by rw [hUB2, Matrix.mul_one]
          _ = (rev P' * rev P').trace := by rw [trace_mul_cycle, hUB2, Matrix.one_mul]
      have h2 : (rev P' * rev P').trace = (P' * P').trace := by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, rev_apply]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [h1, h2, hP_idem, hP_tr]
    have hle_tr : ∑ k : Fin 2 × Fin 3, d k ^ 2 ≤ (R * R).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [diag_apply, Matrix.mul_apply, Complex.re_sum]
      have hterm_nn (j : Fin 2 × Fin 3) : 0 ≤ (R k j * R j k).re := by
        have hjk : R j k = star (R k j) := by
          have := hR_herm.apply j k; simpa [conjTranspose_apply] using this.symm
        rw [hjk, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        positivity
      have hkk : d k ^ 2 ≤ (R k k * R k k).re := by
        have hkk_eq : R k k = ((R k k).re : ℂ) := by
          have h0 : (R k k).im = 0 := by
            have := congrArg Complex.im (hR_herm.apply k k)
            simp only [Complex.star_def, Complex.conj_im] at this
            linarith
          exact Complex.ext rfl h0
        rw [← hR_diag k]
        conv_rhs => rw [hkk_eq]
        simp [sq]
      exact hkk.trans (Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ k))
    linarith only [hle_tr, hR_tr2]
  -- Expand `(C0 * P').trace.re - C0.trace.re ≤ ∑ k, b k * (d k - 1)`.
  have hA_le : (A * P').trace.re ≤ A.trace.re := by
    have hdiff : A.trace.re - (A * P').trace.re = (A * (1 - P')).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re]
    have hnn : 0 ≤ (A * (1 - P')).trace.re := by
      -- Spectral decomposition of `A ≥ 0` paired with `1 - P' ≥ 0`!
      let eA := hA.1.eigenvalues
      let UA : Two := hA.1.eigenvectorUnitary
      have hA_eq : A = ∑ k : Fin 2 × Fin 3, eA k • mark (UA.col k) := by
        have hspec := hA.1.spectral_theorem
        ext p q
        have := congrArg (fun M : Two => M p q) hspec
        simpa [eA, UA, mark, vecMulVec_apply, col_apply, Matrix.mul_apply, diagonal_apply,
          conjTranspose_apply, Matrix.sum_apply, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using this
      have h1 : (A * (1 - P')).trace.re = dualEval (1 - P') A := by
        change _ = ((1 - P') * A).trace.re; rw [Matrix.trace_mul_comm]
      rw [h1, hA_eq, map_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [map_smul, smul_eq_mul, eval_mark]
      exact mul_nonneg (hA.eigenvalues_nonneg k) (energy_nonneg hP_le1 _)
    linarith only [hdiff, hnn]
  have hB_diff : (rev B * P').trace.re - (rev B).trace.re = ∑ k : Fin 2 × Fin 3, b k * (d k - 1) := by
    have h1 : (rev B * P').trace.re = dualEval (rev P') B := by
      have : (rev B * P').trace.re = dualEval P' (rev B) := by
        change _ = (P' * rev B).trace.re; rw [Matrix.trace_mul_comm]
      rw [this, dualEval_rev]
    have h2 : (rev B).trace.re = dualEval (1 : Two) B := by
      change (rev B).trace.re = (1 * B).trace.re; rw [Matrix.one_mul, trace_rev]
    rw [h1, h2, hB_eq, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, eval_mark, eval_mark]
    have h1k : energy (1 : Two) (ψ k) = 1 := by
      simp [energy, one_mulVec, hψ_unit k]
    rw [h1k]; dsimp only [d]; ring
  have hsum_pos : (C0 * P').trace.re - C0.trace.re ≤ ∑ k : Fin 2 × Fin 3, b k * (d k - 1) := by
    rw [hC0_eq, Matrix.add_mul, trace_add, trace_add, Complex.add_re, Complex.add_re]
    linarith only [hA_le, hB_diff]
  -- There exists an index `k0` with `1 < d k0`, and for all `k ≠ k0`, `d k ≤ 1` (since `∑ d_k² ≤ 2`)!
  obtain ⟨k0, hk0_gt⟩ : ∃ k0 : Fin 2 × Fin 3, 1 < d k0 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ k : Fin 2 × Fin 3, b k * (d k - 1) ≤ 0 :=
      Finset.sum_nonpos fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (hB.eigenvalues_nonneg k) (sub_nonpos.mpr (hall k))
    linarith only [hle, hsum_pos, hle0]
  have hother_le (k : Fin 2 × Fin 3) (hne : k ≠ k0) : d k ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h2 : d k0 ^ 2 + d k ^ 2 ≤ ∑ j : Fin 2 × Fin 3, d j ^ 2 := by
      have hsub : ({k0, k} : Finset (Fin 2 × Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg (d j))
      rw [Finset.sum_pair hne.symm] at hsum_pair
      exact hsum_pair
    nlinarith only [hk0_gt, hgt, h2, hd_sq_sum]
  have hsingle : (C0 * P').trace.re - C0.trace.re ≤ b k0 * (d k0 - 1) := by
    have hrest : ∑ k : Fin 2 × Fin 3, b k * (d k - 1) ≤ b k0 * (d k0 - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      have hnonpos : ∑ k ∈ Finset.univ.erase k0, b k * (d k - 1) ≤ 0 :=
        Finset.sum_nonpos fun k hk =>
          mul_nonpos_of_nonneg_of_nonpos (hB.eigenvalues_nonneg k)
            (sub_nonpos.mpr (hother_le k (Finset.ne_of_mem_erase hk)))
      linarith only [hnonpos]
    linarith only [hsum_pos, hrest]
  -- Apply `2 × 3` Schmidt decomposition to `ψ k0` and `two_row_schmidt_pt_bound`!
  obtain ⟨a0, a1, b0, b1, s0, s1, ha0, ha1, ha01, hb0, hb1, hb01, hs1, hs10, hsum_s, hψ0_eq⟩ :=
    schmidt_two_three (ψ k0) (hψ_unit k0)
  have hpt_bd := two_row_schmidt_pt_bound hP_psd hP_le1 hP_tr.le ha0 ha1 ha01 hb0 hb1 hb01 hs1 hs10 hsum_s
  have hd0_le : d k0 - 1 ≤ s0 ^ 2 / 4 := by
    dsimp only [d]; rw [hψ0_eq]; linarith only [hpt_bd.1, hpt_bd.2]
  have h4_le : 4 * ((C0 * P').trace.re - C0.trace.re) ≤ b k0 * s0 ^ 2 := by
    have hb0_nn := hB.eigenvalues_nonneg k0
    nlinarith only [hsingle, hd0_le, hb0_nn]
  -- Evaluate `C0` on the unit product `star a0 ⊗ b0`!
  have hsa0 : star (star a0) ⬝ᵥ star a0 = 1 := by
    have := congrArg star ha0
    simpa [dotProduct, star_sum, star_mul', mul_comm] using this
  refine ⟨star a0, b0, hsa0, hb0, ?_⟩
  let w : PlaneVec := fun q => star (a0 q.1) * b0 q.2
  have hC0_w : energy C0 w = energy A w + energy (rev B) w := by
    rw [hC0_eq]; simp [energy, add_mulVec, dotProduct_add]
  have hA_w : 0 ≤ energy A w := energy_nonneg hA w
  have hrevB_w : b k0 * s0 ^ 2 ≤ energy (rev B) w := by
    have hpair : energy (rev B) w = dualEval (rev (mark w)) B := by
      rw [← eval_mark]
      have h1 : dualEval (rev B) (mark w) = dualEval (mark w) (rev B) := by
        change (rev B * mark w).trace.re = (mark w * rev B).trace.re
        rw [Matrix.trace_mul_comm]
      rw [h1, dualEval_rev]
    rw [hpair, hB_eq, map_sum]
    -- Show `rev (mark w) = mark (a0 ⊗ b0)`!
    have hrmw : rev (mark w) = mark (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      rw [rev_apply]
      simp only [mark, vecMulVec_apply, w, Pi.star_apply, star_mul', star_star]
      ring
    have hterm_eq (k : Fin 2 × Fin 3) :
        dualEval (rev (mark w)) (b k • mark (ψ k)) =
        b k * Complex.normSq (star (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) ⬝ᵥ ψ k) := by
      rw [hrmw]
      change (mark (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) * (b k • mark (ψ k))).trace.re = _
      rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hmk : (mark (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) * mark (ψ k)).trace =
          (star (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) ⬝ᵥ ψ k) *
          star (star (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) ⬝ᵥ ψ k) := by
        simp only [mark, Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply,
          dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hmk, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hsum_ge : b k0 * Complex.normSq (star (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) ⬝ᵥ ψ k0) ≤
        ∑ k : Fin 2 × Fin 3, dualEval (rev (mark w)) (b k • mark (ψ k)) := by
      have hnonneg (k : Fin 2 × Fin 3) : 0 ≤ dualEval (rev (mark w)) (b k • mark (ψ k)) := by
        rw [hterm_eq k]; exact mul_nonneg (hB.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
      rw [← hterm_eq k0]
      exact Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ k0)
    -- Compute `star (a0 ⊗ b0) ⬝ᵥ ψ k0 = s0`!
    have hdot0 : star (fun q : Fin 2 × Fin 3 => a0 q.1 * b0 q.2) ⬝ᵥ ψ k0 = (s0 : ℂ) := by
      rw [hψ0_eq]
      simp only [dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]
      have hsplit : ∑ i : Fin 2, ∑ j : Fin 3,
          star (a0 i) * star (b0 j) * ((s0 : ℂ) * (a0 i * b0 j) + (s1 : ℂ) * (a1 i * b1 j)) =
          (s0 : ℂ) * ((star a0 ⬝ᵥ a0) * (star b0 ⬝ᵥ b0)) +
          (s1 : ℂ) * ((star a0 ⬝ᵥ a1) * (star b0 ⬝ᵥ b1)) := by
        simp only [dotProduct, Pi.star_apply]
        have hsum_add : ∑ i : Fin 2, ∑ j : Fin 3,
            star (a0 i) * star (b0 j) * ((s0 : ℂ) * (a0 i * b0 j) + (s1 : ℂ) * (a1 i * b1 j)) =
            (∑ i : Fin 2, ∑ j : Fin 3, star (a0 i) * star (b0 j) * ((s0 : ℂ) * (a0 i * b0 j))) +
            (∑ i : Fin 2, ∑ j : Fin 3, star (a0 i) * star (b0 j) * ((s1 : ℂ) * (a1 i * b1 j))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hsum_add]
        congr 1 <;> (
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring)
      rw [hsplit, ha0, hb0, ha01, hb01]; ring
    rw [hdot0, Complex.normSq_ofReal] at hsum_ge
    simpa [sq] using hsum_ge
  change 4 * ((C0 * P').trace.re - C0.trace.re) ≤ energy C0 w
  linarith only [h4_le, hC0_w, hA_w, hrevB_w]

#print axioms rank_two_top_sum_le
#print axioms contact_x6_lt_x0
#print axioms contact_exists_gap_le_six
#print axioms contact_gapSet_ne_7
#print axioms contact_gapSet_ne_78
#print axioms decomposable_two_three
#print axioms lem_row_algebra
#print axioms two_row_schmidt_pt_bound
#print axioms schmidt_two_three
#print axioms lem_row_product_lower
end Qutrit.RowBounds
