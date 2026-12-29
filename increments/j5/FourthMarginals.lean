import FourthGaussian
import JointContact

/-! Formalization of `a22886` `sec:fourth`:
- Lemma `lem:gram` (projection of the Gram matrix and monotonicity of `𝒢`)
- Lemma `lem:local` (general and contact marginal bounds + `R - ‖D_j‖²/2` lower bound)
- Traceless 3×3 Hermitian quartic identity `tr(X⁴) = ½ ‖X‖₂⁴`
- Theorem `thm:fourth` (all four bounds of `eq:fourth`), instantiated on
  both `Qutrit.Joint.Witness V w` and `Qutrit.Joint.ContactPair V u x`. -/
noncomputable section
open Matrix
open scoped ComplexConjugate Kronecker BigOperators ComplexOrder
namespace Qutrit.Fourth
open Qutrit.Wick

/-! ### Elementary Hilbert–Schmidt and Hermitian-axes helpers -/

theorem frobSq_smul {ι : Type} [Fintype ι] (r : ℝ) (A : Matrix ι ι ℂ) :
    frobSq (r • A) = r ^ 2 * frobSq A := by
  simp only [frobSq_eq_sum, Matrix.smul_apply, Complex.real_smul, map_mul,
    Complex.normSq_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem frobSq_one_small : frobSq (1 : Small) = 3 := by
  simp [frobSq_eq_sum, Matrix.one_apply, Fin.sum_univ_three]

theorem frobSq_one_big : frobSq (1 : Big) = 9 := by
  simp [frobSq_eq_sum, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_three]

theorem frobSq_kron (A B : Small) : frobSq (A ⊗ₖ B) = frobSq A * frobSq B := by
  simp only [frobSq_eq_sum, Fintype.sum_prod_type, kroneckerMap_apply, map_mul]
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, Complex.normSq (A a c) * Complex.normSq (B b d)
      = ∑ a, ∑ c, ∑ b, ∑ d, Complex.normSq (A a c) * Complex.normSq (B b d) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, Complex.normSq (A a c) * ∑ b, ∑ d, Complex.normSq (B b d) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          simp only [Finset.mul_sum]
    _ = (∑ a, ∑ c, Complex.normSq (A a c)) * (∑ b, ∑ d, Complex.normSq (B b d)) := by
        simp only [Finset.sum_mul]

theorem frobSq_inner_le {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A * B).trace.re) ^ 2 ≤ frobSq A * frobSq B := by
  have hquad (s : ℝ) : 0 ≤ s ^ 2 * frobSq A - 2 * s * (A * B).trace.re + frobSq B := by
    have h := frobSq_nonneg (s • A - B)
    have hs : (s • A).IsHermitian := ha.smul (by rfl)
    rw [frobSq_sub_herm hs hb, frobSq_smul, Matrix.smul_mul, trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul] at h
    linarith
  by_cases hz : frobSq A = 0
  · rw [hz, zero_mul]
    by_contra hpos; push Not at hpos
    have hne : (A * B).trace.re ≠ 0 := by intro h0; rw [h0] at hpos; norm_num at hpos
    have hh := hquad ((frobSq B + 1) / (2 * (A * B).trace.re))
    rw [hz, mul_zero, zero_sub] at hh
    have heq : 2 * ((frobSq B + 1) / (2 * (A * B).trace.re)) * (A * B).trace.re =
        frobSq B + 1 := by field_simp [hne]
    linarith
  · have hp : 0 < frobSq A := (frobSq_nonneg A).lt_of_ne' hz
    have hh := hquad ((A * B).trace.re / frobSq A)
    have hmul := mul_le_mul_of_nonneg_left hh hp.le
    field_simp [hp.ne'] at hmul
    nlinarith

theorem herm_axes {D : Small} (hd : D.IsHermitian) :
    ∃ (U : Small) (d : T → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * D * U = diagonal (fun i => (d i : ℂ)) ∧
      Antitone d := by
  let V : Small := hd.eigenvectorUnitary
  have h1 : Vᴴ * V = 1 := hd.eigenvectorUnitary.property.1
  have h2 : V * Vᴴ = 1 := hd.eigenvectorUnitary.property.2
  have he : Vᴴ * D * V = diagonal (fun i => (hd.eigenvalues i : ℂ)) := by
    have hraw := hd.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    exact hraw
  let σ := Tuple.sort (fun i => -hd.eigenvalues i)
  let U : Small := V.submatrix id σ
  have hu1 : Uᴴ * U = 1 := by
    change Vᴴ.submatrix σ id * V.submatrix id σ = 1
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h1, submatrix_one_equiv]
  have hu2 : U * Uᴴ = 1 := by
    change V.submatrix id σ * Vᴴ.submatrix σ id = 1
    rw [submatrix_mul_equiv, h2, submatrix_id_id]
  refine ⟨U, hd.eigenvalues ∘ σ, hu1, hu2, ?_, fun _ _ hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -hd.eigenvalues k) hij)⟩
  change Vᴴ.submatrix σ id * D * V.submatrix id σ = _
  have h3 : Vᴴ.submatrix σ id * D = (Vᴴ * D).submatrix σ id :=
    (Matrix.submatrix_mul Vᴴ D σ id id Function.bijective_id).symm
  rw [h3, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, he]
  ext i j
  simp [diagonal_apply]

theorem herm_unit_le_top {D : Small} {U : Small} {d : T → ℝ}
    (hu1 : Uᴴ * U = 1) (hu2 : U * Uᴴ = 1)
    (hdiag : Uᴴ * D * U = diagonal (fun i => (d i : ℂ)))
    (hanti : Antitone d) {v : C} (hv : star v ⬝ᵥ v = 1) :
    (star v ⬝ᵥ (D *ᵥ v)).re ≤ d 0 := by
  let w : C := Uᴴ *ᵥ v
  have hD : D = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    calc
      D = (U * Uᴴ) * D * (U * Uᴴ) := by simp [hu2]
      _ = U * (Uᴴ * D * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by rw [hdiag]
  have hev : star v ⬝ᵥ (D *ᵥ v) = ∑ i, (d i : ℂ) * (Complex.normSq (w i) : ℂ) := by
    have hsw : star w = star v ᵥ* U := by
      simp only [w, star_mulVec, conjTranspose_conjTranspose]
    calc
      star v ⬝ᵥ (D *ᵥ v)
        = star v ⬝ᵥ (U *ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ (Uᴴ *ᵥ v))) := by
            rw [hD, mulVec_mulVec, mulVec_mulVec]
      _ = (star v ᵥ* U) ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ w) := by
            rw [dotProduct_mulVec]
      _ = star w ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ w) := by rw [hsw]
      _ = ∑ i, (d i : ℂ) * (Complex.normSq (w i) : ℂ) := by
            simp only [dotProduct, mulVec_diagonal, Complex.star_def, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Complex.mul_conj]
            ring
  have hw_sum : ∑ i, Complex.normSq (w i) = 1 := by
    have hs : star w ⬝ᵥ w = 1 := by
      have hsw : star w = star v ᵥ* U := by
        simp only [w, star_mulVec, conjTranspose_conjTranspose]
      rw [hsw, ← dotProduct_mulVec, show w = Uᴴ *ᵥ v from rfl, mulVec_mulVec, hu2,
        one_mulVec, hv]
    have hr := congrArg Complex.re hs
    simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm (conj _),
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hr
    exact hr
  rw [hev, Complex.re_sum]
  calc
    ∑ i, ((d i : ℂ) * (Complex.normSq (w i) : ℂ)).re
      = ∑ i, d i * Complex.normSq (w i) := by simp
    _ ≤ ∑ i, d 0 * Complex.normSq (w i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hanti (Fin.zero_le i)) (Complex.normSq_nonneg _)
    _ = d 0 := by rw [← Finset.mul_sum, hw_sum, mul_one]

theorem frobSq_shift_traceless {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (c : ℝ) :
    frobSq (A - (c / Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ)) =
      frobSq A - 2 * c * A.trace.re / Fintype.card ι + c ^ 2 / Fintype.card ι := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    by_contra h0
    have := Nat.cast_eq_zero.mp h0
    exact (Fintype.card_ne_zero (α := ι)) this
  have h1 : ((c / Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    isHermitian_one.smul (by rfl)
  rw [frobSq_sub_herm ha h1, frobSq_smul, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]
  have hf1 : frobSq (1 : Matrix ι ι ℂ) = Fintype.card ι := by
    simp [frobSq_eq_sum, Matrix.one_apply]
  rw [hf1]
  field_simp [hn]
  ring

theorem frobSq_sub_mean_small {A : Small} (ha : A.IsHermitian) :
    frobSq (A - (A.trace.re / 3 : ℝ) • (1 : Small)) = frobSq A - A.trace.re ^ 2 / 3 := by
  have h := frobSq_shift_traceless ha A.trace.re
  simp only [Fintype.card_fin] at h
  linarith

theorem frobSq_sub_mean_big {M : Big} (hm : M.IsHermitian) :
    frobSq (M - (M.trace.re / 9 : ℝ) • (1 : Big)) = frobSq M - M.trace.re ^ 2 / 9 := by
  have h := frobSq_shift_traceless hm M.trace.re
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  norm_num at h
  linarith

theorem frobSq_unitary_conj (U A : Small) (hu1 : Uᴴ * U = 1) (hu2 : U * Uᴴ = 1) :
    frobSq (Uᴴ * A * U) = frobSq A := by
  have h1 : (Uᴴ * A * U) * (Uᴴ * A * U)ᴴ = Uᴴ * (A * Aᴴ) * U := by
    calc
      (Uᴴ * A * U) * (Uᴴ * A * U)ᴴ
        = Uᴴ * A * (U * Uᴴ) * Aᴴ * U := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (A * Aᴴ) * U := by rw [hu2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [frobSq, h1, show (Uᴴ * (A * Aᴴ) * U).trace = (U * (Uᴴ * (A * Aᴴ))).trace from
    trace_mul_comm _ _, ← Matrix.mul_assoc, hu2, Matrix.one_mul, frobSq]

/-! ### Traceless `3 × 3` Hermitian quartic identities -/

theorem traceless_quartic_eq {X : Small} (hx : X.IsHermitian) (ht : X.trace = 0) :
    (tr4 X).re = (1 / 2 : ℝ) * (frobSq X) ^ 2 := by
  obtain ⟨U, d, hu1, hu2, hd, _⟩ := herm_axes hx
  have htr : d 0 + d 1 + d 2 = 0 := by
    have h1 := congrArg (fun M : Small => M.trace.re) hd
    rw [show (Uᴴ * X * U).trace = (U * (Uᴴ * X)).trace from trace_mul_comm _ _,
      ← Matrix.mul_assoc, hu2, Matrix.one_mul, ht, Complex.zero_re, Matrix.trace_diagonal,
      Fin.sum_univ_three] at h1
    simpa using h1.symm
  have hf : frobSq X = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [← frobSq_unitary_conj U X hu1 hu2, hd, frobSq_eq_sum, Fin.sum_univ_three]
    simp [diagonal_apply, Fin.sum_univ_three, sq]
  have h4 : (tr4 X).re = d 0 ^ 4 + d 1 ^ 4 + d 2 ^ 4 := by
    have hpow : Uᴴ * (X * X * X * X) * U =
        diagonal (fun i => ((d i ^ 4 : ℝ) : ℂ)) := by
      have hx_eq : Uᴴ * (X * X * X * X) * U =
          (Uᴴ * X * U) * (Uᴴ * X * U) * (Uᴴ * X * U) * (Uᴴ * X * U) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U, hu2, Matrix.one_mul,
          ← Matrix.mul_assoc U, hu2, Matrix.one_mul,
          ← Matrix.mul_assoc U, hu2, Matrix.one_mul]
      rw [hx_eq, hd, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext i; push_cast; ring
    have htr4 := congrArg (fun M : Small => M.trace.re) hpow
    rw [show (Uᴴ * (X * X * X * X) * U).trace = (U * (Uᴴ * (X * X * X * X))).trace from
        trace_mul_comm _ _, ← Matrix.mul_assoc, hu2, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum, Fin.sum_univ_three] at htr4
    simpa [tr4] using htr4.trans (by simp [← Complex.ofReal_pow])
  rw [h4, hf]
  have h2 : d 2 = -(d 0 + d 1) := by linarith
  rw [h2]; ring

theorem traceless_sq_proj_norm {X : Small} (hx : X.IsHermitian) (ht : X.trace = 0) :
    frobSq (X * X - (frobSq X / 3 : ℝ) • (1 : Small)) = (frobSq X) ^ 2 / 6 := by
  have hx2 : (X * X).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hx.eq]
  have h := frobSq_sub_mean_small hx2
  have htr : (X * X).trace.re = frobSq X := (frobSq_eq_tr2 hx).symm
  rw [htr, frobSq_eq_tr2 hx2, show tr2 (X * X) = tr4 X by simp [tr2, tr4, Matrix.mul_assoc],
    traceless_quartic_eq hx ht] at h
  linarith

theorem quartic_cauchy_schwarz {X Y : Small}
    (hx : X.IsHermitian) (htx : X.trace = 0)
    (hy : Y.IsHermitian) (hty : Y.trace = 0) :
    -frobSq Y / 12 ≤ (frobSq X) ^ 2 / 2 - (X * X * Y).trace.re := by
  let Z := X * X - (frobSq X / 3 : ℝ) • (1 : Small)
  have hz : Z.IsHermitian :=
    (by rw [IsHermitian, conjTranspose_mul, hx.eq] : (X * X).IsHermitian).sub
      (isHermitian_one.smul (by rfl))
  have hcs := frobSq_inner_le hz hy
  have hip : (Z * Y).trace.re = (X * X * Y).trace.re := by
    simp [Z, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, hty]
  rw [hip, traceless_sq_proj_norm hx htx] at hcs
  have hfx := frobSq_nonneg X
  have hfy := frobSq_nonneg Y
  have hsq : ((X * X * Y).trace.re) ^ 2 ≤ ((frobSq X) ^ 2 / 2 + frobSq Y / 12) ^ 2 := by
    nlinarith [sq_nonneg ((frobSq X) ^ 2 / 2 - frobSq Y / 12)]
  nlinarith

theorem traceless_max_eig_frobSq {D : Small} (hd : D.IsHermitian) (ht : D.trace = 0)
    {β : ℝ} (hβ : 0 ≤ β) (hmax : ∃ v : C, star v ⬝ᵥ v = 1 ∧ β ≤ (star v ⬝ᵥ (D *ᵥ v)).re) :
    (3 / 2 : ℝ) * β ^ 2 ≤ frobSq D := by
  obtain ⟨U, d, hu1, hu2, hdiag, hanti⟩ := herm_axes hd
  obtain ⟨v, hv1, hvβ⟩ := hmax
  have hβd : β ≤ d 0 := hvβ.trans (herm_unit_le_top hu1 hu2 hdiag hanti hv1)
  have htr : d 0 + d 1 + d 2 = 0 := by
    have h1 := congrArg (fun M : Small => M.trace.re) hdiag
    rw [show (Uᴴ * D * U).trace = (U * (Uᴴ * D)).trace from trace_mul_comm _ _,
      ← Matrix.mul_assoc, hu2, Matrix.one_mul, ht, Complex.zero_re, Matrix.trace_diagonal,
      Fin.sum_univ_three] at h1
    simpa using h1.symm
  have hf : frobSq D = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [← frobSq_unitary_conj U D hu1 hu2, hdiag, frobSq_eq_sum, Fin.sum_univ_three]
    simp [diagonal_apply, Fin.sum_univ_three, sq]
  rw [hf]
  have hd2 : d 2 = -(d 0 + d 1) := by linarith
  rw [hd2]
  nlinarith [sq_nonneg (2 * d 1 + d 0)]

/-! ### Projection bound onto the sum of traceless local spaces -/

private theorem trace_mul_kron_left (M : Big) (L : Small) :
    (M * (L ⊗ₖ (1 : Small))).trace = (marginalA M * L).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, marginalA, Wick.sub, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (∑ k, ∑ j, M (i, k) (j, k) * L j i)
      = ∑ j, ∑ k, M (i, k) (j, k) * L j i := Finset.sum_comm
    _ = ∑ j, (∑ k, M (i, k) (j, k)) * L j i :=
        Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

private theorem trace_mul_kron_right (M : Big) (R : Small) :
    (M * ((1 : Small) ⊗ₖ R)).trace = (marginalB M * R).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    marginalB, Matrix.sum_apply, Wick.sub, of_apply]
  have hdrop (i k : T) : (∑ j, ∑ l, M (i, k) (j, l) * (if j = i then R l k else 0)) =
      ∑ l, M (i, k) (i, l) * R l k := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · simp
  trans (∑ i, ∑ k, ∑ l, M (i, k) (i, l) * R l k)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hdrop i k
  calc
    ∑ i, ∑ k, ∑ l, M (i, k) (i, l) * R l k
      = ∑ k, ∑ i, ∑ l, M (i, k) (i, l) * R l k := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, M (i, k) (i, l) * R l k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ l, (∑ i, M (i, k) (i, l)) * R l k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          (Finset.sum_mul _ _ _).symm

theorem local_proj_bound {M : Big} (hm : M.IsHermitian) :
    let c := M.trace.re
    let L := marginalA M - (c / 3 : ℝ) • (1 : Small)
    let R := marginalB M - (c / 3 : ℝ) • (1 : Small)
    frobSq L + frobSq R ≤ 3 * frobSq M := by
  dsimp only
  let c := M.trace.re
  let L := marginalA M - (c / 3 : ℝ) • (1 : Small)
  let R := marginalB M - (c / 3 : ℝ) • (1 : Small)
  have hL : L.IsHermitian := (marginalA_herm hm).sub (isHermitian_one.smul (by rfl))
  have hR : R.IsHermitian := (marginalB_herm hm).sub (isHermitian_one.smul (by rfl))
  have hLtr : L.trace = 0 := by
    simp only [L, trace_sub, trace_smul, marginalA_trace, Complex.real_smul,
      Matrix.trace_one, Fintype.card_fin]
    exact Complex.ext (by simp [c]) (by simp [trace_im_zero hm])
  have hRtr : R.trace = 0 := by
    simp only [R, trace_sub, trace_smul, marginalB_trace, Complex.real_smul,
      Matrix.trace_one, Fintype.card_fin]
    exact Complex.ext (by simp [c]) (by simp [trace_im_zero hm])
  have hL1 : (L ⊗ₖ (1 : Small)).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hL.eq]
  have h1R : ((1 : Small) ⊗ₖ R).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hR.eq]
  have hS : (L ⊗ₖ (1 : Small) + (1 : Small) ⊗ₖ R).IsHermitian := hL1.add h1R
  have hnn := frobSq_nonneg (M - (1 / 3 : ℝ) • (L ⊗ₖ (1 : Small) + (1 : Small) ⊗ₖ R))
  rw [frobSq_sub_herm hm (hS.smul (by rfl)), frobSq_smul, Matrix.mul_smul, trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at hnn
  have hip1 : (M * (L ⊗ₖ (1 : Small))).trace.re = frobSq L := by
    rw [trace_mul_kron_left]
    have hML : (marginalA M * L).trace = (L * L).trace := by
      have : marginalA M = L + (c / 3 : ℝ) • (1 : Small) := by simp [L]
      rw [this, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul,
        hLtr, smul_zero, add_zero]
    rw [hML, frobSq_eq_tr2 hL, tr2]
  have hip2 : (M * ((1 : Small) ⊗ₖ R)).trace.re = frobSq R := by
    rw [trace_mul_kron_right]
    have hMR : (marginalB M * R).trace = (R * R).trace := by
      have : marginalB M = R + (c / 3 : ℝ) • (1 : Small) := by simp [R]
      rw [this, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul,
        hRtr, smul_zero, add_zero]
    rw [hMR, frobSq_eq_tr2 hR, tr2]
  have horth : ((L ⊗ₖ (1 : Small)) * ((1 : Small) ⊗ₖ R)).trace = 0 := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, trace_kronecker, hLtr, zero_mul]
  have hnormS : frobSq (L ⊗ₖ (1 : Small) + (1 : Small) ⊗ₖ R) = 3 * frobSq L + 3 * frobSq R := by
    rw [frobSq_add_herm hL1 h1R, frobSq_kron, frobSq_kron, frobSq_one_small, horth]
    norm_num; ring
  rw [Matrix.mul_add, trace_add, Complex.add_re, hip1, hip2, hnormS] at hnn
  linarith

/-! ### The function `𝒢(k, z, t)` and Lemma `lem:gram` -/

def G_fun (k z t : ℝ) : ℝ :=
  let f := max (k - t / 3) 0
  let e := max (z ^ 2 - t / 9) 0
  if 4 * f < 3 * e then 9 * e ^ 2 / 8
  else f ^ 2 + 9 * (max (e - 2 * f / 3) 0) ^ 2 / 4

theorem G_fun_le_quad {k z t β : ℝ} (hβ : max (k - t / 3) 0 ≤ β) :
    G_fun k z t ≤ β ^ 2 + 9 * (max (max (z ^ 2 - t / 9) 0 - 2 * β / 3) 0) ^ 2 / 4 := by
  unfold G_fun
  dsimp only
  set f := max (k - t / 3) 0
  set e := max (z ^ 2 - t / 9) 0
  have hf : 0 ≤ f := le_max_right _ _
  have he : 0 ≤ e := le_max_right _ _
  split_ifs with hlt
  · by_cases hcase : 2 * β / 3 ≤ e
    · have hm : max (e - 2 * β / 3) 0 = e - 2 * β / 3 := max_eq_left (sub_nonneg.mpr hcase)
      rw [hm]
      nlinarith [sq_nonneg (β - 3 * e / 4)]
    · push Not at hcase
      have hm : max (e - 2 * β / 3) 0 = 0 := max_eq_right (sub_nonpos.mpr hcase.le)
      rw [hm]
      nlinarith
  · push Not at hlt
    by_cases hc1 : 2 * f / 3 ≤ e
    · have hβ_lo : 3 * e / 4 ≤ β := by linarith
      by_cases hc2 : 2 * β / 3 ≤ e
      · rw [max_eq_left (sub_nonneg.mpr hc1), max_eq_left (sub_nonneg.mpr hc2)]
        nlinarith [sq_nonneg (β - f)]
      · push Not at hc2
        rw [max_eq_left (sub_nonneg.mpr hc1), max_eq_right (sub_nonpos.mpr hc2.le)]
        nlinarith
    · push Not at hc1
      have hc2 : e ≤ 2 * β / 3 := by linarith
      rw [max_eq_right (sub_nonpos.mpr hc1.le), max_eq_right (sub_nonpos.mpr hc2)]
      nlinarith

theorem G_fun_eq_at_opt (k z t : ℝ) :
    let f := max (k - t / 3) 0
    let e := max (z ^ 2 - t / 9) 0
    let β := max f (3 * e / 4)
    G_fun k z t = β ^ 2 + 9 * (max (e - 2 * β / 3) 0) ^ 2 / 4 := by
  dsimp only
  unfold G_fun
  dsimp only
  set f := max (k - t / 3) 0
  set e := max (z ^ 2 - t / 9) 0
  have he : 0 ≤ e := le_max_right _ _
  split_ifs with hlt
  · rw [max_eq_right (by linarith : f ≤ 3 * e / 4),
      max_eq_left (by linarith : 0 ≤ e - 2 * (3 * e / 4) / 3)]
    ring
  · push Not at hlt
    rw [max_eq_left (by linarith : 3 * e / 4 ≤ f)]

theorem G_fun_mono_fe {k₁ z₁ t₁ k₂ z₂ t₂ : ℝ}
    (hf : max (k₁ - t₁ / 3) 0 ≤ max (k₂ - t₂ / 3) 0)
    (he : max (z₁ ^ 2 - t₁ / 9) 0 ≤ max (z₂ ^ 2 - t₂ / 9) 0) :
    G_fun k₁ z₁ t₁ ≤ G_fun k₂ z₂ t₂ := by
  let β := max (max (k₂ - t₂ / 3) 0) (3 * max (z₂ ^ 2 - t₂ / 9) 0 / 4)
  have h1 := G_fun_le_quad (k := k₁) (z := z₁) (t := t₁) (β := β) (hf.trans (le_max_left _ _))
  rw [G_fun_eq_at_opt k₂ z₂ t₂]
  refine h1.trans ?_
  have hm : max (max (z₁ ^ 2 - t₁ / 9) 0 - 2 * β / 3) 0 ≤
      max (max (z₂ ^ 2 - t₂ / 9) 0 - 2 * β / 3) 0 :=
    max_le_max_right 0 (sub_le_sub_right he _)
  have hnn : 0 ≤ max (max (z₁ ^ 2 - t₁ / 9) 0 - 2 * β / 3) 0 := le_max_right _ _
  nlinarith

theorem G_fun_mono_k {k₁ k₂ z t : ℝ} (hk : k₁ ≤ k₂) :
    G_fun k₁ z t ≤ G_fun k₂ z t :=
  G_fun_mono_fe (max_le_max_right 0 (sub_le_sub_right hk _)) le_rfl

theorem G_fun_mono_z {k z₁ z₂ t : ℝ} (hz0 : 0 ≤ z₁) (hz : z₁ ≤ z₂) :
    G_fun k z₁ t ≤ G_fun k z₂ t :=
  G_fun_mono_fe le_rfl (max_le_max_right 0 (sub_le_sub_right (by nlinarith) _))

theorem G_fun_anti_t {k z t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    G_fun k z t₂ ≤ G_fun k z t₁ :=
  G_fun_mono_fe (max_le_max_right 0 (by linarith)) (max_le_max_right 0 (by linarith))

theorem lem_gram_party_A {W : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    {k z : ℝ} (hz : 0 ≤ z)
    (hprod : ∃ a b : C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      z ≤ (star (ket a b) ⬝ᵥ (W *ᵥ ket a b)).re)
    (hk : ∃ v : C, star v ⬝ᵥ v = 1 ∧
      k ≤ (star v ⬝ᵥ (marginalA (W * W) *ᵥ v)).re) :
    (tr2 W).re ^ 2 / 9 + G_fun k z (tr2 W).re ≤ frobSq (gramMat W) := by
  let t := (tr2 W).re
  let KA := marginalA (W * W)
  let D := KA - (t / 3 : ℝ) • (1 : Small)
  let Cj := gramMat W
  let Cstar := Cj - (t / 9 : ℝ) • (1 : Big) - (1 / 3 : ℝ) • (Dᵀ ⊗ₖ (1 : Small) + (1 : Small) ⊗ₖ D)
  have hKA_herm : KA.IsHermitian := marginalA_herm (by rw [IsHermitian, conjTranspose_mul, hw.1.eq])
  have hD_herm : D.IsHermitian := hKA_herm.sub (isHermitian_one.smul (by rfl))
  have hD_tr : D.trace = 0 := by
    simp only [D, trace_sub, trace_smul, Complex.real_smul, Matrix.trace_one, Fintype.card_fin,
      KA, marginalA_trace]
    exact Complex.ext (by simp [tr2, t]) (by simpa [tr2] using tr2_im_zero hw.1)
  have hCj_herm : Cj.IsHermitian := gramMat_herm W
  have hCj_tr : Cj.trace = (t : ℂ) := by
    rw [show Cj = gramMat W from rfl, trace_gramMat hw.1]
    exact Complex.ext rfl (tr2_im_zero hw.1)
  have hDT_herm : Dᵀ.IsHermitian := by
    ext i j; simp [conjTranspose_apply, transpose_apply, hD_herm.apply j i]
  have hDT_tr : Dᵀ.trace = 0 := by rw [Matrix.trace_transpose, hD_tr]
  -- Marginals and trace of Cstar vanish
  have hCstar_tr : Cstar.trace = 0 := by
    simp [Cstar, trace_sub, trace_add, trace_smul, hCj_tr, trace_kronecker, hD_tr, hDT_tr]
  have hCstar_mA : marginalA Cstar = 0 := by
    ext i j
    have hg := congrArg (fun M : Small => M i j) (marginalA_gramMat hw.1)
    have hKA_tr : ∑ x : T, KA x x = (t : ℂ) := by
      have := marginalA_trace (W * W)
      simp only [Matrix.trace, diag_apply] at this
      rw [show (∑ x : T, KA x x) = (W * W).trace from this]
      exact Complex.ext rfl (tr2_im_zero hw.1)
    have hDtr0 : ∑ r : T, D r r = 0 := by simpa [Matrix.trace, diag_apply] using hD_tr
    simp only [Cstar, marginalA, Wick.sub, of_apply, Matrix.trace, diag_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply,
      Complex.real_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Prod.mk.injEq, and_true]
    simp only [marginalA, Wick.sub, of_apply, Matrix.trace, diag_apply, transpose_apply] at hg
    rw [hg]
    simp only [ite_mul, one_mul, zero_mul, ↓reduceIte,
      D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      transpose_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hKA_tr]
      have hkii : ∑ i_1 : T, (W * W) (i, i_1) (i, i_1) = KA i i := rfl
      rw [hkii]; push_cast; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      have hkji : ∑ i_1 : T, (W * W) (j, i_1) (i, i_1) = KA j i := rfl
      rw [hkji]; push_cast; ring
  have hCstar_mB : marginalB Cstar = 0 := by
    ext i j
    have hg := congrArg (fun M : Small => M i j) (marginalB_gramMat hw.1)
    have hKA_tr : ∑ x : T, KA x x = (t : ℂ) := by
      have := marginalA_trace (W * W)
      simp only [Matrix.trace, diag_apply] at this
      rw [show (∑ x : T, KA x x) = (W * W).trace from this]
      exact Complex.ext rfl (tr2_im_zero hw.1)
    simp only [Cstar, marginalB, Wick.sub, of_apply, Matrix.sum_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply,
      Complex.real_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Prod.mk.injEq, true_and]
    simp only [marginalB, Wick.sub, of_apply, Matrix.sum_apply] at hg
    rw [hg]
    simp only [mul_ite, mul_one, one_mul, mul_zero, ↓reduceIte,
      D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      transpose_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (∑ x : T, marginalA (W * W) x x) = (t : ℂ) from hKA_tr]
      push_cast; ring
    · simp only [hij, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      push_cast; ring
  have hCstar_herm : Cstar.IsHermitian :=
    (hCj_herm.sub (isHermitian_one.smul (by rfl))).sub
      (((by rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hDT_herm.eq] :
            (Dᵀ ⊗ₖ (1 : Small)).IsHermitian).add
        (by rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hD_herm.eq] :
            ((1 : Small) ⊗ₖ D).IsHermitian)).smul (by rfl))
  -- Orthogonal decomposition of R = frobSq Cj
  have hR_decomp : frobSq Cj = t ^ 2 / 9 + (2 / 3 : ℝ) * frobSq D + frobSq Cstar := by
    let S := (t / 9 : ℝ) • (1 : Big) + (1 / 3 : ℝ) • (Dᵀ ⊗ₖ (1 : Small) + (1 : Small) ⊗ₖ D)
    have hCeq : Cj = S + Cstar := by simp [Cstar, S]
    have hS_herm : S.IsHermitian :=
      (isHermitian_one.smul (by rfl)).add
        (((by rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hDT_herm.eq] :
              (Dᵀ ⊗ₖ (1 : Small)).IsHermitian).add
          (by rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hD_herm.eq] :
              ((1 : Small) ⊗ₖ D).IsHermitian)).smul (by rfl))
    have hSC_orth : (S * Cstar).trace = 0 := by
      have h1 : ((Dᵀ ⊗ₖ (1 : Small)) * Cstar).trace = (Dᵀ * marginalA Cstar).trace := by
        rw [trace_mul_comm, trace_mul_kron_left, trace_mul_comm]
      have h2 : (((1 : Small) ⊗ₖ D) * Cstar).trace = (D * marginalB Cstar).trace := by
        rw [trace_mul_comm, trace_mul_kron_right, trace_mul_comm]
      simp [S, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul,
        h1, h2, hCstar_tr, hCstar_mA, hCstar_mB]
    have hS_norm : frobSq S = t ^ 2 / 9 + (2 / 3 : ℝ) * frobSq D := by
      have h1h : (Dᵀ ⊗ₖ (1 : Small)).IsHermitian := by
        rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hDT_herm.eq]
      have h2h : ((1 : Small) ⊗ₖ D).IsHermitian := by
        rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hD_herm.eq]
      have horth1 : ((1 : Big) * (Dᵀ ⊗ₖ (1 : Small) + (1 : Small) ⊗ₖ D)).trace = 0 := by
        simp [Matrix.one_mul, trace_add, trace_kronecker, hD_tr, hDT_tr]
      have horth2 : ((Dᵀ ⊗ₖ (1 : Small)) * ((1 : Small) ⊗ₖ D)).trace = 0 := by
        rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, trace_kronecker, hDT_tr, zero_mul]
      rw [frobSq_add_herm (isHermitian_one.smul (by rfl)) ((h1h.add h2h).smul (by rfl)),
        frobSq_smul, frobSq_smul, frobSq_one_big,
        frobSq_add_herm h1h h2h, frobSq_kron, frobSq_kron, frobSq_one_small,
        frobSq_transpose, horth2]
      rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, horth1]
      norm_num; ring
    rw [hCeq, frobSq_add_herm hS_herm hCstar_herm, hSC_orth, hS_norm]
    norm_num
  -- Lower bound on β = λ_max(D)
  obtain ⟨U, d, hu1, hu2, hDdiag, hanti⟩ := herm_axes hD_herm
  let β := d 0
  have hf_le_β : max (k - t / 3) 0 ≤ β := by
    apply max_le
    · obtain ⟨v, hv1, hvk⟩ := hk
      have hdv : k - t / 3 ≤ (star v ⬝ᵥ (D *ᵥ v)).re := by
        simp only [D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          Complex.sub_re, Complex.real_smul, Complex.ofReal_re, hv1, mul_one]
        linarith
      exact hdv.trans (herm_unit_le_top hu1 hu2 hDdiag hanti hv1)
    · have htr : d 0 + d 1 + d 2 = 0 := by
        have h1 := congrArg (fun M : Small => M.trace.re) hDdiag
        rw [trace_mul_cycle, hu2, Matrix.one_mul, hD_tr, Complex.zero_re, Matrix.trace_diagonal,
          Fin.sum_univ_three] at h1
        simpa using h1.symm
      linarith [hanti (show (0 : T) ≤ 1 by decide), hanti (show (0 : T) ≤ 2 by decide)]
  have hβ_nn : 0 ≤ β := (le_max_right _ _).trans hf_le_β
  have hD_norm : (3 / 2 : ℝ) * β ^ 2 ≤ frobSq D :=
    traceless_max_eig_frobSq hD_herm hD_tr hβ_nn (by
      refine ⟨U.col 0, ?_, ?_⟩
      · have := congrArg (fun M : Small => M 0 0) hu1
        simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply, col_apply]
          using this
      · have := congrArg (fun M : Small => (M 0 0).re) hDdiag
        have hl : (Uᴴ * D * U) 0 0 = star (U.col 0) ⬝ᵥ (D *ᵥ U.col 0) := by
          simp [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
            col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        rw [hl] at this
        simp at this
        linarith)
  -- Lower bound on frobSq Cstar via product vector ā ⊗ a (since ⟨b|⟨a|W|a⟩|b⟩ = ⟨a⊗b|W|a⊗b⟩ ≥ z)
  obtain ⟨a, b, ha1, hb1, hab⟩ := hprod
  have hCstar_bound : (9 / 4 : ℝ) * (max (max (z ^ 2 - t / 9) 0 - 2 * β / 3) 0) ^ 2 ≤
      frobSq Cstar := by
    let aa := ket (star a) a
    have hCj_ge : z ^ 2 ≤ (star aa ⬝ᵥ (Cj *ᵥ aa)).re := by
      have hev := gramMat_eval hw.1 a a
      rw [show Cj = gramMat W from rfl, show aa = ket (star a) a from rfl, hev]
      let B := compBlock W a a
      obtain ⟨v1, v2, h11, h22, h01, h02, h12⟩ := complete_one hb1
      have h10 : star v1 ⬝ᵥ b = 0 := by rw [dot_conj_symm, h01, map_zero]
      have h20 : star v2 ⬝ᵥ b = 0 := by rw [dot_conj_symm, h02, map_zero]
      have h21 : star v2 ⬝ᵥ v1 = 0 := by rw [dot_conj_symm, h12, map_zero]
      let S : Small := Matrix.of fun k i => (![b, v1, v2] i) k
      have hsl : Sᴴ * S = 1 := by
        ext i j
        have he : (Sᴴ * S) i j = star (![b, v1, v2] i) ⬝ᵥ ![b, v1, v2] j := by
          simp [S, Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply]
        rw [he]
        fin_cases i <;> fin_cases j <;>
          simp [hb1, h11, h22, h01, h10, h02, h20, h12, h21]
      have hsr : S * Sᴴ = 1 := mul_eq_one_comm.mp hsl
      have hfB : frobSq (Sᴴ * B * S) = frobSq B := frobSq_unitary_conj S B hsl hsr
      have h00 : (Sᴴ * B * S) 0 0 = star (ket a b) ⬝ᵥ (W *ᵥ ket a b) := by
        rw [block_comp_pair W a a b]
        simp [S, B, Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      have hle : Complex.normSq ((Sᴴ * B * S) 0 0) ≤ frobSq (Sᴴ * B * S) := by
        rw [frobSq_eq_sum]
        exact (Finset.single_le_sum (f := fun j => Complex.normSq ((Sᴴ * B * S) 0 j))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ 0)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq ((Sᴴ * B * S) i j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ 0))
      rw [hfB, h00] at hle
      have hns : ((star (ket a b) ⬝ᵥ (W *ᵥ ket a b)).re) ^ 2 ≤
          Complex.normSq (star (ket a b) ⬝ᵥ (W *ᵥ ket a b)) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (star (ket a b) ⬝ᵥ (W *ᵥ ket a b)).im]
      rw [show (B * Bᴴ).trace.re = frobSq B from rfl]
      nlinarith
    have hD_a : (star (star a) ⬝ᵥ (Dᵀ *ᵥ star a)).re ≤ β := by
      rw [show star (star a) ⬝ᵥ (Dᵀ *ᵥ star a) = qform Dᵀ (star a) from rfl,
        qform_transpose_conj D a]
      exact herm_unit_le_top hu1 hu2 hDdiag hanti ha1
    have hD_b : (star a ⬝ᵥ (D *ᵥ a)).re ≤ β :=
      herm_unit_le_top hu1 hu2 hDdiag hanti ha1
    have ha_star : star (star a) ⬝ᵥ star a = 1 := by
      simpa only [dotProduct, Pi.star_apply, star_star, mul_comm] using ha1
    have hCstar_ge : z ^ 2 - t / 9 - 2 * β / 3 ≤ (star aa ⬝ᵥ (Cstar *ᵥ aa)).re := by
      have hexp : star aa ⬝ᵥ (Cstar *ᵥ aa) =
          star aa ⬝ᵥ (Cj *ᵥ aa) - ((t / 9 : ℝ) : ℂ) * (star aa ⬝ᵥ aa) -
          ((1 / 3 : ℝ) : ℂ) * (qform Dᵀ (star a) * qform (1 : Small) a +
            qform (1 : Small) (star a) * qform D a) := by
        simp only [Cstar, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
          dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, aa,
          kron_eval_prod, Complex.real_smul]
      have hq1a : qform (1 : Small) (star a) = 1 := by simpa [qform] using ha_star
      have hq1b : qform (1 : Small) a = 1 := by simpa [qform] using ha1
      have haa1 : star aa ⬝ᵥ aa = 1 := by
        have := kron_eval_prod (1 : Small) (1 : Small) (star a) a
        simpa [aa, hq1a, hq1b] using this
      have hD_a' : (qform Dᵀ (star a)).re ≤ β := hD_a
      have hD_b' : (qform D a).re ≤ β := hD_b
      rw [hexp, haa1, hq1a, hq1b]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, one_mul, mul_one, Complex.one_re]
      linarith
    -- Pair Cstar with (P_{ā} - I/3) ⊗ (P_a - I/3)
    let Pa : Small := vecMulVec (star a) (star (star a))
    let Pb : Small := vecMulVec a (star a)
    let Qa : Small := Pa - (1 / 3 : ℝ) • (1 : Small)
    let Qb : Small := Pb - (1 / 3 : ℝ) • (1 : Small)
    have hPa_h : Pa.IsHermitian := by
      ext i j; simp [Pa, vecMulVec_apply, conjTranspose_apply, mul_comm]
    have hPb_h : Pb.IsHermitian := by
      ext i j; simp [Pb, vecMulVec_apply, conjTranspose_apply, mul_comm]
    have hPa_tr : Pa.trace = 1 := by
      simpa [Pa, vecMulVec_apply, Matrix.trace, diag_apply, dotProduct, mul_comm] using ha_star
    have hPb_tr : Pb.trace = 1 := by
      simpa [Pb, vecMulVec_apply, Matrix.trace, diag_apply, dotProduct, mul_comm] using ha1
    have hPa_sq : frobSq Pa = 1 := by
      rw [frobSq_eq_tr2 hPa_h, tr2]
      have : Pa * Pa = Pa := by
        rw [show Pa = vecMulVec (star a) (star (star a)) from rfl, vecMulVec_mul_vecMulVec,
          ha_star, one_smul]
      rw [this, hPa_tr, Complex.one_re]
    have hPb_sq : frobSq Pb = 1 := by
      rw [frobSq_eq_tr2 hPb_h, tr2]
      have : Pb * Pb = Pb := by
        rw [show Pb = vecMulVec a (star a) from rfl, vecMulVec_mul_vecMulVec, ha1, one_smul]
      rw [this, hPb_tr, Complex.one_re]
    have hQa_h : Qa.IsHermitian := hPa_h.sub (isHermitian_one.smul (by rfl))
    have hQb_h : Qb.IsHermitian := hPb_h.sub (isHermitian_one.smul (by rfl))
    have hQa_norm : frobSq Qa = 2 / 3 := by
      have h := frobSq_sub_mean_small hPa_h
      rw [hPa_tr, Complex.one_re, hPa_sq] at h
      simpa [Qa] using by linarith
    have hQb_norm : frobSq Qb = 2 / 3 := by
      have h := frobSq_sub_mean_small hPb_h
      rw [hPb_tr, Complex.one_re, hPb_sq] at h
      simpa [Qb] using by linarith
    have hQ_h : (Qa ⊗ₖ Qb).IsHermitian := by
      rw [IsHermitian, conjTranspose_kronecker, hQa_h.eq, hQb_h.eq]
    have hQ_norm : frobSq (Qa ⊗ₖ Qb) = 4 / 9 := by
      rw [frobSq_kron, hQa_norm, hQb_norm]; norm_num
    have hip : (Cstar * (Qa ⊗ₖ Qb)).trace = star aa ⬝ᵥ (Cstar *ᵥ aa) := by
      have h1 : (Cstar * (Pa ⊗ₖ (1 : Small))).trace = 0 := by
        rw [trace_mul_kron_left, hCstar_mA, Matrix.zero_mul, trace_zero]
      have h2 : (Cstar * ((1 : Small) ⊗ₖ Pb)).trace = 0 := by
        rw [trace_mul_kron_right, hCstar_mB, Matrix.zero_mul, trace_zero]
      have h3 : (Cstar * (Pa ⊗ₖ Pb)).trace = star aa ⬝ᵥ (Cstar *ᵥ aa) := by
        have hkron : Pa ⊗ₖ Pb = vecMulVec aa (star aa) := by
          ext ⟨i, k⟩ ⟨j, l⟩
          simp [Pa, Pb, aa, ket, kroneckerMap_apply, vecMulVec_apply, star_mul]
          ring
        rw [hkron, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      have hexp : Qa ⊗ₖ Qb = Pa ⊗ₖ Pb - (1 / 3 : ℝ) • (Pa ⊗ₖ (1 : Small)) -
          (1 / 3 : ℝ) • ((1 : Small) ⊗ₖ Pb) + (1 / 9 : ℝ) • (1 : Big) := by
        ext ⟨i, k⟩ ⟨j, l⟩
        simp only [Qa, Qb, kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Complex.real_smul, Matrix.one_apply, Prod.mk.injEq]
        by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl] <;> ring
      rw [hexp]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        trace_add, trace_sub, trace_smul, h1, h2, h3, hCstar_tr, smul_zero, sub_zero, add_zero]
    have hcs := frobSq_inner_le hCstar_herm hQ_h
    rw [hip, hQ_norm] at hcs
    have hm_le : max (max (z ^ 2 - t / 9) 0 - 2 * β / 3) 0 ≤
        max (z ^ 2 - t / 9 - 2 * β / 3) 0 := by
      apply max_le _ (le_max_right _ _)
      by_cases hz_t : 0 ≤ z ^ 2 - t / 9
      · rw [max_eq_left hz_t]; exact le_max_left _ _
      · push Not at hz_t
        rw [max_eq_right hz_t.le]
        exact (by linarith : 0 - 2 * β / 3 ≤ 0).trans (le_max_right _ _)
    have hm_nn : 0 ≤ max (max (z ^ 2 - t / 9) 0 - 2 * β / 3) 0 := le_max_right _ _
    have hm_sq : (max (max (z ^ 2 - t / 9) 0 - 2 * β / 3) 0) ^ 2 ≤
        ((star aa ⬝ᵥ (Cstar *ᵥ aa)).re) ^ 2 := by
      have h1 : max (z ^ 2 - t / 9 - 2 * β / 3) 0 ≤ max ((star aa ⬝ᵥ (Cstar *ᵥ aa)).re) 0 :=
        max_le_max_right 0 hCstar_ge
      have h2 := hm_le.trans h1
      by_cases hp : 0 ≤ (star aa ⬝ᵥ (Cstar *ᵥ aa)).re
      · rw [max_eq_left hp] at h2; nlinarith
      · push Not at hp
        rw [max_eq_right hp.le] at h2
        have h0 : max (max (z ^ 2 - t / 9) 0 - 2 * β / 3) 0 = 0 := h2.antisymm hm_nn
        rw [h0]; nlinarith [sq_nonneg (star aa ⬝ᵥ (Cstar *ᵥ aa)).re]
    linarith
  have hg := G_fun_le_quad (k := k) (z := z) (t := t) (β := β) hf_le_β
  linarith

/-- `a22886` Lemma `lem:gram`: `R ≥ t²/9 + 𝒢(k, z, t)` whenever a unit product
has expectation `≥ z ≥ 0` against `W` and `λ_max(K_j) ≥ k` for at least one party. -/
theorem lem_gram {W : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    {k z : ℝ} (hz : 0 ≤ z)
    (hprod : ∃ a b : C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      z ≤ (star (ket a b) ⬝ᵥ (W *ᵥ ket a b)).re)
    (hk : (∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalA (W * W) *ᵥ v)).re) ∨
          (∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalB (W * W) *ᵥ v)).re)) :
    (tr2 W).re ^ 2 / 9 + G_fun k z (tr2 W).re ≤ frobSq (gramMat W) := by
  rcases hk with hkA | hkB
  · exact lem_gram_party_A hw ht hz hprod hkA
  · have hsw := lem_gram_party_A (switch_block hw) ((switch_tr W).trans ht) hz
      (by
        obtain ⟨a, b, ha, hb, hab⟩ := hprod
        refine ⟨b, a, hb, ha, ?_⟩
        have he : ket b a = ket a b ∘ Prod.swap := by funext i; simp [ket, mul_comm]
        rw [he]
        have hs : switch W *ᵥ (ket a b ∘ Prod.swap) = (W *ᵥ ket a b) ∘ Prod.swap := by
          change W.submatrix Prod.swap (Equiv.prodComm T T) *ᵥ _ = _
          rw [submatrix_mulVec_equiv]; rfl
        rw [hs]
        have hh : star (ket a b ∘ Prod.swap) ⬝ᵥ ((W *ᵥ ket a b) ∘ Prod.swap) =
            star (ket a b) ⬝ᵥ (W *ᵥ ket a b) :=
          (Equiv.prodComm T T).sum_comp fun i => star (ket a b i) * (W *ᵥ ket a b) i
        rwa [hh])
      (by rwa [switch_mul, switch_a])
    have htr2_sw : tr2 (switch W) = tr2 W := by rw [tr2, switch_mul, switch_tr]; rfl
    have hR_sw : frobSq (gramMat (switch W)) = frobSq (gramMat W) := by
      rw [frobSq_eq_tr2 (gramMat_herm _), frobSq_eq_tr2 (gramMat_herm _), tr2_gramMat_switch]
    rwa [htr2_sw, hR_sw] at hsw

/-! ### Lemma `lem:local` -/

theorem psd_frobSq_le_trace_sq {E : Small} (hE : E.PosSemidef) :
    frobSq E ≤ (E.trace.re) ^ 2 := by
  obtain ⟨U, d, hu1, hu2, hd, _⟩ := herm_axes hE.1
  have hnn (i : T) : 0 ≤ d i := by
    have h := congrArg (fun M : Small => (M i i).re) hd
    have hl : (Uᴴ * E * U) i i = star (U.col i) ⬝ᵥ (E *ᵥ U.col i) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
        col_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hl] at h
    have hp := hE.dotProduct_mulVec_nonneg (U.col i)
    simp only [diagonal_apply_eq, Complex.ofReal_re] at h
    rw [← h]
    exact (Complex.nonneg_iff.mp hp).1
  have htr : E.trace.re = d 0 + d 1 + d 2 := by
    have h1 := congrArg (fun M : Small => M.trace.re) hd
    rw [show (Uᴴ * E * U).trace = (U * (Uᴴ * E)).trace from trace_mul_comm _ _,
      ← Matrix.mul_assoc, hu2, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum, Fin.sum_univ_three] at h1
    simpa using h1
  have hf : frobSq E = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [← frobSq_unitary_conj U E hu1 hu2, hd, frobSq_eq_sum, Fin.sum_univ_three]
    simp [diagonal_apply, Fin.sum_univ_three, sq]
  rw [hf, htr]
  nlinarith [mul_nonneg (hnn 0) (hnn 1), mul_nonneg (hnn 0) (hnn 2), mul_nonneg (hnn 1) (hnn 2)]

/-- First bound of `lem:local`: `∑_j ‖Y_j‖₂² ≤ 4δ²/3`. -/
theorem lem_local_Y_general {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    let δ := 1 - (tr2 W).re
    let YA := (marginalA W - marginalA (W * W)) - (δ / 3 : ℝ) • (1 : Small)
    let YB := (marginalB W - marginalB (W * W)) - (δ / 3 : ℝ) • (1 : Small)
    frobSq YA + frobSq YB ≤ (4 / 3 : ℝ) * δ ^ 2 := by
  dsimp only
  have hA := marginalE_pos_A hw ht
  have hB := marginalE_pos_B hw ht
  have hAtr : (marginalA W - marginalA (W * W)).trace.re = 1 - (tr2 W).re := by
    rw [marginalE_trace_A_herm hw.1 ht, Complex.ofReal_re]
  have hBtr : (marginalB W - marginalB (W * W)).trace.re = 1 - (tr2 W).re := by
    rw [marginalE_trace_B_herm hw.1 ht, Complex.ofReal_re]
  have hfA := frobSq_sub_mean_small hA.1
  have hfB := frobSq_sub_mean_small hB.1
  rw [hAtr] at hfA
  rw [hBtr] at hfB
  have hleA := psd_frobSq_le_trace_sq hA
  have hleB := psd_frobSq_le_trace_sq hB
  rw [hAtr] at hleA
  rw [hBtr] at hleB
  linarith

/-- Second bound of `lem:local`: at a contact (where `marginalA (W*R) = marginalB (W*R) = 0`),
`∑_j ‖Y_j‖₂² ≤ 3Z` for every `α : ℝ`. -/
theorem lem_local_Y_contact {W R : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    (hwr : (W * R).IsHermitian)
    (hbalA : marginalA (W * R) = 0) (hbalB : marginalB (W * R) = 0) (α : ℝ) :
    let δ := 1 - (tr2 W).re
    let YA := (marginalA W - marginalA (W * W)) - (δ / 3 : ℝ) • (1 : Small)
    let YB := (marginalB W - marginalB (W * W)) - (δ / 3 : ℝ) • (1 : Small)
    let Z := frobSq (W - W * W - α • (W * R) - (δ / 9 : ℝ) • (1 : Big))
    frobSq YA + frobSq YB ≤ 3 * Z := by
  dsimp only
  let δ := 1 - (tr2 W).re
  let M := W - W * W - α • (W * R) - (δ / 9 : ℝ) • (1 : Big)
  have hm_herm : M.IsHermitian :=
    ((hw.1.sub (by rw [IsHermitian, conjTranspose_mul, hw.1.eq])).sub
      (hwr.smul (by rfl))).sub (isHermitian_one.smul (by rfl))
  have hm_tr : M.trace.re = 0 := by
    have htrWR : (W * R).trace = 0 := by rw [← marginalA_trace, hbalA, trace_zero]
    simp only [M, trace_sub, trace_smul, ht, htrWR, Matrix.trace_one,
      Fintype.card_prod, Fintype.card_fin, Complex.real_smul, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.one_re, Complex.zero_re]
    norm_num [tr2, δ]
  have hm_A : marginalA M = (marginalA W - marginalA (W * W)) - (δ / 3 : ℝ) • (1 : Small) := by
    ext i j
    have hb := congrArg (fun X : Small => X i j) hbalA
    simp only [M, marginalA, Wick.sub, of_apply, Matrix.trace, diag_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Complex.real_smul,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hb ⊢
    rw [hb]
    by_cases hij : i = j <;> simp [hij, Fin.sum_univ_three] <;> ring
  have hm_B : marginalB M = (marginalB W - marginalB (W * W)) - (δ / 3 : ℝ) • (1 : Small) := by
    ext i j
    have hb := congrArg (fun X : Small => X i j) hbalB
    simp only [M, marginalB, Wick.sub, of_apply, Matrix.sum_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Complex.real_smul,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hb ⊢
    rw [hb]
    by_cases hij : i = j <;> simp [hij, Fin.sum_univ_three] <;> ring
  have hp := local_proj_bound hm_herm
  dsimp only at hp
  rw [hm_tr, zero_div, zero_smul, sub_zero, sub_zero, hm_A, hm_B] at hp
  exact hp

theorem defMat_frobSq_lower {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    let δ := 1 - (tr2 W).re
    let YA := (marginalA W - marginalA (W * W)) - (δ / 3 : ℝ) • (1 : Small)
    δ ^ 2 / 9 + (2 / 3 : ℝ) * frobSq YA ≤ frobSq (defMat W) := by
  dsimp only
  let δ := 1 - (tr2 W).re
  let DA := defMat W
  let D0 := DA - (δ / 9 : ℝ) • (1 : Big)
  have htr : DA.trace.re = δ := by rw [trace_defMat hw.1 ht, Complex.sub_re, Complex.one_re]
  have hD0_h : D0.IsHermitian := (defMat_herm hw.1).sub (isHermitian_one.smul (by rfl))
  have hD0_tr : D0.trace.re = 0 := by
    simp only [D0, trace_sub, trace_smul, htr, Matrix.trace_one, Fintype.card_prod,
      Fintype.card_fin, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul]
    norm_num
  have hD0_mA : marginalA D0 = ((marginalA W - marginalA (W * W)) - (δ / 3 : ℝ) • (1 : Small))ᵀ := by
    ext i j
    have hij := congrArg (fun M : Small => M i j) (marginalA_defMat hw.1 ht)
    simp only [D0, marginalA, Wick.sub, of_apply, Matrix.trace, diag_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true, Complex.real_smul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [marginalA, Wick.sub, of_apply, Matrix.trace, diag_apply, transpose_apply] at hij
    change (∑ x : T, defMat W (i, x) (j, x)) -
        ((δ / 9 : ℝ) : ℂ) * ∑ x : T, (if i = j then (1 : ℂ) else 0) = _
    rw [hij]
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    by_cases he : i = j
    · subst j; simp [Fin.sum_univ_three]; ring
    · simp [he, Ne.symm he]
  have hD0_mB : marginalB D0 = (marginalA W - marginalA (W * W)) - (δ / 3 : ℝ) • (1 : Small) := by
    ext i j
    have hij := congrArg (fun M : Small => M i j) (marginalB_defMat hw.1 ht)
    simp only [D0, marginalB, Wick.sub, of_apply, Matrix.sum_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, true_and, Complex.real_smul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [marginalB, Wick.sub, of_apply, Matrix.sum_apply] at hij
    change (∑ x : T, defMat W (x, i) (x, j)) -
        ((δ / 9 : ℝ) : ℂ) * ∑ x : T, (if i = j then (1 : ℂ) else 0) = _
    rw [hij]
    by_cases he : i = j
    · subst j; simp [Fin.sum_univ_three]; ring
    · simp [he]
  have hp := local_proj_bound hD0_h
  dsimp only at hp
  rw [hD0_tr, zero_div, zero_smul, sub_zero, sub_zero, hD0_mA, hD0_mB, frobSq_transpose] at hp
  have hDA_eq : frobSq D0 = frobSq DA - δ ^ 2 / 9 := by
    have h := frobSq_sub_mean_big (defMat_herm hw.1)
    simpa [D0, DA, htr] using h
  linarith [hDA_eq]

/-- Third inequality of `lem:local` for party A:
`R - ‖D_A‖₂²/2 ≥ ‖A_A‖₂⁴ - 2 tr(A_A² E_A) + δ²/18 + ‖Y_A‖₂²/3`. -/
theorem lem_local_R_party_A {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    let δ := 1 - (tr2 W).re
    let AA := marginalA W
    let EA := AA - marginalA (W * W)
    let YA := EA - (δ / 3 : ℝ) • (1 : Small)
    (frobSq AA) ^ 2 - 2 * (AA * AA * EA).trace.re + δ ^ 2 / 18 + frobSq YA / 3 ≤
      frobSq (gramMat W) - frobSq (defMat W) / 2 := by
  dsimp only
  let δ := 1 - (tr2 W).re
  let AA := marginalA W
  let EA := AA - marginalA (W * W)
  let DA := defMat W
  have hAA_h : AA.IsHermitian := marginalA_herm hw.1
  have hEA_h : EA.IsHermitian := (marginalE_pos_A hw ht).1
  have hAT_h : AAᵀ.IsHermitian := by
    ext i j; simpa [conjTranspose_apply, transpose_apply] using hAA_h.apply j i
  have hkron_h : (AAᵀ ⊗ₖ AA).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hAT_h.eq, hAA_h.eq]
  have hDA_h : DA.IsHermitian := defMat_herm hw.1
  have hDA_bp : BlockPositive DA := defMat_blockPositive hw
  have hR : frobSq (gramMat W) = (frobSq AA) ^ 2 - 2 * ((AAᵀ ⊗ₖ AA) * DA).trace.re + frobSq DA := by
    have heq : gramMat W = AAᵀ ⊗ₖ AA - DA := by simp [DA, defMat, AA]
    rw [heq, frobSq_sub_herm hkron_h hDA_h, frobSq_kron, frobSq_transpose, sq]; ring
  -- Bound tr((A_Aᵀ ⊗ A_A) D_A) ≤ tr(A_A² E_A) in an eigenbasis of A_A
  have hcross : ((AAᵀ ⊗ₖ AA) * DA).trace.re ≤ (AA * AA * EA).trace.re := by
    obtain ⟨V, a, hv1, hv2, hAdiag, _⟩ := herm_axes hAA_h
    let U : Big := Vᵀ ⊗ₖ Vᴴ
    have hUh : Uᴴ = (Vᵀ)ᴴ ⊗ₖ V := by
      simp [U, conjTranspose_kronecker, conjTranspose_conjTranspose]
    have hUl : Uᴴ * U = 1 := by
      rw [hUh, ← mul_kronecker_mul]
      have hvt : (Vᵀ)ᴴ * Vᵀ = 1 := by
        have hVt : Vᴴᵀ = (Vᵀ)ᴴ := by ext i j; simp [conjTranspose_apply, transpose_apply]
        have := congrArg Matrix.transpose hv2
        rw [transpose_mul, transpose_one, hVt] at this
        exact this
      rw [hvt, hv2, one_kronecker_one]
    have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
    let D' : Big := U * DA * Uᴴ
    have hD'_diag_nn (r s : T) : 0 ≤ (D' (r, s) (r, s)).re := by
      have h1 : (D' (r, s) (r, s)) =
          star (ket (Pi.single r 1) (Pi.single s 1)) ⬝ᵥ
            (D' *ᵥ ket (Pi.single r 1) (Pi.single s 1)) := by
        simp [ket, dotProduct, mulVec, Fintype.sum_prod_type, Pi.single_apply,
          apply_ite (starRingEnd ℂ)]
      rw [h1]
      have h2 : star (ket (Pi.single r 1) (Pi.single s 1)) ⬝ᵥ
          (D' *ᵥ ket (Pi.single r 1) (Pi.single s 1)) =
          star (Uᴴ *ᵥ ket (Pi.single r 1) (Pi.single s 1)) ⬝ᵥ
            (DA *ᵥ (Uᴴ *ᵥ ket (Pi.single r 1) (Pi.single s 1))) := by
        simp only [D', ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
          conjTranspose_conjTranspose]
      rw [h2]
      have hket : Uᴴ *ᵥ ket (Pi.single r 1) (Pi.single s 1) =
          ket ((Vᵀ)ᴴ *ᵥ Pi.single r 1) (V *ᵥ Pi.single s 1) := by
        rw [hUh]
        funext ⟨i, j⟩
        simp only [ket, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hket]
      exact hDA_bp.2 _ _
    have hU_kron : U * (AAᵀ ⊗ₖ AA) * Uᴴ =
        diagonal (fun i => (a i : ℂ)) ⊗ₖ diagonal (fun i => (a i : ℂ)) := by
      rw [hUh, ← mul_kronecker_mul, ← mul_kronecker_mul]
      have hATdiag : Vᵀ * AAᵀ * (Vᵀ)ᴴ = diagonal (fun i => (a i : ℂ)) := by
        have := congrArg Matrix.transpose hAdiag
        simp only [transpose_mul] at this
        have htd : (diagonal (fun i => (a i : ℂ)))ᵀ = diagonal (fun i => (a i : ℂ)) := by
          ext i j; by_cases hij : i = j <;> simp [diagonal_apply, transpose_apply, hij, eq_comm]
        have hVt : Vᴴᵀ = (Vᵀ)ᴴ := by ext i j; simp [conjTranspose_apply, transpose_apply]
        rw [htd, hVt, ← Matrix.mul_assoc] at this
        exact this
      rw [hATdiag, hAdiag]
    have htr_eq : ((AAᵀ ⊗ₖ AA) * DA).trace =
        ((diagonal (fun i => (a i : ℂ)) ⊗ₖ diagonal (fun i => (a i : ℂ))) * D').trace := by
      rw [← hU_kron]
      calc
        ((AAᵀ ⊗ₖ AA) * DA).trace
          = ((Uᴴ * U) * ((AAᵀ ⊗ₖ AA) * (Uᴴ * U) * DA)).trace := by simp [hUl]
        _ = (U * (AAᵀ ⊗ₖ AA) * Uᴴ * (U * DA * Uᴴ)).trace := by
              rw [show (Uᴴ * U) * ((AAᵀ ⊗ₖ AA) * (Uᴴ * U) * DA) =
                Uᴴ * (U * (AAᵀ ⊗ₖ AA) * Uᴴ * (U * DA)) by simp [Matrix.mul_assoc],
                trace_mul_comm]
              simp only [Matrix.mul_assoc]
    have hrow_diag (r : T) : (marginalA D') r r = (Vᴴ * EA * V) r r := by
      have he : (marginalA D') r r = (D' * (vecMulVec (Pi.single r 1) (star (Pi.single r 1)) ⊗ₖ (1 : Small))).trace := by
        rw [trace_mul_kron_left]
        simp [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply,
          apply_ite (starRingEnd ℂ)]
      rw [he]
      have hconj : (D' * (vecMulVec (Pi.single r 1) (star (Pi.single r 1)) ⊗ₖ (1 : Small))).trace =
          (DA * (((Vᵀ)ᴴ * vecMulVec (Pi.single r 1) (star (Pi.single r 1)) * Vᵀ) ⊗ₖ (V * (1 : Small) * Vᴴ))).trace := by
        calc
          (U * DA * Uᴴ * (vecMulVec (Pi.single r 1) (star (Pi.single r 1)) ⊗ₖ (1 : Small))).trace
            = (DA * (Uᴴ * (vecMulVec (Pi.single r 1) (star (Pi.single r 1)) ⊗ₖ (1 : Small)) * U)).trace := by
                rw [show U * DA * Uᴴ * (vecMulVec (Pi.single r 1) (star (Pi.single r 1)) ⊗ₖ (1 : Small)) =
                  U * (DA * (Uᴴ * (vecMulVec (Pi.single r 1) (star (Pi.single r 1)) ⊗ₖ (1 : Small)))) by
                  simp [Matrix.mul_assoc], trace_mul_comm]
                simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [show U = Vᵀ ⊗ₖ Vᴴ from rfl, hUh, ← mul_kronecker_mul, ← mul_kronecker_mul]
      rw [hconj, Matrix.mul_one, hv2, trace_mul_kron_left, marginalA_defMat hw.1 ht]
      have h1 : ((marginalA W - marginalA (W * W))ᵀ *
          ((Vᵀ)ᴴ * vecMulVec (Pi.single r 1) (star (Pi.single r 1)) * Vᵀ)).trace =
          (Vᵀ * (marginalA W - marginalA (W * W))ᵀ * (Vᵀ)ᴴ *
            vecMulVec (Pi.single r 1) (star (Pi.single r 1))).trace := by
        rw [show (Vᵀ)ᴴ * vecMulVec (Pi.single r 1) (star (Pi.single r 1)) * Vᵀ =
          ((Vᵀ)ᴴ * vecMulVec (Pi.single r 1) (star (Pi.single r 1))) * Vᵀ from rfl,
          trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
        simp [Matrix.mul_assoc]
      rw [h1]
      have h2 : Vᵀ * EAᵀ * (Vᵀ)ᴴ = (Vᴴ * EA * V)ᵀ := by
        have hVt : Vᴴᵀ = (Vᵀ)ᴴ := by ext i j; simp [conjTranspose_apply, transpose_apply]
        calc
          Vᵀ * EAᵀ * (Vᵀ)ᴴ = (EA * V)ᵀ * Vᴴᵀ := by rw [transpose_mul, hVt]
          _ = (Vᴴ * (EA * V))ᵀ := by rw [← transpose_mul]
          _ = (Vᴴ * EA * V)ᵀ := by rw [Matrix.mul_assoc]
      rw [show marginalA W - marginalA (W * W) = EA from rfl, h2]
      simp [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply,
        transpose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun j1 _ => mul_comm _ _
    have hcol_diag (s : T) : (marginalB D') s s = (Vᴴ * EA * V) s s := by
      have he : (marginalB D') s s = (D' * ((1 : Small) ⊗ₖ vecMulVec (Pi.single s 1) (star (Pi.single s 1)))).trace := by
        rw [trace_mul_kron_right]
        simp [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply,
          apply_ite (starRingEnd ℂ)]
      rw [he]
      have hconj : (D' * ((1 : Small) ⊗ₖ vecMulVec (Pi.single s 1) (star (Pi.single s 1)))).trace =
          (DA * (((Vᵀ)ᴴ * (1 : Small) * Vᵀ) ⊗ₖ (V * vecMulVec (Pi.single s 1) (star (Pi.single s 1)) * Vᴴ))).trace := by
        calc
          (U * DA * Uᴴ * ((1 : Small) ⊗ₖ vecMulVec (Pi.single s 1) (star (Pi.single s 1)))).trace
            = (DA * (Uᴴ * ((1 : Small) ⊗ₖ vecMulVec (Pi.single s 1) (star (Pi.single s 1))) * U)).trace := by
                rw [show U * DA * Uᴴ * ((1 : Small) ⊗ₖ vecMulVec (Pi.single s 1) (star (Pi.single s 1))) =
                  U * (DA * (Uᴴ * ((1 : Small) ⊗ₖ vecMulVec (Pi.single s 1) (star (Pi.single s 1))))) by
                  simp [Matrix.mul_assoc], trace_mul_comm]
                simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [show U = Vᵀ ⊗ₖ Vᴴ from rfl, hUh, ← mul_kronecker_mul, ← mul_kronecker_mul]
      have hvt1 : (Vᵀ)ᴴ * Vᵀ = 1 := by
        have hVt : Vᴴᵀ = (Vᵀ)ᴴ := by ext p q; simp [conjTranspose_apply, transpose_apply]
        have := congrArg Matrix.transpose hv2
        rw [transpose_mul, transpose_one, hVt] at this
        exact this
      rw [hconj, Matrix.mul_one, hvt1, trace_mul_kron_right, marginalB_defMat hw.1 ht]
      have h1 : (EA * (V * vecMulVec (Pi.single s 1) (star (Pi.single s 1)) * Vᴴ)).trace =
          (Vᴴ * EA * V * vecMulVec (Pi.single s 1) (star (Pi.single s 1))).trace := by
        calc
          (EA * (V * vecMulVec (Pi.single s 1) (star (Pi.single s 1)) * Vᴴ)).trace
            = ((EA * V * vecMulVec (Pi.single s 1) (star (Pi.single s 1))) * Vᴴ).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Vᴴ * (EA * V * vecMulVec (Pi.single s 1) (star (Pi.single s 1)))).trace :=
                trace_mul_comm _ _
          _ = (Vᴴ * EA * V * vecMulVec (Pi.single s 1) (star (Pi.single s 1))).trace := by
                simp only [Matrix.mul_assoc]
      rw [show marginalA W - marginalA (W * W) = EA from rfl, h1]
      simp [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply,
        apply_ite (starRingEnd ℂ)]
    rw [htr_eq]
    have hsum_eq :
        ((diagonal (fun i => (a i : ℂ)) ⊗ₖ diagonal (fun i => (a i : ℂ))) * D').trace.re =
        ∑ r : T, ∑ s : T, a r * a s * (D' (r, s) (r, s)).re := by
      simp [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, diagonal_apply, Complex.re_sum, mul_assoc]
    rw [hsum_eq]
    have hle : ∑ r : T, ∑ s : T, a r * a s * (D' (r, s) (r, s)).re ≤
        ∑ r : T, ∑ s : T, ((a r ^ 2 + a s ^ 2) / 2) * (D' (r, s) (r, s)).re :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a r - a s)]) (hD'_diag_nn r s)
    refine hle.trans_eq ?_
    have hrow (r : T) : ∑ s : T, (D' (r, s) (r, s)).re = ((Vᴴ * EA * V) r r).re := by
      have := congrArg Complex.re (hrow_diag r)
      simpa [marginalA, Matrix.trace, diag_apply, Wick.sub, Complex.re_sum] using this
    have hcol (s : T) : ∑ r : T, (D' (r, s) (r, s)).re = ((Vᴴ * EA * V) s s).re := by
      have := congrArg Complex.re (hcol_diag s)
      simpa [marginalB, Matrix.sum_apply, Wick.sub, Complex.re_sum] using this
    have hsplit : ∑ r : T, ∑ s : T, ((a r ^ 2 + a s ^ 2) / 2) * (D' (r, s) (r, s)).re =
        ∑ r : T, a r ^ 2 * ((Vᴴ * EA * V) r r).re := by
      calc
        ∑ r : T, ∑ s : T, ((a r ^ 2 + a s ^ 2) / 2) * (D' (r, s) (r, s)).re
          = (1 / 2 : ℝ) * ∑ r : T, a r ^ 2 * (∑ s : T, (D' (r, s) (r, s)).re) +
            (1 / 2 : ℝ) * ∑ s : T, a s ^ 2 * (∑ r : T, (D' (r, s) (r, s)).re) := by
            simp_rw [add_div, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : T, a r ^ 2 * ((Vᴴ * EA * V) r r).re := by
            simp_rw [hrow, hcol]; ring
    rw [hsplit]
    have hA2E : (AA * AA * EA).trace =
        (diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * (Vᴴ * EA * V)).trace := by
      have h1 : Vᴴ * (AA * AA) * V = diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) := by
        have hx : Vᴴ * (AA * AA) * V = (Vᴴ * AA * V) * (Vᴴ * AA * V) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V, hv2, Matrix.one_mul]
        rw [hx, hAdiag, diagonal_mul_diagonal]
        ext i j; simp only [diagonal_apply]; split_ifs <;> push_cast <;> ring
      rw [← h1]
      calc
        (AA * AA * EA).trace = (AA * AA * EA * (V * Vᴴ)).trace := by rw [hv2, Matrix.mul_one]
        _ = (Vᴴ * (AA * AA * EA * V)).trace := by rw [← Matrix.mul_assoc, trace_mul_comm]
        _ = (Vᴴ * (AA * AA) * V * (Vᴴ * EA * V)).trace := by
              rw [show Vᴴ * (AA * AA) * V * (Vᴴ * EA * V) =
                Vᴴ * (AA * AA) * (V * Vᴴ) * EA * V by simp only [Matrix.mul_assoc],
                hv2, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hA2E]
    simp [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum, ← Complex.ofReal_pow]
  have hDA_lo := defMat_frobSq_lower hw ht
  linarith

theorem lem_local_R_party_B {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    let δ := 1 - (tr2 W).re
    let AB := marginalB W
    let EB := AB - marginalB (W * W)
    let YB := EB - (δ / 3 : ℝ) • (1 : Small)
    (frobSq AB) ^ 2 - 2 * (AB * AB * EB).trace.re + δ ^ 2 / 18 + frobSq YB / 3 ≤
      frobSq (gramMat W) - frobSq (defMat (switch W)) / 2 := by
  have h := lem_local_R_party_A (switch_block hw) ((switch_tr W).trans ht)
  have htr2_sw : tr2 (switch W) = tr2 W := by rw [tr2, switch_mul, switch_tr]; rfl
  have hR_sw : frobSq (gramMat (switch W)) = frobSq (gramMat W) := by
    rw [frobSq_eq_tr2 (gramMat_herm _), frobSq_eq_tr2 (gramMat_herm _), tr2_gramMat_switch]
  simpa only [htr2_sw, hR_sw, switch_mul, switch_a] using h

/-! ### Theorem `thm:fourth` (all four bounds of `eq:fourth`) -/

private theorem fourth_party_alg {A E : Small} {t : ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (hAtr : A.trace = 1)
    (hEtr : E.trace = ((1 - t : ℝ) : ℂ)) (ht : 0 < t) :
    let δ := 1 - t
    let X := A - (1 / 3 : ℝ) • (1 : Small)
    let Y := E - (δ / 3 : ℝ) • (1 : Small)
    (t / 3 : ℝ) * frobSq (X - (1 / t : ℝ) • Y) - (5 / 12 + 1 / (3 * t)) * frobSq Y ≤
      (1 / 2 : ℝ) * ((frobSq A) ^ 2 - 2 * (A * A * E).trace.re + δ ^ 2 / 18 +
        frobSq Y / 3 - δ ^ 2 / 2 - frobSq E) - (t ^ 2 / 18 - 4 * δ ^ 2 / 9) := by
  dsimp only
  let δ := 1 - t
  let X := A - (1 / 3 : ℝ) • (1 : Small)
  let Y := E - (δ / 3 : ℝ) • (1 : Small)
  have hX : X.IsHermitian := hA.sub (isHermitian_one.smul (by rfl))
  have hY : Y.IsHermitian := hE.sub (isHermitian_one.smul (by rfl))
  have hXtr : X.trace = 0 := by
    simp only [X, trace_sub, trace_smul, hAtr, Complex.real_smul, Matrix.trace_one,
      Fintype.card_fin]; norm_num
  have hYtr : Y.trace = 0 := by
    simp only [Y, trace_sub, trace_smul, hEtr, Complex.real_smul, Matrix.trace_one,
      Fintype.card_fin]
    exact Complex.ext (by simp; ring) (by simp)
  have hfA : frobSq A = 1 / 3 + frobSq X := by
    have h := frobSq_sub_mean_small hA
    rw [hAtr, Complex.one_re] at h
    change frobSq X = frobSq A - 1 ^ 2 / 3 at h
    linarith
  have hfE : frobSq E = δ ^ 2 / 3 + frobSq Y := by
    have h := frobSq_sub_mean_small hE
    rw [hEtr, Complex.ofReal_re] at h
    change frobSq Y = frobSq E - δ ^ 2 / 3 at h
    linarith
  have hA2E : (A * A * E).trace.re =
      δ / 9 + (2 / 3 : ℝ) * (X * Y).trace.re + (δ / 3 : ℝ) * frobSq X +
      (X * X * Y).trace.re := by
    have hAeq : A = X + (1 / 3 : ℝ) • (1 : Small) := by simp [X]
    have hEeq : E = Y + (δ / 3 : ℝ) • (1 : Small) := by simp [Y]
    have hA2 : A * A = X * X + (2 / 3 : ℝ) • X + (1 / 9 : ℝ) • (1 : Small) := by
      rw [hAeq, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; ring
    rw [hA2, hEeq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, trace_add, trace_smul, hXtr, hYtr,
      Matrix.trace_one, Fintype.card_fin, smul_zero, add_zero,
      Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul]
    rw [show (X * X).trace.re = frobSq X from (frobSq_eq_tr2 hX).symm]
    norm_num; ring
  have hmid : (1 / 2 : ℝ) * ((frobSq A) ^ 2 - 2 * (A * A * E).trace.re + δ ^ 2 / 18 +
      frobSq Y / 3 - δ ^ 2 / 2 - frobSq E) - (t ^ 2 / 18 - 4 * δ ^ 2 / 9) =
      (t / 3 : ℝ) * frobSq X + (frobSq X) ^ 2 / 2 - (2 / 3 : ℝ) * (X * Y).trace.re -
      (X * X * Y).trace.re - frobSq Y / 3 := by
    rw [hfA, hfE, hA2E]
    change _ = _
    dsimp only [δ]; ring
  rw [hmid]
  have hcs := quartic_cauchy_schwarz hX hXtr hY hYtr
  have hcomp : frobSq (X - (1 / t : ℝ) • Y) =
      frobSq X - (2 / t : ℝ) * (X * Y).trace.re + (1 / t ^ 2 : ℝ) * frobSq Y := by
    rw [frobSq_sub_herm hX (hY.smul (by rfl)), frobSq_smul, Matrix.mul_smul, trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul]
    ring
  rw [hcomp]
  have htne : t ≠ 0 := ht.ne'
  have hcancel : (t / 3 : ℝ) * (frobSq X - (2 / t : ℝ) * (X * Y).trace.re +
      (1 / t ^ 2 : ℝ) * frobSq Y) - (5 / 12 + 1 / (3 * t)) * frobSq Y =
      (t / 3 : ℝ) * frobSq X - (2 / 3 : ℝ) * (X * Y).trace.re - (5 / 12 : ℝ) * frobSq Y := by
    field_simp [htne]; ring
  linarith

/-- First bound of `thm:fourth` (`eq:fourth`), valid for every trace-1 block-positive `W`. -/
theorem thm_fourth_bound1 {W : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    {k z : ℝ} (hz : 0 ≤ z)
    (hprod : ∃ a b : C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      z ≤ (star (ket a b) ⬝ᵥ (W *ᵥ ket a b)).re)
    (hk : (∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalA (W * W) *ᵥ v)).re) ∨
          (∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalB (W * W) *ᵥ v)).re)) :
    let t := (tr2 W).re
    let δ := 1 - t
    G_fun k z t - 2 * δ ^ 2 ≤ (tr4 W).re + (tr4 (revA W)).re - 10 * t ^ 2 / 9 := by
  dsimp only
  obtain ⟨_, _, _, _, hgauss⟩ := lem_gaussian hw ht
  have hgram := lem_gram hw ht hz hprod hk
  have hlocY := lem_local_Y_general hw ht
  have hDA : frobSq (defMat W) ≤ (1 - (tr2 W).re) ^ 2 := defMat_frobSq_le hw ht
  have hDB : frobSq (defMat (switch W)) ≤ (1 - (tr2 W).re) ^ 2 := by
    have h := defMat_frobSq_le (switch_block hw) ((switch_tr W).trans ht)
    have htr2_sw : tr2 (switch W) = tr2 W := by rw [tr2, switch_mul, switch_tr]; rfl
    rwa [htr2_sw] at h
  have hfEA : frobSq (marginalA W - marginalA (W * W)) =
      (1 - (tr2 W).re) ^ 2 / 3 +
        frobSq ((marginalA W - marginalA (W * W)) - ((1 - (tr2 W).re) / 3 : ℝ) • (1 : Small)) := by
    have h := frobSq_sub_mean_small (marginalE_pos_A hw ht).1
    rw [marginalE_trace_A_herm hw.1 ht, Complex.ofReal_re] at h
    linarith
  have hfEB : frobSq (marginalB W - marginalB (W * W)) =
      (1 - (tr2 W).re) ^ 2 / 3 +
        frobSq ((marginalB W - marginalB (W * W)) - ((1 - (tr2 W).re) / 3 : ℝ) • (1 : Small)) := by
    have h := frobSq_sub_mean_small (marginalE_pos_B hw ht).1
    rw [marginalE_trace_B_herm hw.1 ht, Complex.ofReal_re] at h
    linarith
  linarith

/-- Second bound of `thm:fourth` (`eq:fourth`), at a contact. -/
theorem thm_fourth_bound2 {W R : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    (hwr : (W * R).IsHermitian)
    (hbalA : marginalA (W * R) = 0) (hbalB : marginalB (W * R) = 0) (α : ℝ)
    {k z : ℝ} (hz : 0 ≤ z)
    (hprod : ∃ a b : C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      z ≤ (star (ket a b) ⬝ᵥ (W *ᵥ ket a b)).re)
    (hk : (∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalA (W * W) *ᵥ v)).re) ∨
          (∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalB (W * W) *ᵥ v)).re)) :
    let t := (tr2 W).re
    let δ := 1 - t
    let Z := frobSq (W - W * W - α • (W * R) - (δ / 9 : ℝ) • (1 : Big))
    G_fun k z t - 4 * δ ^ 2 / 3 - 3 * Z / 2 ≤
      (tr4 W).re + (tr4 (revA W)).re - 10 * t ^ 2 / 9 := by
  dsimp only
  obtain ⟨_, _, _, _, hgauss⟩ := lem_gaussian hw ht
  have hgram := lem_gram hw ht hz hprod hk
  have hlocY := lem_local_Y_contact hw ht hwr hbalA hbalB α
  have hDA : frobSq (defMat W) ≤ (1 - (tr2 W).re) ^ 2 := defMat_frobSq_le hw ht
  have hDB : frobSq (defMat (switch W)) ≤ (1 - (tr2 W).re) ^ 2 := by
    have h := defMat_frobSq_le (switch_block hw) ((switch_tr W).trans ht)
    have htr2_sw : tr2 (switch W) = tr2 W := by rw [tr2, switch_mul, switch_tr]; rfl
    rwa [htr2_sw] at h
  have hfEA : frobSq (marginalA W - marginalA (W * W)) =
      (1 - (tr2 W).re) ^ 2 / 3 +
        frobSq ((marginalA W - marginalA (W * W)) - ((1 - (tr2 W).re) / 3 : ℝ) • (1 : Small)) := by
    have h := frobSq_sub_mean_small (marginalE_pos_A hw ht).1
    rw [marginalE_trace_A_herm hw.1 ht, Complex.ofReal_re] at h
    linarith
  have hfEB : frobSq (marginalB W - marginalB (W * W)) =
      (1 - (tr2 W).re) ^ 2 / 3 +
        frobSq ((marginalB W - marginalB (W * W)) - ((1 - (tr2 W).re) / 3 : ℝ) • (1 : Small)) := by
    have h := frobSq_sub_mean_small (marginalE_pos_B hw ht).1
    rw [marginalE_trace_B_herm hw.1 ht, Complex.ofReal_re] at h
    linarith
  linarith

/-- Shared completed-square intermediate bound for bounds 3 and 4 of `thm:fourth`. -/
private theorem fourth_completed_squares {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    let t := (tr2 W).re
    let δ := 1 - t
    let XA := marginalA W - (1 / 3 : ℝ) • (1 : Small)
    let XB := marginalB W - (1 / 3 : ℝ) • (1 : Small)
    let YA := (marginalA W - marginalA (W * W)) - (δ / 3 : ℝ) • (1 : Small)
    let YB := (marginalB W - marginalB (W * W)) - (δ / 3 : ℝ) • (1 : Small)
    (-8 * δ ^ 2 / 9) +
      ((t / 3 : ℝ) * frobSq (XA - (1 / t : ℝ) • YA) - (5 / 12 + 1 / (3 * t)) * frobSq YA) +
      ((t / 3 : ℝ) * frobSq (XB - (1 / t : ℝ) • YB) - (5 / 12 + 1 / (3 * t)) * frobSq YB) ≤
      (tr4 W).re + (tr4 (revA W)).re - 10 * t ^ 2 / 9 := by
  dsimp only
  have ht_pos : 0 < (tr2 W).re := by linarith [(purity_bounds hw ht).1]
  obtain ⟨_, _, _, _, hgauss⟩ := lem_gaussian hw ht
  have hlocA := lem_local_R_party_A hw ht
  have hlocB := lem_local_R_party_B hw ht
  have halgA := fourth_party_alg (marginalA_herm hw.1) (marginalE_pos_A hw ht).1
    ((marginalA_trace W).trans ht) (marginalE_trace_A_herm hw.1 ht) ht_pos
  have halgB := fourth_party_alg (marginalB_herm hw.1) (marginalE_pos_B hw ht).1
    ((marginalB_trace W).trans ht) (marginalE_trace_B_herm hw.1 ht) ht_pos
  linarith

/-- Third bound of `thm:fourth` (`eq:fourth`), at a contact. -/
theorem thm_fourth_bound3 {W R : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    (hwr : (W * R).IsHermitian)
    (hbalA : marginalA (W * R) = 0) (hbalB : marginalB (W * R) = 0) (α : ℝ) :
    let t := (tr2 W).re
    let δ := 1 - t
    let Z := frobSq (W - W * W - α • (W * R) - (δ / 9 : ℝ) • (1 : Big))
    (-8 * δ ^ 2 / 9) - (5 / 4 + 1 / t) * Z ≤
      (tr4 W).re + (tr4 (revA W)).re - 10 * t ^ 2 / 9 := by
  dsimp only
  have ht_pos : 0 < (tr2 W).re := by linarith [(purity_bounds hw ht).1]
  have hmid := fourth_completed_squares hw ht
  have hlocY := lem_local_Y_contact hw ht hwr hbalA hbalB α
  have hsqA := mul_nonneg (div_nonneg ht_pos.le (by norm_num : (0 : ℝ) ≤ 3))
    (frobSq_nonneg ((marginalA W - (1 / 3 : ℝ) • (1 : Small)) -
      (1 / (tr2 W).re : ℝ) • ((marginalA W - marginalA (W * W)) -
        ((1 - (tr2 W).re) / 3 : ℝ) • (1 : Small))))
  have hsqB := mul_nonneg (div_nonneg ht_pos.le (by norm_num : (0 : ℝ) ≤ 3))
    (frobSq_nonneg ((marginalB W - (1 / 3 : ℝ) • (1 : Small)) -
      (1 / (tr2 W).re : ℝ) • ((marginalB W - marginalB (W * W)) -
        ((1 - (tr2 W).re) / 3 : ℝ) • (1 : Small))))
  have hcoef : 0 ≤ (5 / 12 + 1 / (3 * (tr2 W).re) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlocY hcoef
  have heq : (5 / 12 + 1 / (3 * (tr2 W).re) : ℝ) * (3 *
      frobSq (W - W * W - α • (W * R) - ((1 - (tr2 W).re) / 9 : ℝ) • (1 : Big))) =
      (5 / 4 + 1 / (tr2 W).re) *
      frobSq (W - W * W - α • (W * R) - ((1 - (tr2 W).re) / 9 : ℝ) • (1 : Big)) := by
    field_simp [ht_pos.ne']; ring
  linarith

/-- Fourth bound of `thm:fourth` (`eq:fourth`), requiring `λ_max(K_j) ≥ k` on both parties. -/
theorem thm_fourth_bound4 {W R : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    (hwr : (W * R).IsHermitian)
    (hbalA : marginalA (W * R) = 0) (hbalB : marginalB (W * R) = 0) (α k : ℝ)
    (hkA : ∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalA (W * W) *ᵥ v)).re)
    (hkB : ∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (marginalB (W * W) *ᵥ v)).re) :
    let t := (tr2 W).re
    let δ := 1 - t
    let f := max (k - t / 3) 0
    let Z := frobSq (W - W * W - α • (W * R) - (δ / 9 : ℝ) • (1 : Big))
    (-8 * δ ^ 2 / 9) - (5 / 4 + (1 + δ ^ 2) / t) * Z + t * f ^ 2 / 2 ≤
      (tr4 W).re + (tr4 (revA W)).re - 10 * t ^ 2 / 9 := by
  dsimp only
  have ht_pos : 0 < (tr2 W).re := by linarith [(purity_bounds hw ht).1]
  let t := (tr2 W).re
  let δ := 1 - t
  let f := max (k - t / 3) 0
  have hparty (A K : Small) (hA : A.IsHermitian) (hK : K.IsHermitian)
      (hKtr : K.trace = (t : ℂ))
      (hk : ∃ v : C, star v ⬝ᵥ v = 1 ∧ k ≤ (star v ⬝ᵥ (K *ᵥ v)).re) :
      let X := A - (1 / 3 : ℝ) • (1 : Small)
      let Y := (A - K) - (δ / 3 : ℝ) • (1 : Small)
      (t / 4 : ℝ) * f ^ 2 - (δ ^ 2 / (3 * t)) * frobSq Y ≤
        (t / 3 : ℝ) * frobSq (X - (1 / t : ℝ) • Y) := by
    dsimp only
    let X := A - (1 / 3 : ℝ) • (1 : Small)
    let Y := (A - K) - (δ / 3 : ℝ) • (1 : Small)
    let D := K - (t / 3 : ℝ) • (1 : Small)
    have hD_h : D.IsHermitian := hK.sub (isHermitian_one.smul (by rfl))
    have hY_h : Y.IsHermitian := (hA.sub hK).sub (isHermitian_one.smul (by rfl))
    have hD_tr : D.trace = 0 := by
      simp only [D, trace_sub, trace_smul, hKtr, Complex.real_smul, Matrix.trace_one,
        Fintype.card_fin]
      exact Complex.ext (by simp) (by simp)
    have hsplit : X - (1 / t : ℝ) • Y = D - (δ / t : ℝ) • Y := by
      ext i j
      simp only [X, Y, D, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      dsimp only [δ]; push_cast; field_simp [htne]; ring
    have hhalf : (1 / 2 : ℝ) * frobSq D - (δ ^ 2 / t ^ 2) * frobSq Y ≤
        frobSq (D - (δ / t : ℝ) • Y) := by
      have hnn := frobSq_nonneg (D - (2 * δ / t : ℝ) • Y)
      rw [frobSq_sub_herm hD_h (hY_h.smul (by rfl)), frobSq_smul,
        Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at hnn
      rw [frobSq_sub_herm hD_h (hY_h.smul (by rfl)), frobSq_smul,
        Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
      have hsq : (2 * δ / t : ℝ) ^ 2 = 4 * (δ / t) ^ 2 := by ring
      have hcr : (2 * δ / t : ℝ) * (D * Y).trace.re = 2 * (δ / t * (D * Y).trace.re) := by ring
      have hd : δ ^ 2 / t ^ 2 = (δ / t) ^ 2 := by ring
      rw [hsq, hcr] at hnn; rw [hd]; linarith
    have hf_max : ∃ v : C, star v ⬝ᵥ v = 1 ∧ f ≤ (star v ⬝ᵥ (D *ᵥ v)).re := by
      by_cases hkf : 0 ≤ k - t / 3
      · obtain ⟨v, hv1, hvk⟩ := hk
        refine ⟨v, hv1, ?_⟩
        rw [show f = max (k - t / 3) 0 from rfl, max_eq_left hkf]
        simp only [D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          Complex.sub_re, Complex.real_smul, Complex.ofReal_re, hv1, mul_one]
        linarith
      · push Not at hkf
        obtain ⟨U, d, hu1, hu2, hdiag, hanti⟩ := herm_axes hD_h
        have htr : d 0 + d 1 + d 2 = 0 := by
          have h1 := congrArg (fun M : Small => M.trace.re) hdiag
          rw [trace_mul_cycle, hu2, Matrix.one_mul, hD_tr, Complex.zero_re, Matrix.trace_diagonal,
            Fin.sum_univ_three] at h1
          simpa using h1.symm
        have hd0 : 0 ≤ d 0 := by
          linarith [hanti (show (0 : T) ≤ 1 by decide), hanti (show (0 : T) ≤ 2 by decide)]
        refine ⟨U.col 0, ?_, ?_⟩
        · have := congrArg (fun M : Small => M 0 0) hu1
          simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply, col_apply]
            using this
        · have := congrArg (fun M : Small => (M 0 0).re) hdiag
          have hl : (Uᴴ * D * U) 0 0 = star (U.col 0) ⬝ᵥ (D *ᵥ U.col 0) := by
            simp [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
              col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          rw [hl] at this
          simp only [diagonal_apply_eq, Complex.ofReal_re] at this
          rw [show f = max (k - t / 3) 0 from rfl, max_eq_right hkf.le, this]
          exact hd0
    have hD_norm : (3 / 2 : ℝ) * f ^ 2 ≤ frobSq D :=
      traceless_max_eig_frobSq hD_h hD_tr (le_max_right _ _) hf_max
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left hhalf (div_nonneg ht_pos.le (by norm_num : (0 : ℝ) ≤ 3))
    have hmul2 := mul_le_mul_of_nonneg_left hD_norm (div_nonneg ht_pos.le (by norm_num : (0 : ℝ) ≤ 6))
    have heq1 : (t / 3 : ℝ) * ((δ ^ 2 / t ^ 2) * frobSq Y) = (δ ^ 2 / (3 * t)) * frobSq Y := by
      field_simp [ht_pos.ne']
    linarith
  have hKA_tr : (marginalA (W * W)).trace = (t : ℂ) := by
    rw [marginalA_trace]; exact Complex.ext rfl (tr2_im_zero hw.1)
  have hKB_tr : (marginalB (W * W)).trace = (t : ℂ) := by
    rw [marginalB_trace]; exact Complex.ext rfl (tr2_im_zero hw.1)
  have hW2_h : (W * W).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hw.1.eq]
  have hpA := hparty (marginalA W) (marginalA (W * W)) (marginalA_herm hw.1)
    (marginalA_herm hW2_h) hKA_tr hkA
  have hpB := hparty (marginalB W) (marginalB (W * W)) (marginalB_herm hw.1)
    (marginalB_herm hW2_h) hKB_tr hkB
  have hmid := fourth_completed_squares hw ht
  have hlocY := lem_local_Y_contact hw ht hwr hbalA hbalB α
  have hcoef : 0 ≤ (5 / 12 + 1 / (3 * t) + δ ^ 2 / (3 * t) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlocY hcoef
  have heq : (5 / 12 + 1 / (3 * t) + δ ^ 2 / (3 * t) : ℝ) *
      (3 * frobSq (W - W * W - α • (W * R) - (δ / 9 : ℝ) • (1 : Big))) =
      (5 / 4 + (1 + δ ^ 2) / t) *
      frobSq (W - W * W - α • (W * R) - (δ / 9 : ℝ) • (1 : Big)) := by
    field_simp [ht_pos.ne']; ring
  linarith

/-! ### Instantiations on `Qutrit.Joint.Witness` and `Qutrit.Joint.ContactPair` -/

theorem orbit_tr4 {V : Frame} (hv : Unitary V) (w : Spec) :
    (tr4 (orbit V w)).re = ∑ i, w i ^ 4 := by
  rw [tr4, orbit_prod hv, orbit_prod hv, orbit_prod hv, orbit_trace hv, Complex.ofReal_re]
  simp only [total, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `lem:gaussian` instantiated on any `Qutrit.Joint.Witness V w`. -/
theorem witness_gaussian {V : Frame} {w : Spec} (hw : Joint.Witness V w) :
    let W := orbit V w
    let t := squareSum w
    let δ := 1 - t
    let Q := ∑ i, w i ^ 4
    let Q' := (tr4 (revA W)).re
    let EA := marginalA W - marginalA (W * W)
    let EB := marginalB W - marginalB (W * W)
    let DA := defMat W
    let DB := defMat (switch W)
    let R := frobSq (gramMat W)
    BlockPositive DA ∧ BlockPositive DB ∧
    DA.trace = (δ : ℂ) ∧ DB.trace = (δ : ℂ) ∧
    t ^ 2 + (1 / 2 : ℝ) *
      ((R - δ ^ 2 / 2 - frobSq EA - frobSq DA / 2) +
       (R - δ ^ 2 / 2 - frobSq EB - frobSq DB / 2)) ≤ Q + Q' := by
  have hp : BlockPositive (orbit V w) := orbit_positive hw.2.2.2
  have ht1 : (orbit V w).trace = 1 := by rw [orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one]
  have h := lem_gaussian hp ht1
  simpa only [orbit_tr2 hw.1, orbit_tr4 hw.1] using h

/-- First bound of `thm:fourth` instantiated on any `Qutrit.Joint.Witness V w`. -/
theorem witness_fourth_bound1 {V : Frame} {w : Spec} (hw : Joint.Witness V w)
    {k z : ℝ} (hz : 0 ≤ z)
    (hprod : ∃ a b : C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      z ≤ (star (ket a b) ⬝ᵥ (orbit V w *ᵥ ket a b)).re)
    (hk : (∃ v : C, star v ⬝ᵥ v = 1 ∧
            k ≤ (star v ⬝ᵥ (marginalA (orbit V (w * w)) *ᵥ v)).re) ∨
          (∃ v : C, star v ⬝ᵥ v = 1 ∧
            k ≤ (star v ⬝ᵥ (marginalB (orbit V (w * w)) *ᵥ v)).re)) :
    let t := squareSum w
    let δ := 1 - t
    G_fun k z t - 2 * δ ^ 2 ≤ (∑ i, w i ^ 4) + (tr4 (revA (orbit V w))).re - 10 * t ^ 2 / 9 := by
  have hp : BlockPositive (orbit V w) := orbit_positive hw.2.2.2
  have ht1 : (orbit V w).trace = 1 := by rw [orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one]
  have h := thm_fourth_bound1 hp ht1 hz hprod (by rwa [orbit_prod hw.1])
  simpa only [orbit_tr2 hw.1, orbit_tr4 hw.1] using h

/-- All four inequalities of `thm:fourth` (`eq:fourth`) instantiated on a
`Qutrit.Joint.ContactPair V u x` (using `Balanced V u x`). -/
theorem contactPair_fourth {V : Frame} {u x : Spec} (hc : Joint.ContactPair V u x)
    (α : ℝ) {k z : ℝ} (hz : 0 ≤ z)
    (hprod : ∃ a b : C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      z ≤ (star (ket a b) ⬝ᵥ (orbit V u *ᵥ ket a b)).re)
    (hkA : ∃ v : C, star v ⬝ᵥ v = 1 ∧
      k ≤ (star v ⬝ᵥ (marginalA (orbit V (u * u)) *ᵥ v)).re)
    (hkB : ∃ v : C, star v ⬝ᵥ v = 1 ∧
      k ≤ (star v ⬝ᵥ (marginalB (orbit V (u * u)) *ᵥ v)).re) :
    let W := orbit V u
    let t := squareSum u
    let δ := 1 - t
    let f := max (k - t / 3) 0
    let Q := ∑ i, u i ^ 4
    let Q' := (tr4 (revA W)).re
    let Z := frobSq (W - orbit V (u * u) - α • orbit V (x * u) - (δ / 9 : ℝ) • (1 : Big))
    (1 / 9 ≤ t ∧ t < 1) ∧
    G_fun k z t - 2 * δ ^ 2 ≤ Q + Q' - 10 * t ^ 2 / 9 ∧
    G_fun k z t - 4 * δ ^ 2 / 3 - 3 * Z / 2 ≤ Q + Q' - 10 * t ^ 2 / 9 ∧
    -8 * δ ^ 2 / 9 - (5 / 4 + 1 / t) * Z ≤ Q + Q' - 10 * t ^ 2 / 9 ∧
    -8 * δ ^ 2 / 9 - (5 / 4 + (1 + δ ^ 2) / t) * Z + t * f ^ 2 / 2 ≤
      Q + Q' - 10 * t ^ 2 / 9 := by
  have hw := hc.1
  have hbal := hc.2.2.2.2.2.2.2.2.1
  have hp : BlockPositive (orbit V u) := orbit_positive hw.2.2.2
  have ht1 : (orbit V u).trace = 1 := by rw [orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one]
  have hprod_ux : orbit V u * orbit V x = orbit V (x * u) := by
    rw [orbit_prod hw.1, mul_comm u x]
  have hwr_herm : (orbit V u * orbit V x).IsHermitian := by rw [hprod_ux]; exact orbit_herm V _
  have hbalA : marginalA (orbit V u * orbit V x) = 0 := by rw [hprod_ux]; exact hbal.1
  have hbalB : marginalB (orbit V u * orbit V x) = 0 := by rw [hprod_ux]; exact hbal.2
  have hkA' : ∃ v : C, star v ⬝ᵥ v = 1 ∧
      k ≤ (star v ⬝ᵥ (marginalA (orbit V u * orbit V u) *ᵥ v)).re := by rwa [orbit_prod hw.1]
  have hkB' : ∃ v : C, star v ⬝ᵥ v = 1 ∧
      k ≤ (star v ⬝ᵥ (marginalB (orbit V u * orbit V u) *ᵥ v)).re := by rwa [orbit_prod hw.1]
  have h1 := thm_fourth_bound1 hp ht1 hz hprod (Or.inl hkA')
  have h2 := thm_fourth_bound2 hp ht1 hwr_herm hbalA hbalB α hz hprod (Or.inl hkA')
  have h3 := thm_fourth_bound3 hp ht1 hwr_herm hbalA hbalB α
  have h4 := thm_fourth_bound4 hp ht1 hwr_herm hbalA hbalB α k hkA' hkB'
  have hlo : 1 / 9 ≤ squareSum u := by
    have := (purity_bounds hp ht1).1
    rwa [orbit_tr2 hw.1] at this
  refine ⟨⟨hlo, hc.2.2.2.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [orbit_tr2 hw.1, orbit_tr4 hw.1] at h1; exact h1
  · rw [orbit_tr2 hw.1, orbit_tr4 hw.1, orbit_prod hw.1, hprod_ux] at h2; exact h2
  · rw [orbit_tr2 hw.1, orbit_tr4 hw.1, orbit_prod hw.1, hprod_ux] at h3; exact h3
  · rw [orbit_tr2 hw.1, orbit_tr4 hw.1, orbit_prod hw.1, hprod_ux] at h4; exact h4

/-- Contact version of bounds 1–3 of `thm:fourth`, requiring `λ_max(K_j) ≥ k`
on only one party (matching `a22886` Theorem `thm:fourth`). -/
theorem contactPair_fourth_one_party {V : Frame} {u x : Spec} (hc : Joint.ContactPair V u x)
    (α : ℝ) {k z : ℝ} (hz : 0 ≤ z)
    (hprod : ∃ a b : C, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
      z ≤ (star (ket a b) ⬝ᵥ (orbit V u *ᵥ ket a b)).re)
    (hk : (∃ v : C, star v ⬝ᵥ v = 1 ∧
            k ≤ (star v ⬝ᵥ (marginalA (orbit V (u * u)) *ᵥ v)).re) ∨
          (∃ v : C, star v ⬝ᵥ v = 1 ∧
            k ≤ (star v ⬝ᵥ (marginalB (orbit V (u * u)) *ᵥ v)).re)) :
    let W := orbit V u
    let t := squareSum u
    let δ := 1 - t
    let Q := ∑ i, u i ^ 4
    let Q' := (tr4 (revA W)).re
    let Z := frobSq (W - orbit V (u * u) - α • orbit V (x * u) - (δ / 9 : ℝ) • (1 : Big))
    G_fun k z t - 2 * δ ^ 2 ≤ Q + Q' - 10 * t ^ 2 / 9 ∧
    G_fun k z t - 4 * δ ^ 2 / 3 - 3 * Z / 2 ≤ Q + Q' - 10 * t ^ 2 / 9 ∧
    -8 * δ ^ 2 / 9 - (5 / 4 + 1 / t) * Z ≤ Q + Q' - 10 * t ^ 2 / 9 := by
  have hw := hc.1
  have hbal := hc.2.2.2.2.2.2.2.2.1
  have hp : BlockPositive (orbit V u) := orbit_positive hw.2.2.2
  have ht1 : (orbit V u).trace = 1 := by rw [orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one]
  have hprod_ux : orbit V u * orbit V x = orbit V (x * u) := by
    rw [orbit_prod hw.1, mul_comm u x]
  have hwr_herm : (orbit V u * orbit V x).IsHermitian := by rw [hprod_ux]; exact orbit_herm V _
  have hbalA : marginalA (orbit V u * orbit V x) = 0 := by rw [hprod_ux]; exact hbal.1
  have hbalB : marginalB (orbit V u * orbit V x) = 0 := by rw [hprod_ux]; exact hbal.2
  have hk' : (∃ v : C, star v ⬝ᵥ v = 1 ∧
        k ≤ (star v ⬝ᵥ (marginalA (orbit V u * orbit V u) *ᵥ v)).re) ∨
      (∃ v : C, star v ⬝ᵥ v = 1 ∧
        k ≤ (star v ⬝ᵥ (marginalB (orbit V u * orbit V u) *ᵥ v)).re) := by
    rwa [orbit_prod hw.1]
  refine ⟨?_, ?_, ?_⟩
  · have h := thm_fourth_bound1 hp ht1 hz hprod hk'
    rw [orbit_tr2 hw.1, orbit_tr4 hw.1] at h; exact h
  · have h := thm_fourth_bound2 hp ht1 hwr_herm hbalA hbalB α hz hprod hk'
    rw [orbit_tr2 hw.1, orbit_tr4 hw.1, orbit_prod hw.1, hprod_ux] at h; exact h
  · have h := thm_fourth_bound3 hp ht1 hwr_herm hbalA hbalB α
    rw [orbit_tr2 hw.1, orbit_tr4 hw.1, orbit_prod hw.1, hprod_ux] at h; exact h

#print axioms traceless_quartic_eq
#print axioms G_fun_mono_k
#print axioms G_fun_mono_z
#print axioms G_fun_anti_t
#print axioms lem_gram
#print axioms lem_local_Y_general
#print axioms lem_local_Y_contact
#print axioms lem_local_R_party_A
#print axioms lem_local_R_party_B
#print axioms thm_fourth_bound1
#print axioms thm_fourth_bound2
#print axioms thm_fourth_bound3
#print axioms thm_fourth_bound4
#print axioms witness_gaussian
#print axioms witness_fourth_bound1
#print axioms contactPair_fourth_one_party
#print axioms contactPair_fourth
end Qutrit.Fourth
