import Gram

/-! Support functions of sums of purifications, including singular marginals. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder

variable {H K : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

def mass (X : Matrix H K ℂ) : ℝ := (X * Xᴴ).trace.re

def pairing (X Y : Matrix H K ℂ) : ℝ := (Xᴴ * Y).trace.re

omit [DecidableEq H] [DecidableEq K] in
theorem pairing_self (X : Matrix H K ℂ) : pairing X X = mass X := by
  rw [pairing, mass, trace_mul_comm]

omit [DecidableEq H] [DecidableEq K] in
theorem pairing_symm (X Y : Matrix H K ℂ) : pairing X Y = pairing Y X := by
  have ht := trace_conjTranspose (Xᴴ * Y)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at ht
  rw [pairing, pairing, ht]
  rfl

omit [DecidableEq H] [DecidableEq K] in
theorem tangent (X Y : Matrix H K ℂ) : 2 * pairing X Y - mass X ≤ mass Y := by
  have h := Complex.re_le_re (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, Complex.zero_re, Complex.sub_re,
    Complex.sub_re, Complex.sub_re] at h
  change 0 ≤ pairing X X - pairing X Y - (pairing Y X - pairing Y Y) at h
  rw [pairing_self, pairing_self, pairing_symm Y X] at h
  linarith

theorem padded (X : Matrix H K ℂ) (A : Matrix H H ℂ)
    (hg : A * Aᴴ = X * Xᴴ) :
    ∃ L : Matrix H (H ⊕ K) ℂ, L * Lᴴ = 1 ∧ A * L = fromCols 0 X := by
  obtain ⟨U, hu, h⟩ := right_unitary (fromCols A (0 : Matrix H K ℂ))
    (fromCols (0 : Matrix H H ℂ) X) (by
      simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hg])
  let J := fromCols (1 : Matrix H H ℂ) (0 : Matrix H K ℂ)
  refine ⟨J * U, ?_, ?_⟩
  · have hu' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc J U, hu', Matrix.mul_one]
    simp [J, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  · rw [← Matrix.mul_assoc]
    simpa [J, mul_fromCols] using h

omit [DecidableEq K] in
theorem aligned_le (R : Matrix H H ℂ) (hr : R.PosSemidef) (L M : Matrix H K ℂ)
    (hl : L * Lᴴ = 1) (hm : M * Mᴴ = 1) :
    (Lᴴ * R * M).trace.re ≤ R.trace.re := by
  let D := root R
  have hd : Dᴴ * D = R := by
    rw [show Dᴴ = D from (root_pos R).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hr.nonneg
  have h := tangent (D * L) (D * M)
  have mm (V : Matrix H K ℂ) (hv : V * Vᴴ = 1) : mass (D * V) = R.trace.re := by
    rw [mass, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D V, hv, Matrix.mul_one,
      trace_mul_comm, hd]
  rw [mm L hl, mm M hm, pairing, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Lᴴ,
    hd] at h
  linarith

def fidelity (P A R : Matrix H H ℂ) : ℝ :=
  (root (Aᴴ * P * R * (Aᴴ * P)ᴴ)).trace.re

theorem square_alignment (P A B : Matrix H H ℂ) :
    ∃ U : Matrix H H ℂ, U ∈ unitaryGroup H ℂ ∧
      Aᴴ * P * (B * U) = root (Aᴴ * P * (B * Bᴴ) * (Aᴴ * P)ᴴ) := by
  obtain ⟨U, hu, he⟩ := polar_right (Aᴴ * P * B)
  refine ⟨U, hu, ?_⟩
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using he

theorem overlap_bound (P A : Matrix H H ℂ) (S X : Matrix H K ℂ)
    (hs : A * Aᴴ = S * Sᴴ) :
    pairing S (P * X) ≤ fidelity P A (X * Xᴴ) := by
  let B := root (X * Xᴴ)
  have hb : B * Bᴴ = X * Xᴴ := root_gram (posSemidef_self_mul_conjTranspose X)
  obtain ⟨U, hu, eq⟩ := square_alignment P A B
  have hu' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have hbu : B * U * (B * U)ᴴ = X * Xᴴ := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B U, hu', Matrix.mul_one, hb]
  obtain ⟨L, hl, hL⟩ := padded S A hs
  obtain ⟨M, hm, hM⟩ := padded X (B * U) hbu
  have bound := aligned_le _ (root_pos (Aᴴ * P * (B * Bᴴ) * (Aᴴ * P)ᴴ)) L M hl hm
  rw [← eq, show Lᴴ * (Aᴴ * P * (B * U)) * M = (A * L)ᴴ * (P * (B * U * M)) by
    simp only [conjTranspose_mul, Matrix.mul_assoc], hL, hM, eq, hb] at bound
  rw [trace_mul_comm, mul_fromCols, Matrix.mul_zero, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows, Matrix.zero_mul, zero_add, trace_mul_comm] at bound
  exact bound

variable {I : Type} [Fintype I]

def benefit (P A : Matrix H H ℂ) (R : I → Matrix H H ℂ) : ℝ :=
  2 * ∑ i, fidelity P A (R i) - mass A

/-- Compress an arbitrary rectangular list to its positive square sum factor.
No bound on the number of columns is needed. -/
theorem upper_list (P : Matrix H H ℂ) (X : I → Matrix H K ℂ) :
    ∃ A : Matrix H H ℂ, A.PosSemidef ∧
      mass (∑ i, P * X i) ≤ benefit P A (fun i => X i * (X i)ᴴ) := by
  let S := ∑ i, P * X i
  let A := root (S * Sᴴ)
  have h : A * Aᴴ = S * Sᴴ := root_gram (posSemidef_self_mul_conjTranspose S)
  refine ⟨A, root_pos _, ?_⟩
  have hb : mass S ≤ ∑ i, fidelity P A (X i * (X i)ᴴ) := by
    rw [← pairing_self, show pairing S S = ∑ i, pairing S (P * X i) by
      unfold pairing
      conv_lhs => arg 1; arg 1; arg 2; unfold S
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum]]
    exact Finset.sum_le_sum fun i _ => overlap_bound P A S (X i) h
  have he : mass A = mass S := by rw [mass, mass, h]
  change mass S ≤ _
  rw [benefit, he]
  linarith only [hb]

/-- For each prescribed test factor, choose unitaries on the small space simultaneously. -/
theorem lower_list (P A : Matrix H H ℂ) (B : I → Matrix H H ℂ) :
    ∃ U : I → Matrix H H ℂ, (∀ i, U i ∈ unitaryGroup H ℂ) ∧
      benefit P A (fun i => B i * (B i)ᴴ) ≤ mass (∑ i, P * (B i * U i)) := by
  choose U hu he using fun i => square_alignment P A (B i)
  refine ⟨U, hu, ?_⟩
  have h := tangent A (∑ i, P * (B i * U i))
  rw [pairing, Matrix.mul_sum, trace_sum, Complex.re_sum] at h
  simp_rw [← Matrix.mul_assoc Aᴴ P, he] at h
  exact h

end Clone2
