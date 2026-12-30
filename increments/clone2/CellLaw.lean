import Attain
import Algebra

/-! Local equations on the sixteen cell marginals. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H : Type} [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
theorem scale_pair (r : ℝ) (X Y : Op H) : pairing X (r • Y) = r * pairing X Y := by
  simp only [pairing, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

omit [DecidableEq H] in
theorem variational_rigid (D Y : Op H) {t : ℝ} (ht : 0 < t)
    (h : ∀ W : Op H, 2 * pairing W Y - t * mass W ≤ 2 * pairing D Y - t * mass D) :
    Y = t • D := by
  have he := h (t⁻¹ • Y)
  rw [pairing_symm, scale_pair, pairing_self, scale_mass] at he
  have he' := mul_le_mul_of_nonneg_left he ht.le
  have hd : t * (2 * (t⁻¹ * mass Y) - t * (t⁻¹ ^ 2 * mass Y)) = mass Y := by
    field_simp
    ring
  rw [hd] at he'
  have hz : mass (Y - t • D) = 0 := by
    apply le_antisymm _ (mass_nn _)
    rw [mass_sub, scale_mass, scale_pair, pairing_symm Y D]
    linarith only [he']
  have hp := posSemidef_self_mul_conjTranspose (Y - t • D)
  have h0 := (Complex.le_def.mp hp.trace_nonneg).2
  exact sub_eq_zero.mp (self_mul_conjTranspose_eq_zero.mp
    (hp.trace_eq_zero_iff.mp (Complex.ext hz h0.symm)))

def localGain (Z : Hubs H) (x : Cell) (t : ℝ) (R : Op H) : ℝ :=
  2 * returnAt Z x R - t * R.trace.re

theorem law_of_local_max (Z : Hubs H) (x : Cell) (D : Op H) {t : ℝ} (ht : 0 < t)
    (hm : ∀ W : Op H, localGain Z x t (W * Wᴴ) ≤ localGain Z x t (D * Dᴴ)) :
    flux Z x D = t • (Dᴴ * D) := by
  obtain ⟨Y, hy, he, hh⟩ := realize_flux Z x D
  have h : Y = t • D := by
    apply variational_rigid D Y ht
    intro W
    rw [he]
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (hh W) (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans (hm W)
  rw [← hy, h, Matrix.mul_smul]

theorem local_sum (Z : Hubs H) (R : Cell → Op H) (t : ℝ) :
    ∑ x, localGain Z x t (R x) = payoff R Z - t * weight R + quadratic Z := by
  simp only [payoff_cells, weight, localGain, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

def CellEquations (R : Cell → Op H) (Z : Hubs H) (t : ℝ) : Prop :=
  ∀ x, flux Z x (root (R x)) = t • R x

theorem simultaneous_cells (R : Cell → Op H) (Z : Hubs H)
    (hr : ∀ x, (R x).PosSemidef) {t : ℝ} (ht : 0 < t)
    (he : payoff R Z = t * weight R)
    (hb : ∀ S : Cell → Op H, (∀ x, (S x).PosSemidef) → payoff S Z ≤ t * weight S) :
    CellEquations R Z t := by
  classical
  intro x
  have hloc (W : Op H) : localGain Z x t (W * Wᴴ) ≤ localGain Z x t (R x) := by
    let S := Function.update R x (W * Wᴴ)
    have hs (i) : (S i).PosSemidef := by
      by_cases hi : i = x
      · subst i
        simpa [S] using posSemidef_self_mul_conjTranspose W
      · simpa [S,hi] using hr i
    have hh : (∑ i, localGain Z i t (S i)) ≤ ∑ i, localGain Z i t (R i) := by
      rw [local_sum, local_sum, he, sub_self, zero_add]
      linarith only [hb S hs]
    have hz : (∑ i ∈ Finset.univ.erase x, localGain Z i t (S i)) =
        ∑ i ∈ Finset.univ.erase x, localGain Z i t (R i) :=
      Finset.sum_congr rfl fun i hi => by simp only [S, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase Finset.univ (fun i => localGain Z i t (R i)) (Finset.mem_univ x), hz,
      add_le_add_iff_right] at hh
    simpa [S] using hh
  have h := law_of_local_max Z x (root (R x)) ht (fun W => by
    rw [root_gram (hr x)]; exact hloc W)
  have hg : (root (R x))ᴴ * root (R x) = R x := by
    rw [(root_pos _).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hr x).nonneg
  rwa [hg] at h

end Clone2
