import ExpBit

/-! The envelope uses an elementary scale chosen afresh in each
restriction. No limits or optional stopping are required. -/
noncomputable section
open Finset FairCube Real
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {H : ℕ} {A u m y : ℝ}

lemma major_min (ha : 2 ≤ A) (hy : A ≤ y) (hu : 0 ≤ u) (hm : 0 ≤ m) :
    A^(H+1)*u/2 ≤ major H A y u m := by
  have hy' : 0 < y := by linarith
  have ha' : 0 < A := by linarith
  have hh : 1/y ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (ha.trans hy)
  have hp : u/2 ≤ (1-1/y)*u + m/y^(H+6) := by
    linarith only [mul_le_mul_of_nonneg_right hh hu,
      show 0 ≤ m/y^(H+6) by positivity]
  unfold major
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ A^(H+1))]

lemma major_scale (ha : 2 ≤ A) (hu : 0 < u) (hm : A^(H+5)*u < m) :
    ∃ z : ℝ, A ≤ z ∧ z^(H+5)*u=2*m ∧ major H A z u m = A^(H+1)*((1-1/(2*z))*u) := by
  have ha' : 0 < A := by linarith
  have hm' : 0 < m := lt_trans (by positivity) hm
  let z := (2*m/u)^((↑(H+5:ℕ):ℝ)⁻¹)
  have hz : 0 < z := rpow_pos_of_pos (by positivity) _
  have he : z^(H+5) = 2*m/u := rpow_inv_natCast_pow (by positivity) (by omega)
  have hi : z^(H+5)*u = 2*m := (eq_div_iff hu.ne').mp he
  have hl : A ≤ z := by
    apply (pow_le_pow_iff_left₀ ha'.le hz.le (by omega : H+5 ≠ 0)).mp
    apply le_of_mul_le_mul_right _ hu
    linarith only [hi,hm,hm']
  refine ⟨z,hl,hi,?_⟩
  unfold major
  congr 1
  rw [show H+6=H+5+1 by omega,pow_succ z (H+5)]
  field_simp
  linarith only [hi]

lemma adjust_scale (ha : 2 ≤ A) (hu : 0 < u) (hm : A^(H+5)*u < m) (hy : A ≤ y) :
    ∃ w : ℝ, A ≤ w ∧ w^(H+5)*u ≤ 2^(H+6)*m ∧ major H A w u m ≤ major H A y u m := by
  obtain ⟨z,hz,he,hv⟩ := major_scale ha hu hm
  have ha' : 0 < A := by linarith
  have hz' : 0 < z := ha'.trans_le hz
  have hy' : 0 < y := ha'.trans_le hy
  have hm' : 0 < m := lt_trans (by positivity) hm
  rcases le_or_gt y (2*z) with hi|hi
  · refine ⟨y,hy,?_,le_rfl⟩
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy'.le hi (H+5)) hu.le
    rw [mul_pow,mul_assoc,he] at hh
    rw [show H+6=H+5+1 by omega,pow_succ (2:ℝ) (H+5)]
    linarith only [hh]
  refine ⟨z,hz,?_,?_⟩
  · have hh : (2:ℝ) ≤ 2^(H+6) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ H+6 by omega)
    rw [he]
    exact mul_le_mul_of_nonneg_right hh hm'.le
  rw [hv,major]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := one_div_le_one_div_of_le (by positivity) hi.le
  linarith only [mul_le_mul_of_nonneg_right hh hu.le,
    show 0 ≤ m/y^(H+6) by positivity]

#print axioms adjust_scale
end OMA.S_half_connected_spanning_subgraphs.CutFlower
