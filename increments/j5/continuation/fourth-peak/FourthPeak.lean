import WideScalar

/-! A spectral use of the two fourth moments. The estimates in this
file are purely scalar and apply to any finite collection of real
entries. The lower bound for the joint fourth moment comes from the
two-qutrit operator argument of a22886. -/
noncomputable section
namespace Qutrit.WideResidual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fourth_upper (y : ι → ℝ) {B : ℝ} (hb : 0 ≤ B) (hy : ∀ i, y i ^ 2 ≤ B)
    (ht : (∑ i, y i ^ 2) ≤ 1) : ∑ i, y i ^ 4 ≤ B := by
  have h (i : ι) : y i^4 ≤ B*y i^2 := by
    linear_combination mul_le_mul_of_nonneg_right (hy i) (sq_nonneg (y i))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum] at hh
  exact hh.trans (mul_le_of_le_one_right hb ht)

theorem fourth_peak {y : ι → ℝ} {k : ι} (hmax : ∀ i, y i ≤ y k)
    (hl : ∀ i, -(1/2) ≤ y i) (hp : (∑ i, y i^2) ≤ 1) (h₄ : 3/4 < ∑ i, y i^4) :
    12/13 < y k := by
  have ht : 3/4 < y k^2 := by
    by_contra! hh
    apply h₄.not_ge
    apply fourth_upper y (by norm_num) _ hp
    intro i
    rcases le_total (y i) 0 with h|h
    · nlinarith [hl i]
    · exact (pow_le_pow_left₀ h (hmax i) 2).trans hh
  have hu : y k^2 ≤ 1 := (Finset.single_le_sum (f := fun i => y i^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans hp
  have h (i : ι) : y i ^ 4 ≤ (1-y k^2)*y i^2 +
      (if i = k then (2*y k^2-1)*y k^2 else 0) := by
    by_cases hi : i = k
    · rw [hi,if_pos rfl]; exact le_of_eq (by ring)
    rw [if_neg hi,add_zero]
    have hh : y i ^ 2 + y k ^ 2 ≤ 1 := (pair_sq hi).trans hp
    linear_combination mul_le_mul_of_nonneg_right hh (sq_nonneg (y i))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at hh
  by_contra! hn
  have hs : y k^2 ≤ (12/13)^2 := by nlinarith [hl k]
  have hd := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (12/13)^2 + y k^2 - 1 by linarith)
  linarith only [hh,h₄,hd,mul_le_of_le_one_right (sub_nonneg.mpr hu) hp]

theorem force_fourth {w y : ι → ℝ} {P : ℝ}
    (hl : ∀ i, -(1/2) ≤ w i) (hu : ∀ i, w i ≤ 59/100)
    (hp : (∑ i, w i^2) = P) (hp₀ : 199/200 ≤ P) (hp₁ : P ≤ 1)
    (hg : -(2*(1-P)^2) ≤ (∑ i, w i^4) + (∑ i, y i^4) - 10*P^2/9) :
    3/4 < ∑ i, y i^4 := by
  have h₄ := fourth_upper w (sq_nonneg (59/100))
    (fun i => by nlinarith [hl i,hu i]) (hp.trans_le hp₁)
  have h₅ := mul_nonneg (sub_nonneg.mpr hp₀) (show 0 ≤ 2-P by linarith)
  linarith only [hg,h₄,h₅,hp₀]

theorem force_weight {w z : ι → ℝ} {k : ι} (hp : (∑ i, w i^2) ≤ 1)
    (hu : (∑ i, z i^2) = 1) (hd : 12/13 ≤ ∑ i, w i*z i)
    (hw : w k ≤ 59/100) : z k ≤ 16/17 := by
  by_contra! hn
  have h₀ : 0 ≤ z k := by linarith
  have h (i : ι) : 6*(w i*z i) ≤ w i^2+9*z i^2 +
      (if i = k then 6*(59/100)*z k-9*z k^2 else 0) := by
    by_cases he : i = k
    · rw [he,if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_right hw h₀,sq_nonneg (w k)]
    rw [if_neg he,add_zero]
    linarith only [sq_nonneg (w i-3*z i)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hu,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at hh
  linarith only [hh,hp,hd,hn,sq_nonneg (z k-16/17)]

#print axioms fourth_upper
#print axioms fourth_peak
#print axioms force_fourth
#print axioms force_weight
end Qutrit.WideResidual
