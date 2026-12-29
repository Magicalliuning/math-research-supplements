import Arc711
import FourthGap

/-! Top-two consequence of the whole 7,1,1 arc. The bound is strict
at the adjusted joint contact because its normalization is below one. -/
noncomputable section
open Matrix
open scoped Real
namespace Qutrit.U711
open Joint Wick

def endpoint : ℝ := √2 - 1
def beta : ℝ := (1 + √2)/2

theorem endpoint_pos : 0 < endpoint := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold endpoint
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

theorem endpoint_eq : 1-endpoint^2 = 2*endpoint := by
  unfold endpoint
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem endpoint_mul : 2*endpoint*beta = 1 := by
  unfold endpoint beta
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem two_largest {V : Frame} (hv : Unitary V) {w : Spec}
    (hw : total w = 1) (hb : Block V w) : w 8 + w 7 ≤ beta := by
  have ht := top_pair endpoint_pos.le endpoint_eq.ge hv hw hb
  rw [endpoint_eq,← mul_add] at ht
  exact le_of_mul_le_mul_left (ht.trans_eq endpoint_mul.symm)
    (mul_pos (by norm_num) endpoint_pos)

theorem curved_cap {V : Frame} {w : Spec} (h : Witness V w)
    (hc : w 7 ≤ endpoint * w 8) : w 7 ^ 2 ≤ w 8 * (1 - w 8) := by
  have hp := top_positive h.2.1 h.2.2.1
  have hn : 0 ≤ w 7 :=
    (Segre.fifth h.1 h.2.1 h.2.2.2).trans (h.2.1 (by decide))
  let b := w 7 / w 8
  have h1 : b ≤ endpoint := (div_le_iff₀ hp).mpr hc
  have h2 : 0 ≤ b := div_nonneg hn hp.le
  have h3 : 2*b ≤ 1-b^2 := by
    linarith only [pow_le_pow_left₀ h2 h1 2,h1,endpoint_eq]
  have he := top_pair h2 h3 h.1 h.2.2.1 h.2.2.2
  unfold b at he
  field_simp at he
  linarith

theorem strict_cap {V : Frame} {w : Spec} (h : Witness V w)
    (hr : Relative V w) (hn : w 0 < 0) : w 8 + w 7 < beta := by
  obtain ⟨r,hr,hb⟩ := hr
  let y : Spec := fun i => w i - r * negPart w i
  have he := (boundary_all endpoint_pos.le endpoint_eq.ge V h.1).evaluate
    ((block_iff V y).mp hb)
  rw [spectral_equal h.1] at he
  change 0 ≤ price (dropTwo _ _) y at he
  have hh (i : Fin 9) (hi : 4 ≤ i) : y i = w i := by
    have hi' := (Segre.fifth h.1 h.2.1 h.2.2.2).trans (h.2.1 hi)
    simp [y,negPart,max_eq_left (neg_nonpos.mpr hi')]
  have ht : total y = 1 - r * debt w := by
    have hw := h.2.2.1
    unfold total at hw ⊢
    simp only [y,Finset.sum_sub_distrib,← Finset.mul_sum,hw,debt]
  have hd : 0 < debt w := Finset.sum_pos' (fun _ _ => le_max_left _ _)
    ⟨0,Finset.mem_univ _,(neg_pos.mpr hn).trans_le (le_max_right _ _)⟩
  rw [drop_price,endpoint_eq,hh 8 (by decide),hh 7 (by decide),ht] at he
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) endpoint_pos.le)
  rw [endpoint_mul]
  linarith only [he,mul_pos hr hd]

theorem top_reduced :
    (¬ DensityQuestion) ↔ ∃ V w x s A, Restricted V w x s A ∧ x 6 < x 0 ∧
      w 8 + w 7 ≤ beta ∧ (w 7 ≤ endpoint * w 8 → w 7 ^ 2 ≤ w 8 * (1-w 8)) ∧
      ∃ u, ContactPair V u x ∧ u 8 + u 7 < beta := by
  rw [restricted_iff]
  constructor
  · rintro ⟨V,w,x,s,A,h⟩
    have hex : Exposure V w x s A := h.1
    obtain ⟨c,hc,hp⟩ := hex.contact
    have hx := hp.2.2.2.2.1.1
    have ht : x 6 < x 0 := (hx.1 (by decide : (0 : Fin 9) ≤ 6)).lt_of_ne
      fun he => hp.bad (first_seven hx he.symm _ hp.1.1)
    have hw := hex.witness
    exact ⟨V,w,x,s,A,h,ht,two_largest hw.1 hw.2.2.1 hw.2.2.2,curved_cap hw,
      _,hp,strict_cap hp.1 hp.2.1 hp.2.2.1⟩
  · rintro ⟨V,w,x,s,A,h,_⟩
    exact ⟨V,w,x,s,A,h⟩

#check top_reduced
#print axioms two_largest
#print axioms curved_cap
#print axioms strict_cap
#print axioms top_reduced
end Qutrit.U711
