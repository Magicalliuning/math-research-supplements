import Mixture
/-! The joint contact of a22886/low-dim-ASEP-APPT, section 1.
We parameterize by the fraction s of each negative magnitude removed.
The scalar action is the maximum of two linear functions. -/
noncomputable section
open Matrix
namespace Qutrit.Joint

def cut (s : ℝ) (w : Spec) : Spec := fun i => max (w i) ((1-s)*w i)
def debt (w : Spec) : ℝ := ∑ i, negPart w i

theorem cut_mono {w : Spec} (ho : Monotone w) {s : ℝ} (hs : s ≤ 1) :
    Monotone (cut s w) := fun _ _ h => max_le_max (ho h)
      (mul_le_mul_of_nonneg_left (ho h) (sub_nonneg.mpr hs))

theorem cut_eq {s : ℝ} (hs : 0 ≤ s) (w : Spec) (i : Fin 9) :
    cut s w i = w i + s * negPart w i := by
  unfold cut negPart
  rcases le_total 0 (w i) with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),max_eq_left (by linarith [mul_nonneg hs h])]
    ring
  · rw [max_eq_right (neg_nonneg.mpr h),max_eq_right (by linarith [mul_nonpos_of_nonneg_of_nonpos hs h])]
    ring

theorem cut_total {s : ℝ} (hs : 0 ≤ s) (w : Spec) :
    total (cut s w) = total w + s*debt w := by
  simp only [total,cut_eq hs,Finset.sum_add_distrib,← Finset.mul_sum,debt]

theorem debt_nn (w : Spec) : 0 ≤ debt w := Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem cap {V : Frame} {w : Spec} (hv : Unitary V) (hw : total w = 1) (hb : Block V w)
    (i : Fin 9) : w i ^ 2 ≤ 1 :=
  le_trans (Finset.single_le_sum (f:=fun j => w j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (unit_purity hv hw hb)

theorem top_positive {w : Spec} (ho : Monotone w) (hw : total w = 1) : 0 < w 8 := by
  have he : total w ≤ ∑ _ : Fin 9, w 8 := Finset.sum_le_sum fun i _ => ho (Fin.le_last i)
  simp [hw] at he
  linarith

theorem cut_lower {w x : Spec} (ho : Monotone w) (hw : total w = 1) (hc : w 8 ≤ 1)
    (hx : Feasible x) {s : ℝ} (hs : 0 ≤ s) :
    x 8 + (s*x 7-(x 0-x 7))*debt w ≤ price x (cut s w) := by
  have hr : x 8 = x 7 * total w + ∑ i : Fin 9, if i = 8 then x 8-x 7 else 0 := by
    simp [hw]
  have hL : x 8 + (s*x 7-(x 0-x 7))*debt w =
      ∑ i, (x 7*w i + (if i = 8 then x 8-x 7 else 0) +
        (s*x 7-(x 0-x 7))*negPart w i) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    exact congrArg (fun z => z+(s*x 7-(x 0-x 7))*debt w) hr
  rw [hL,price]
  apply Finset.sum_le_sum
  intro i _
  rw [cut_eq hs]
  by_cases hi : i = 8
  · subst i
    rw [if_pos rfl,negPart,max_eq_left (neg_nonpos.mpr (top_positive ho hw).le)]
    linarith only [mul_nonneg (sub_nonneg.mpr (hx.1 (show (7:Fin 9) ≤ 8 by decide)))
      (sub_nonneg.mpr hc)]
  rw [if_neg hi]
  have h7 := sub_nonneg.mpr (hx.1 (by omega : i ≤ (7 : Fin 9)))
  have h0 := sub_nonneg.mpr (hx.1 (Fin.zero_le i))
  have hn : 0 ≤ negPart w i := le_max_left _ _
  have hp : 0 ≤ w i + negPart w i := by
    linarith only [show -w i ≤ negPart w i from le_max_right _ _]
  linarith only [mul_nonneg h7 hp,mul_nonneg h0 hn,mul_nonneg (mul_nonneg hs h7) hn]

theorem cut_negative {w x : Spec} (ho : Monotone w) (hw : total w = 1) (hc : w 8 ≤ 1)
    (hx : Feasible x) {s : ℝ} (hs : 0 ≤ s) (hn : price x (cut s w) < 0) :
    s*x 7 < x 0-x 7 := by
  by_contra! h
  exact hn.not_ge ((add_nonneg (hx.2.1 8)
    (mul_nonneg (sub_nonneg.mpr h) (debt_nn w))).trans (cut_lower ho hw hc hx hs))

theorem positive_seventh {x : Spec} (hx : x ∈ sectionOne) : 0 < x 7 := by
  rcases (hx.1.2.1 8).eq_or_lt with he|he
  · rw [← flat_of_zero hx.1 he.symm,hx.2]; norm_num
  · exact he.trans_le (hx.1.1 (by decide))

theorem cut_purity {V : Frame} {w : Spec} (hv : Unitary V) (hw : total w = 1)
    (hb : Block V w) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    squareSum (cut s w) ≤ 1 := by
  apply le_trans _ (unit_purity hv hw hb)
  apply Finset.sum_le_sum
  intro i _
  rw [cut_eq hs,negPart]
  rcases le_total 0 (w i) with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),mul_zero,add_zero]
  · rw [max_eq_right (neg_nonneg.mpr h)]
    have he : 0 ≤ s*w i ^ 2 := mul_nonneg hs (sq_nonneg _)
    linarith only [he,mul_nonneg (sub_nonneg.mpr ht) he]

theorem cut_block {V : Frame} {w : Spec} (hb : Block V w) (s : ℝ) :
    Block V (cut s w) := by
  intro a b
  exact le_trans (hb a b) (Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Complex.normSq_nonneg _))

#print axioms cut_lower
#print axioms cut_purity
end Qutrit.Joint
