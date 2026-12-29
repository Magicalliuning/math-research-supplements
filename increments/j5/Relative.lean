import MatrixCut

/-! Relative positivity means that some positive multiple of the entire
negative part can still be subtracted on product vectors. It does not
assert a positive lower bound on products in the kernel. -/
noncomputable section
open Matrix
namespace Qutrit.Joint

def Relative (V : Frame) (u : Spec) : Prop := ∃ r : ℝ, 0 < r ∧
  Block V (fun i => u i - r*negPart u i)

theorem part_cut {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) (w : Spec) (i : Fin 9) :
    negPart (cut s w) i = (1-s) * negPart w i := by
  rw [negPart,cut_eq hs]
  unfold negPart
  rcases le_total 0 (w i) with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),mul_zero,add_zero,max_eq_left (neg_nonpos.mpr h),mul_zero]
  · rw [max_eq_right (neg_nonneg.mpr h)]
    have he : -(w i + s * -w i) = (1-s)* -w i := by ring
    rw [he,max_eq_right (mul_nonneg (sub_nonneg.mpr ht) (neg_nonneg.mpr h))]

theorem relative_of_cut {V : Frame} {w : Spec} (hb : Block V w) {s : ℝ}
    (hs : 0 < s) (ht : s < 1) {c : ℝ} (hc : 0 < c) :
    Relative V (c • cut s w) := by
  have hp := sub_pos.mpr ht
  refine ⟨s/(1-s),div_pos hs hp,?_⟩
  have he : (fun i => (c • cut s w) i - s/(1-s)*negPart (c • cut s w) i) = c • w := by
    funext i
    have hi : negPart (c • cut s w) i = c*negPart (cut s w) i := by
      simp only [negPart,Pi.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ hc.le,mul_zero,mul_neg]
    rw [hi,part_cut hs.le ht.le,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,cut_eq hs.le]
    field_simp
    ring
  rw [he]; exact block_scale hb hc.le

theorem price_back {V : Frame} {u x : Spec} (hv : Unitary V) (hr : Relative V u)
    (hu : u 0 < 0) (hx : x ∈ sectionOne) (hz : price x u = 0) :
    ¬ Sep (orbit V x) := by
  obtain ⟨r,hr,hb⟩ := hr
  apply returns_bad hv hb
  have hp : 0 < ∑ i, x i * negPart u i := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hx.1.2.1 i) (le_max_left _ _))
    exact ⟨0,Finset.mem_univ _,by rw [hx.2,one_mul]; exact (neg_pos.mpr hu).trans_le (le_max_right _ _)⟩
  have he (i : Fin 9) : x i * (u i-r*negPart u i) = x i*u i-r*(x i*negPart u i) := by ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  exact sub_neg.mpr (hz.trans_lt (mul_pos hr hp))

theorem first_negative {x w : Spec} {s : ℝ} (ho : Monotone w) (hw : total w = 1)
    (hx : Feasible x) (hp : 0 < x 8) (hz : price x (cut s w) = 0) : w 0 < 0 := by
  by_contra! h
  have hnn (i : Fin 9) : 0 ≤ cut s w i :=
    (h.trans (ho (Fin.zero_le i))).trans (le_max_left _ _)
  have hpos : 0 < price x (cut s w) := Finset.sum_pos'
    (fun i _ => mul_nonneg (hx.2.1 i) (hnn i))
    ⟨8,Finset.mem_univ _,mul_pos hp ((top_positive ho hw).trans_le (le_max_left _ _))⟩
  exact hpos.ne' hz

theorem cut_first {s : ℝ} (ht : s < 1) {w : Spec} (hw : w 0 < 0)
    {c : ℝ} (hc : 0 < c) : (c • cut s w) 0 < 0 :=
  mul_neg_of_pos_of_neg hc (max_lt hw (mul_neg_of_pos_of_neg (sub_pos.mpr ht) hw))

theorem total_gain {s : ℝ} (hs : 0 < s) {w : Spec} (hw : total w = 1)
    (h0 : w 0 < 0) : 1 < total (cut s w) := by
  rw [cut_total hs.le,hw]
  have hp : 0 < debt w := Finset.sum_pos' (fun _ _ => le_max_left _ _)
    ⟨0,Finset.mem_univ _,(neg_pos.mpr h0).trans_le (le_max_right _ _)⟩
  exact lt_add_of_pos_right _ (mul_pos hs hp)

theorem purity_drop {V : Frame} {w : Spec} (h : Witness V w) {s c : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ 1) (hc : 0 < c) (hc1 : c < 1) :
    squareSum (c • cut s w) < 1 := by
  have he : squareSum (c • cut s w) = c^2 * squareSum (cut s w) := by
    simp [squareSum,mul_pow,Finset.mul_sum]
  rw [he]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (cut_purity h.1 h.2.2.1 h.2.2.2 hs ht) (sq_nonneg _))
  nlinarith

#print axioms price_back
#print axioms relative_of_cut
#print axioms purity_drop
end Qutrit.Joint
