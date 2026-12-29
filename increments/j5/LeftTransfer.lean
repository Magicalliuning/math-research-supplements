import LeftBudget

/-! The two costs from the common allocation can be transferred to an
arbitrary mixture of the first column's two row weights. -/
noncomputable section
open scoped Real
namespace Qutrit.U171
open U711

theorem interpolate_product {x y X Y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {c : ℝ} (h0 : c ≤ x*y) (h1 : c ≤ X*Y) :
    c ≤ ((1-r)*x+r*X)*((1-r)*y+r*Y) := by
  have hh : 2*c ≤ x*Y+X*y := by
    by_cases hc : 0 ≤ c
    · have he := mul_le_mul h0 h1 hc (mul_nonneg hx hy)
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [he,sq_nonneg (x*Y-X*y)]
    · linarith [mul_nonneg hx hY,mul_nonneg hX hy]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (sub_nonneg.mpr hr1) hr),
    mul_le_mul_of_nonneg_left h0 (sq_nonneg (1-r)),mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]

theorem harmonic_chord {r m v α : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hv : 0 < v) (hm : 0 < m) (ha : 0 ≤ α) :
    α/((1-r)*v+r*m) ≤ (1-r)*(α/v)+r*(α/m) := by
  have h0 := sub_nonneg.mpr hr1
  have hp : 0 < (1-r)*v+r*m := by
    rcases hr.eq_or_lt with h|h
    · rw [← h]; simpa
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 hv.le) (mul_pos h hm)
  field_simp
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha hr) h0) (sq_nonneg (v-m))]

theorem endpoint_gap {e f A B C r : ℝ}
    (he : 0 < e) (hf : 0 < f) (ha : 0 < A) (hb : 0 < B) (hc : e ≤ C)
    (hfee : A/e+B/f ≤ 1)
    (hbase : (1-C)*A ≥ B * (1-r)^2)
    (hr2 : r^2 = C-A) :
    (C-e)*(1-f) ≤ (1-e)*(C-B) := by
  have hp : 0 < 1-A/e := by linarith [div_pos hb hf]
  let d := 1-A/e
  have hd : 0 < d := hp
  have hd1 : 0 < 1-d := by unfold d; linarith [div_pos ha he]
  have hB : B ≤ d*f := (div_le_iff₀ hf).mp (by unfold d;linarith)
  have hA : A = (1-d)*e := by unfold d; rw [sub_sub_cancel,div_mul_cancel₀ _ he.ne']
  have hgap : 0 ≤ d*(1-C)*e + B*(r^2-d) := by
    apply nonneg_of_mul_nonneg_right _ hd1
    have ht := mul_le_mul_of_nonneg_left hbase hd.le
    rw [hA] at ht
    linarith only [ht,mul_nonneg hb.le (sq_nonneg (d-r))]
  have hh : 0 ≤ (1-C)*e - (1-e)*B + (C-e)*f := by
    apply nonneg_of_mul_nonneg_right _ hd
    rw [hr2] at hgap
    linarith only [hgap,mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hc),
      congrArg (fun a => B*a) hA]
  linarith only [hh]

theorem transfer_left {e f A B C r U : ℝ} (he : 0 < e) (hf : 0 < f)
    (ha : 0 < A) (hb : 0 < B) (hc : e ≤ C) (hfc : f ≤ C) (hc1 : C ≤ 1)
    (hfee : A/e+B/f ≤ 1) (hbase : (1-C)*A ≥ B*(1-r)^2)
    (hr2 : r^2 = C-A) (hdet : U ≤ (C-e)*(1-f)) {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ 1) :
    ∃ l : ℝ, 0 < l ∧ l ≤ C ∧ A*u/e+B/l ≤ 1 ∧
      U ≤ (1-e-(1-C)*u)*(1-l-(1-C)*(1-u)) := by
  let l := (1-u)*B+u*f
  have hn := sub_nonneg.mpr ht
  have hb' : B ≤ f := (div_le_one hf).mp (by linarith [div_nonneg ha.le he.le])
  have hl : 0 < l := by
    unfold l;linarith only [mul_le_mul_of_nonneg_left hb' hu,hb]
  have hl1 : l ≤ C := by
    unfold l;linarith only [mul_le_mul_of_nonneg_left (hb'.trans hfc) hn,
      mul_le_mul_of_nonneg_left hfc hu]
  refine ⟨l,hl,hl1,?_,?_⟩
  · have hh := harmonic_chord hu ht hb hf hb.le
    rw [div_self hb.ne'] at hh
    rw [mul_comm A u,mul_div_assoc]
    linarith only [show B/l ≤ (1-u)*1+u*(B/f) from hh,
      mul_le_mul_of_nonneg_left hfee hu]
  · have h0 := endpoint_gap he hf ha hb hc hfee hbase hr2
    have hp := interpolate_product (sub_nonneg.mpr (hc.trans hc1))
      (sub_nonneg.mpr (hb'.trans hfc)) (sub_nonneg.mpr hc)
      (sub_nonneg.mpr (hfc.trans hc1)) hu ht (hdet.trans h0) hdet
    unfold l
    linarith only [hp]

#print axioms interpolate_product
#print axioms harmonic_chord
#print axioms endpoint_gap
#print axioms transfer_left
end Qutrit.U171
