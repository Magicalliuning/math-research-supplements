import LeftTransfer
/-! Physical scaling of the mixed-row branch of the signed arc. -/
noncomputable section
open scoped Real
namespace Qutrit.U171
open U711

structure Input (a b g : ℝ) : Prop where
  apos : 0 < a
  atop : a < 1
  bpos : 0 < b
  btop : b ≤ 1/2
  glo : 1/2 ≤ g
  ghi : g ≤ 1

variable {a b g : ℝ}

theorem Input.htop (h : Input a b g) : b^2 ≤ 1/4 := by nlinarith [h.bpos,h.btop]
theorem Input.domain (h : Input a b g) : Domain ((1-a)/a) (b^2) g :=
  ⟨div_pos (sub_pos.mpr h.atop) h.apos,sq_pos_of_pos h.bpos,h.htop,h.glo,h.ghi⟩
theorem Input.weak (h : Input a b g) : 0 < weakRow a b := by
  unfold weakRow; linarith [h.atop,mul_nonneg h.apos.le (sq_nonneg b)]
theorem Input.scale (h : Input a b g) : 0 < scaleRow a b :=
  div_pos (mul_pos h.apos (sub_pos.mpr h.atop)) h.weak

theorem Input.units (h : Input a b g) :
    scaleRow a b * limitC ((1-a)/a) (b^2) = capRow a b ∧
    scaleRow a b * limitM ((1-a)/a) (b^2) = 1 ∧
    scaleRow a b ^ 2 * crossFee ((1-a)/a) (b^2) g = coupling a b g ^ 2 := by
  have ha := h.apos
  have hs := sub_pos.mpr h.atop
  have hw := h.weak
  have hg := mul_nonneg (show 0 ≤ g by linarith [h.glo]) (sub_nonneg.mpr h.ghi)
  refine ⟨?_,?_,?_⟩
  · unfold scaleRow limitC capRow
    field_simp
    unfold weakRow
    ring
  · unfold scaleRow limitM
    field_simp
    unfold weakRow
    ring
  · unfold scaleRow crossFee secondFee coupling
    rw [mul_pow _ (√_),Real.sq_sqrt hg]
    field_simp
    unfold weakRow
    ring

theorem gap_aux {A P s r : ℝ} (ha : 3/4 ≤ A) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ht : r ≤ 1) (he : P*(1-r^2) = s*A*r^2) :
    4*P*(1-r)^2 ≤ s*A*A^2 := by
  have h1 : A^2 ≥ 1/2 := by nlinarith
  have h2 : 4*r*(1-r) ≤ 1 := by nlinarith [sq_nonneg (2*r-1)]
  have h3 : 4*r^2*(1-r) ≤ (1+r)*A^2 := by
    linarith only [mul_le_mul_of_nonneg_right h2 hr,ht,
      mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1+r)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+r)
  linarith only [mul_le_mul_of_nonneg_left h3
    (mul_nonneg hs (by linarith : 0 ≤ A)),congrArg (fun x => 4*(1-r)*x) he]

theorem base_gap (h : Input a b g) :
    ∃ r : ℝ, r^2 = capRow a b - scaleRow a b * firstFee (b^2) ∧
      scaleRow a b * secondFee (b^2) g * (1-r)^2 ≤
        (1-capRow a b) * (scaleRow a b * firstFee (b^2)) := by
  let z := b^2 / weakRow a b
  have hw := h.weak
  have hz : 0 ≤ z := div_nonneg (sq_nonneg _) hw.le
  have hA : 3/4 ≤ 1-b^2 := by linarith [h.htop]
  have ht : z ≤ 1 := (div_le_one hw).mpr (by
    unfold weakRow
    linarith [mul_nonneg (sub_nonneg.mpr h.atop.le) (by linarith : 0 ≤ 1-b^2)])
  have he : z*weakRow a b = b^2 := div_mul_cancel₀ _ hw.ne'
  have hs : (√z)^2 = z := Real.sq_sqrt hz
  refine ⟨√z,?_,?_⟩
  · rw [hs]
    unfold z scaleRow firstFee capRow
    field_simp
    unfold weakRow;ring
  · have hp : b^2*(1-(√z)^2) = (1-a)*(1-b^2)*(√z)^2 := by
      rw [hs]; unfold weakRow at he; linarith only [he]
    have hh := gap_aux hA (sub_nonneg.mpr h.atop.le) (Real.sqrt_nonneg _)
      (by nlinarith [Real.sqrt_nonneg z]) hp
    have hg : secondFee (b^2) g ≤ 4*b^2 := mul_le_of_le_one_right (by positivity) h.ghi
    have hh' := (mul_le_mul_of_nonneg_right hg (sq_nonneg (1-√z))).trans hh
    unfold capRow firstFee
    linarith only [mul_le_mul_of_nonneg_left hh' h.scale.le]

theorem mixed_physical (h : Input a b g) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ k ≤ capRow a b ∧ l ≤ capRow a b ∧
      scaleRow a b * firstFee (b^2)*u/k + scaleRow a b*secondFee (b^2) g/l ≤ 1 ∧
      coupling a b g ^ 2 ≤ (1-k-(1-a)*(1-b^2)*u)*(1-l-(1-a)*(1-b^2)*(1-u)) := by
  obtain ⟨e,f,he,hef,hf,hb,hp⟩ := costs_all h.domain
  have hf0 := he.trans_le hef
  have hρ := h.scale
  obtain ⟨hC,hM,hU⟩ := h.units
  let k := scaleRow a b*e
  let l := scaleRow a b*f
  have hk : 0 < k := mul_pos hρ he
  have hl : 0 < l := mul_pos hρ hf0
  have hkl : k ≤ l := mul_le_mul_of_nonneg_left hef hρ.le
  have hlt : l ≤ capRow a b := (mul_le_mul_of_nonneg_left hf hρ.le).trans_eq hC
  have he' : capRow a b ≤ 1 := by
    unfold capRow
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr h.atop.le) (by linarith [h.htop]))
  have hfee : scaleRow a b * firstFee (b^2) / k + scaleRow a b * secondFee (b^2) g / l ≤ 1 := by
    unfold k l
    rw [mul_div_mul_left _ _ hρ.ne',mul_div_mul_left _ _ hρ.ne']
    exact hb
  have hd : coupling a b g ^ 2 ≤ (capRow a b-k)*(1-l) := by
    have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg (scaleRow a b))
    unfold k l
    rw [← hU,← hC,show 1-scaleRow a b*f =
        scaleRow a b*(limitM ((1-a)/a) (b^2)-f) by rw [mul_sub,hM]]
    linarith only [hh]
  obtain ⟨r,hr,hg⟩ := base_gap h
  obtain ⟨j,hj,hjc,hb',hh⟩ := transfer_left hk hl (mul_pos hρ h.domain.apos)
    (mul_pos hρ h.domain.bpos) (hkl.trans hlt) hlt he' hfee hg hr hd hu hu1
  rw [show 1-capRow a b = (1-a)*(1-b^2) by unfold capRow;ring] at hh
  exact ⟨k,j,hk,hj,hkl.trans hlt,hjc,hb',hh⟩

#print axioms base_gap
#print axioms mixed_physical
end Qutrit.U171
