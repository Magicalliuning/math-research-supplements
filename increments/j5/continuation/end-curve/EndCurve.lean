import ListInterval

/-! A closed two-coordinate test for ranks 1 and 7. With one-based
notation m is the first fee and H is one plus the seventh fee.
Compare the 162 branch of Li and Wang. This file eliminates the scalar
parameter. The inequality for actual witnesses is a separate question. -/
noncomputable section
open Set
open scoped Real
namespace Qutrit.CommonList

def peak : ℝ := (1+√2)/2
def splitPoint : ℝ := √2-1

def Fits17 (m H : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ m*(1+t^2) ≤ t ∧ H*(1+t^2) ≤ 1+t

def Region17 (m H : ℝ) : Prop :=
  m ≤ 1/2 ∧ H ≤ peak ∧
    (√2/4 < m → 1/2 < H-m → m^2 ≤ (H-m)*(1-(H-m)))

theorem peak_id :
    0 ≤ splitPoint ∧ splitPoint ≤ 1 ∧ 0 < peak ∧
    2*peak*splitPoint = 1 ∧ peak*splitPoint^2 = peak-1 ∧
    √2/4 * (1+splitPoint^2) = splitPoint ∧ peak*(1+splitPoint^2) = 1+splitPoint := by
  have hs : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ √2 := Real.sqrt_nonneg _
  have he : splitPoint^2 = 3-2*√2 := by unfold splitPoint; linarith only [hs]
  refine ⟨?_,?_,by unfold peak; positivity,?_,?_,?_,?_⟩
  · unfold splitPoint; nlinarith
  · unfold splitPoint; nlinarith
  · unfold splitPoint peak; linarith only [hs]
  · rw [he]; unfold peak; linarith only [hs]
  · rw [he]; unfold splitPoint; linarith only [hs]
  · rw [he]; unfold splitPoint peak; linarith only [hs]

theorem individual17 {m H : ℝ} (h : Fits17 m H) : m ≤ 1/2 ∧ H ≤ peak := by
  obtain ⟨t,_,_,hm,hh⟩ := h
  have hp : 0 < 1+t^2 := by positivity
  obtain ⟨_,_,hc,hcs,hsq,_⟩ := peak_id
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hm,sq_nonneg (t-1)]
  · apply le_of_mul_le_mul_right _ hp
    have hgap : peak*(1+t^2) - (1+t) = peak*(t-splitPoint)^2 := by
      linear_combination t * hcs - hsq
    exact hh.trans (sub_nonneg.mp (hgap.symm ▸ mul_nonneg hc.le (sq_nonneg _)))

theorem curve_price {m H : ℝ} (h : Fits17 m H) {k : ℝ}
    (h₀ : splitPoint ≤ k) (h₁ : k ≤ 1) :
    m*(2*k+k^2-1) + H*(1-k^2) ≤ 1 := by
  obtain ⟨t,_,_,hm,hh⟩ := h
  have hk := peak_id.1.trans h₀
  have hsq : splitPoint^2 + 2*splitPoint = 1 := by
    unfold splitPoint; linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have ha : 0 ≤ 2*k+k^2-1 := by
    linarith only [hsq,h₀,pow_le_pow_left₀ peak_id.1 h₀ 2]
  have hb : 0 ≤ 1-k^2 := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < 1+t^2 by positivity)
  have hA := mul_le_mul_of_nonneg_left hm ha
  have hB := mul_le_mul_of_nonneg_left hh hb
  linear_combination hA + hB + sq_nonneg (t-k)

theorem region17_of_fits {m H : ℝ} (h : Fits17 m H) : Region17 m H := by
  obtain ⟨hm,hh⟩ := individual17 h
  refine ⟨hm,hh,?_⟩
  intro hm' hd
  let d := H-m
  have hp : 0 < d := by unfold d; linarith
  let k := m/d
  have hkm : d*k=m := mul_div_cancel₀ _ hp.ne'
  have hlo : splitPoint ≤ k := by
    apply (le_div_iff₀ hp).mpr
    have he : (1+splitPoint)*(√2/4) = 1/2 := by
      unfold splitPoint; linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have hgt := mul_lt_mul_of_pos_left hm' (show 0 < 1+splitPoint by linarith [peak_id.1])
    have hbound := mul_le_mul_of_nonneg_left hh peak_id.1
    unfold d
    linarith only [he,hgt,hbound,peak_id.2.2.2.1]
  have hhi : k ≤ 1 := (div_le_one hp).mpr (by unfold d; linarith)
  have hc := mul_le_mul_of_nonneg_left (curve_price h hlo hhi) hp.le
  change m^2 ≤ d*(1-d)
  have he : H = d+m := by unfold d; ring
  rw [he] at hc
  linear_combination hc + (d*k-m) * hkm

theorem fits_of_region17 {m H : ℝ} (h : Region17 m H) : Fits17 m H := by
  obtain ⟨hm,hh,hcrit⟩ := h
  rcases le_or_gt m (√2/4) with hl|hl
  · obtain ⟨hs,hs',_,_,_,h₁,h₂⟩ := peak_id
    have hz : 0 ≤ 1+splitPoint^2 := by positivity
    exact ⟨splitPoint,hs,hs',(mul_le_mul_of_nonneg_right hl hz).trans_eq h₁,
      (mul_le_mul_of_nonneg_right hh hz).trans_eq h₂⟩
  rcases le_or_gt (H-m) (1/2) with ht|ht
  · refine ⟨1,zero_le_one,le_rfl,?_,?_⟩ <;> linarith
  let d := H-m
  have hd : 0 < d := by unfold d; linarith
  have hp : 0 < m := lt_trans (by positivity) hl
  let t := m/d
  have hm0 : 0 ≤ t := div_nonneg hp.le hd.le
  have hm1 : t ≤ 1 := (div_le_one hd).mpr (by unfold d; linarith)
  have htm : d*t=m := mul_div_cancel₀ _ hd.ne'
  have hc : m^2 ≤ d*(1-d) := hcrit hl ht
  have he : d*(1+t^2) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hd
    linear_combination hc + (d*t+m) * htm
  refine ⟨t,hm0,hm1,?_,?_⟩
  · rw [← htm]
    linear_combination mul_le_mul_of_nonneg_left he hm0
  · have hht : H = (1+t)*d := by
      have h' : H = d+m := by unfold d; ring
      linarith
    rw [hht]
    linear_combination mul_le_mul_of_nonneg_left he (show 0 ≤ 1+t by linarith)

theorem fits17_iff (m H : ℝ) : Fits17 m H ↔ Region17 m H :=
  ⟨region17_of_fits,fits_of_region17⟩

theorem valid17 (b : Fees) :
    ValidOn {i | i = 0 ∨ i = 6} b ↔ Region17 (b 0) (1+b 6) := by
  have hs : {i : Fin 8 | i = 0 ∨ i = 6} ⊆ endRanks := by
    rintro i (rfl|rfl) <;> simp [endRanks]
  rw [end_iff hs,← fits17_iff]
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,hf⟩
    exact ⟨t,ht,ht',by simpa using hf 0 (Or.inl rfl),
      by simpa [add_comm] using hf 6 (Or.inr rfl)⟩
  · rintro ⟨t,ht,ht',h₀,h₆⟩
    refine ⟨t,⟨ht,ht'⟩,?_⟩
    rintro i (rfl|rfl)
    · simpa using h₀
    · simpa [add_comm] using h₆

#print axioms curve_price
#print axioms fits17_iff
#print axioms valid17
end Qutrit.CommonList
