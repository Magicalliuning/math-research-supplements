import TailPartner

/-! Compare the cost in the tail directly with the Abel remainder.
Neither a derivative of the half-width nor a derivative of a chosen
partner endpoint is required. -/

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Strip
variable {g f : ℝ → ℝ} {b m z p q : ℝ}

theorem retreating_choice (h : Cutoff g m b) (hg : Width g) :
    ∃ Q : ℝ → ℝ, Q b = m ∧
      (∀ z ∈ Ioo b 1, ∃ p, Partner g m z p (Q z)) ∧
      (∀ z ∈ Ico b 1, Q z ∈ Icc 0 m) ∧
      ∀ z ∈ Ioo b 1, ∀ y ∈ Ico b z, Q z + (z-y) ≤ Q y := by
  classical
  have he (z : ℝ) : ∃ q : ℝ, (z ∈ Ioo b 1 → ∃ p, Partner g m z p q) ∧
      (z ∉ Ioo b 1 → q = m) := by
    by_cases hz : z ∈ Ioo b 1
    · obtain ⟨p,q,hp⟩ := h.partner hg hz
      exact ⟨q,fun _ => ⟨p,hp⟩,fun hn => (hn hz).elim⟩
    · exact ⟨m,fun hy => (hz hy).elim,fun _ => rfl⟩
  choose Q hQ using he
  have h0 : Q b = m := (hQ b).2 (by simp)
  refine ⟨Q,h0,fun z => (hQ z).1,?_,?_⟩
  · intro z hz
    rcases hz.1.eq_or_lt with he|hl
    · subst z; rw [h0]; exact ⟨h.positive.le,le_rfl⟩
    obtain ⟨p,hp⟩ := (hQ z).1 ⟨hl,hz.2⟩
    exact ⟨hp.lo.trans hp.lt.le,hp.hi⟩
  · intro z hz y hy
    obtain ⟨p,hp⟩ := (hQ z).1 hz
    rcases hy.1.eq_or_lt with he|hl
    · subst y; rw [h0]; linarith [h.left,hp.pair,hp.lo]
    have ht : y ∈ Ioo b 1 := ⟨hl,hy.2.trans hz.2⟩
    obtain ⟨p',hp'⟩ := (hQ y).1 ht
    exact Partner.retreat h hg ht hz hy.2 hp' hp

lemma Partner.rate_nonneg (hh : Partner g m z p q) (hg : Width g)
    (hc : Cutoff g m b) (hz : z ∈ Ioo b 1)
    (hf : Continuous f) (ht : Pass g m 3 f) (hp : 0 ≤ primitive f p) :
    0 ≤ g z * f z + 2 * (g z/(q-p)) * primitive f q := by
  have hi : 0 ≤ ∫ t in p..q, (f z + f t + f (p+q-t)) := by
    apply intervalIntegral.integral_nonneg hh.lt.le
    intro t h
    have hj := ht _ (hh.legal hg (by linarith [hc.hi]) ⟨by linarith [hc.left,hc.positive,hz.1],
      hz.2.le⟩ h)
    simpa [Fin.sum_univ_succ,← add_assoc] using hj
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable
    (show Continuous (fun t => f z + f t) by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_comp_sub_left f (p+q),
    add_sub_cancel_right,add_sub_cancel_left] at hi
  have he : primitive f p + (∫ t in p..q, f t) = primitive f q :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
  have hpos := hg.nn (x := z) ⟨hc.valid.1.le.trans hz.1.le,hz.2.le⟩
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hh.lt)).mp
  rw [zero_mul,add_mul, mul_right_comm (2 * (g z/(q-p))),mul_assoc 2,
    div_mul_cancel₀ _ (sub_pos.mpr hh.lt).ne']
  linarith only [mul_nonneg hpos hi,mul_nonneg hpos hp,congrArg (fun u => g z*u) he]

def support (g f : ℝ → ℝ) (q z L t : ℝ) :=
  primitive (fun u => g u*f u) t - 2 * frozen g f q (q+(z-t)) -
    2*L*(z-t)*primitive f (q+(z-t))

lemma support_deriv (hg : Width g) (hf : Continuous f) (q z L : ℝ) :
    HasDerivAt (support g f q z L) (g z*f z + 2*L*primitive f q) z := by
  let H := fun t => q+(z-t)
  have he : H z = q := by simp [H]
  have hh : HasDerivAt H (-1) z := ((hasDerivAt_id' z).const_sub z).const_add q
  have h1 : HasDerivAt (frozen g f q) 0 (H z) := by rw [he]; exact frozen_zero hg.cont hf q
  have h2 := ((hasDerivAt_id' z).const_sub z).const_mul (2*L)
  have h3 := (primitive_deriv hf (H z)).comp z hh
  have h4 := (primitive_deriv (hg.cont.mul hf) z).sub ((h1.comp z hh).const_mul 2)
  exact (h4.sub (h2.mul h3)).congr_deriv (by
    simp only [Function.comp_apply,Pi.mul_apply,he]; ring)

lemma support_le (hg : Width g) (hf : Continuous f) (hc : Cutoff g m b)
    (hp : ∀ t ∈ Icc (0:ℝ) b, 0 ≤ primitive f t) (hh : Partner g m z p q)
    {y v : ℝ} (hy : y < z) (hv : v ≤ m) (hret : q+(z-y) ≤ v) :
    let F := primitive (fun u => g u*f u)
    let D := support g f q z (g z/(q-p))
    D z - D y ≤ F z + -(2*balance g f q) - (F y + -(2*balance g f v)) := by
  let u := q + (z-y)
  have hu : u ∈ Icc (0:ℝ) b := ⟨by unfold u; linarith [hh.lo,hh.lt],
    hret.trans (by linarith [hc.positive,hc.left])⟩
  have hv' : v ∈ Icc (0:ℝ) b := ⟨hu.1.trans hret,by linarith [hc.positive,hc.left]⟩
  have hm := balance_mono hg.cont hf (hg.anti.mono (Icc_subset_Icc le_rfl hc.right)) hp hu hv' hret
  have hr : g z / (q-p) * (z-y) ≤ g q - g u := by
    have h0 : p ∈ Icc (0:ℝ) 1 := ⟨hh.lo,by linarith [hh.lt,hh.hi,hc.hi]⟩
    have hd := hg.drop h0 (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1,hu.2.trans hc.right⟩)
      hh.lt (by unfold u;linarith)
    rwa [hh.widths,show u-q = z-y by unfold u;ring] at hd
  have he := mul_le_mul_of_nonneg_right hr (hp u hu)
  simp only [support,sub_self,add_zero,mul_zero,zero_mul,sub_zero]
  unfold balance frozen at hm ⊢
  unfold u at he hm
  linarith only [he,hm]

theorem tail_comparison (hg : Width g) (hf : Continuous f) (hc : Cutoff g m b)
    (ht : Pass g m 3 f)
    (hp : ∀ t ∈ Icc (0:ℝ) b, 0 ≤ primitive f t)
    (hs : ∀ t ∈ Icc (0:ℝ) m, primitive f t ≤ primitive f (2*m-t)) :
    0 ≤ ∫ x in (0:ℝ)..1, g x*f x := by
  let F := primitive (fun u => g u * f u)
  have hF : Continuous F := primitive_cont (hg.cont.mul hf)
  have hb : 2 * balance g f m ≤ F b :=
    paired_credit hg hf hc.positive.le hc.left.le hc.right hp hs
  have hm := balance_mono hg.cont hf (hg.anti.mono (Icc_subset_Icc le_rfl hc.right)) hp
  have h0 : balance g f 0 = 0 := by simp [balance,frozen,primitive]
  have hnn (u) (hu : u ∈ Icc (0:ℝ) m) : 0 ≤ balance g f u := by
    rw [← h0]
    exact hm (left_mem_Icc.mpr hc.valid.1.le) ⟨hu.1,by linarith [hu.2,hc.left,hc.positive]⟩ hu.1
  rcases hc.right.eq_or_lt with h1|h1
  · rw [h1] at hb
    exact (mul_nonneg (by norm_num) (hnn m ⟨hc.positive.le,le_rfl⟩)).trans hb
  obtain ⟨Q,hQ,hpart,hbound,hret⟩ := retreating_choice hc hg
  let D := fun z => -(2*balance g f (Q z))
  have hgood (t) (ht' : t ∈ Ico b 1) : 0 ≤ F t := by
    have hi (u) (hu : u ∈ Icc b t) : Q u ∈ Icc (0:ℝ) m :=
      hbound u ⟨hu.1,hu.2.trans_lt ht'.2⟩
    have hi' (u) (hu : u ∈ Icc b t) : Q u ∈ Icc (0:ℝ) b :=
      ⟨(hi u hu).1,by linarith [(hi u hu).2,hc.left,hc.positive]⟩
    have hd : MonotoneOn D (Icc b t) := by
      intro y hy z hz hyz
      rcases hyz.eq_or_lt with he|he
      · rw [he]
      have hq := hret z ⟨hy.1.trans_lt he,hz.2.trans_lt ht'.2⟩ y ⟨hy.1,he⟩
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (hm (hi' z hz) (hi' y hy) (by linarith)) (by norm_num))
    have hh : F b + D b ≤ F t + D t := by
      apply compare ht'.1 hF hd
      intro z hz
      have hz' : z ∈ Ioo b 1 := ⟨hz.1,hz.2.trans_lt ht'.2⟩
      obtain ⟨p,hp'⟩ := hpart z hz'
      have hpi : p ∈ Icc (0:ℝ) b := ⟨hp'.lo,by linarith [hp'.lt,hp'.hi,hc.left,hc.positive]⟩
      refine ⟨_,_,hp'.rate_nonneg hg hc hz' hf ht (hp _ hpi),support_deriv hg hf _ _ _,?_⟩
      intro y hy
      exact support_le hg hf hc hp hp' hy.2 (hi y ⟨hy.1,hy.2.le.trans hz.2⟩).2
        (hret z hz' y hy)
    have he := hnn _ (hi t (right_mem_Icc.mpr ht'.1))
    unfold D at hh
    rw [hQ] at hh
    linarith
  exact ContinuousWithinAt.closure_le (s := Ico b 1) (x := 1)
    (by rw [closure_Ico h1.ne]; exact right_mem_Icc.mpr h1.le)
    continuousWithinAt_const hF.continuousWithinAt hgood

end Wang.Strip
