import IntervalMix

/- A supporting affine function for the prefix averages. The two contacts
are obtained by equating minima to the left and to the right of c. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {f : ℝ → ℝ} {u : ℝ}

lemma contacts {F : ℝ → ℝ} (hf : Continuous F) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ a b x y : ℝ, x ∈ Icc 0 c ∧ y ∈ Icc c 1 ∧
      F x - a*(x-c) = b ∧ F y - a*(y-c) = b ∧
      ∀ t ∈ Icc (0:ℝ) 1, b ≤ F t - a*(t-c) := by
  let G := fun a t => F t - a*(t-c)
  let L := fun a => sInf (G a '' Icc 0 c)
  let R := fun a => sInf (G a '' Icc c 1)
  have hg : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have hL : Continuous L := isCompact_Icc.continuous_sInf (f := G) hg
  have hR : Continuous R := isCompact_Icc.continuous_sInf (f := G) hg
  have hmin (a : ℝ) {s t : ℝ} (hst : s ≤ t) :
      ∃ x ∈ Icc s t, sInf (G a '' Icc s t) = G a x ∧ ∀ z ∈ Icc s t, G a x ≤ G a z :=
    isCompact_Icc.exists_sInf_image_eq_and_le ⟨s,left_mem_Icc.mpr hst⟩
      (show Continuous (G a) by unfold G; fun_prop).continuousOn
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hf.continuousOn
  have h0 : F z ≤ F 0 := hz (left_mem_Icc.mpr zero_le_one)
  have h1 : F z ≤ F 1 := hz (right_mem_Icc.mpr zero_le_one)
  let p := (F z - F 0)/c
  let q := (F 1 - F z)/(1-c)
  have hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h0) hc.1.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc.2.le)
  have hl : L p ≤ R p := by
    obtain ⟨x,_,ex,hx⟩ := hmin p hc.1.le
    obtain ⟨y,hy,ey,_⟩ := hmin p hc.2.le
    unfold L R
    rw [ex,ey]
    apply (hx 0 (left_mem_Icc.mpr hc.1.le)).trans
    have hzy : F z ≤ F y := hz ⟨hc.1.le.trans hy.1, hy.2⟩
    have he : p*c = F z - F 0 := div_mul_cancel₀ _ hc.1.ne'
    have ht := mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hy.1)
    unfold G
    linarith
  have hr : R q ≤ L q := by
    obtain ⟨x,hx,ex,_⟩ := hmin q hc.1.le
    obtain ⟨y,_,ey,hy⟩ := hmin q hc.2.le
    unfold L R
    rw [ex,ey]
    apply (hy 1 (right_mem_Icc.mpr hc.2.le)).trans
    have hzx : F z ≤ F x := hz ⟨hx.1, hx.2.trans hc.2.le⟩
    have he : q*(1-c) = F 1 - F z := div_mul_cancel₀ _ (sub_pos.mpr hc.2).ne'
    have ht := mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr hx.2)
    unfold G
    linarith
  obtain ⟨a,_,he⟩ := intermediate_value_Icc (hp.trans hq) (hL.sub hR).continuousOn
    (show (0:ℝ) ∈ Icc ((L-R) p) ((L-R) q) from ⟨sub_nonpos.mpr hl, sub_nonneg.mpr hr⟩)
  have eq : L a = R a := sub_eq_zero.mp he
  obtain ⟨x,hx,ex,mx⟩ := hmin a hc.1.le
  obtain ⟨y,hy,ey,my⟩ := hmin a hc.2.le
  refine ⟨a,L a,x,y,hx,hy,ex.symm,ey.symm.trans eq.symm,?_⟩
  intro t ht
  rcases le_total t c with h|h
  · exact ex.trans_le (mx t ⟨ht.1,h⟩)
  exact (eq.trans ey).trans_le (my t ⟨h,ht.2⟩)

def initial (f : ℝ → ℝ) (t : ℝ) := average f t t

lemma initial_eq (f : ℝ → ℝ) (t : ℝ) :
    initial f t = ∫ s in (0:ℝ)..1, f (t*s) := by simp [initial, average]

lemma initial_cont (hf : Continuous f) : Continuous (initial f) := by
  simp_rw [funext (initial_eq f)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => f (t*s)) (by unfold Function.uncurry; fun_prop) 0 1

lemma initial_integral (f : ℝ → ℝ) (t : ℝ) :
    t * initial f t = ∫ s in (0:ℝ)..t, f s := by
  rw [initial, avg_integral, sub_self]

def shifted (f : ℝ → ℝ) (u a : ℝ) (s : ℝ) := f s - 2*a*(s-u)

lemma shifted_cont (hf : Continuous f) (u a : ℝ) : Continuous (shifted f u a) := by
  unfold shifted; fun_prop

lemma initial_shifted (hf : Continuous f) (u a t : ℝ) :
    initial (shifted f u a) t = initial f t - a*(t-2*u) := by
  have hi : Continuous (fun s : ℝ => f (t*s)) := by fun_prop
  rw [initial_eq, initial_eq]
  unfold shifted
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma shifted_tested {k : ℕ} (h : Tested k (k*u) f) (a : ℝ) : Tested k (k*u) (shifted f u a) := by
  intro s hs he
  simp only [shifted, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, he, sub_self, mul_zero, sub_zero]
  exact h s hs he

lemma avg_cont (hf : Continuous f) (t : ℝ) : Continuous (average f t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun w s => f (t-w+w*s)) (by unfold Function.uncurry; fun_prop) 0 1

lemma avg_contact (hf : Continuous f) {t b : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hmin : ∀ v ∈ Icc (0:ℝ) 1, b ≤ initial f v) (he : initial f t = b)
    {w : ℝ} (hw : w ∈ Icc 0 t) : average f t w ≤ b := by
  rcases ht.1.eq_or_lt with h0|hp
  · have htw := le_antisymm hw.2 (h0.symm.trans_le hw.1)
    rw [htw]
    exact he.le
  apply ContinuousWithinAt.closure_le (s := Ioc (0:ℝ) t)
    (by rw [closure_Ioc hp.ne]; exact hw)
    (avg_cont hf t).continuousWithinAt continuousWithinAt_const
  intro r hr
  have hx : t-r ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hr.2, (sub_le_self _ hr.1.le).trans ht.2⟩
  have hz := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (t-r)) (hf.intervalIntegrable _ t)
  rw [← initial_integral, ← avg_integral, ← initial_integral, he] at hz
  apply le_of_mul_le_mul_left _ hr.1
  linarith [mul_le_mul_of_nonneg_left (hmin (t-r) hx) hx.1]

end SimplexCone
