import LocalComparison

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Strip

structure Width (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  conc : ConcaveOn ℝ (Icc 0 1) g
  anti : AntitoneOn g (Icc 0 1)
  start : g 0 = 1
  finish : 0 ≤ g 1

variable {g : ℝ → ℝ} {x y z w a b m : ℝ}

lemma Width.chord (h : Width g) (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    (z-y)*g x + (y-x)*g z ≤ (z-x)*g y := by
  rcases hxy.eq_or_lt with hxy | hxy
  · subst y; simp
  rcases hyz.eq_or_lt with hyz | hyz
  · subst z; simp
  have hs := h.conc.slope_anti_adjacent hx hz hxy hyz
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)] at hs
  linarith

lemma Width.lower (h : Width g) (hx : x ∈ Icc (0:ℝ) 1) : 1-x ≤ g x := by
  have he := h.chord (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hx.1 hx.2
  rw [h.start] at he
  linarith [mul_nonneg hx.1 h.finish]

lemma Width.upper (h : Width g) (hx : x ∈ Icc (0:ℝ) 1) : g x ≤ 1 :=
  (h.anti (left_mem_Icc.mpr zero_le_one) hx hx.1).trans_eq h.start

lemma Width.nn (h : Width g) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ g x :=
  (sub_nonneg.mpr hx.2).trans (h.lower hx)

lemma Width.pos (h : Width g) (hx : x ∈ Ico (0:ℝ) 1) : 0 < g x :=
  (sub_pos.mpr hx.2).trans_le (h.lower ⟨hx.1,hx.2.le⟩)

lemma Width.inward (h : Width g) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (he : x+y = a+b) :
    g a + g b ≤ g x + g y := by
  rcases (hx.1.trans hx.2).eq_or_lt with h0|hp
  · have h1 : x = a := by linarith [hx.1,hx.2]
    have h2 : y = b := by linarith
    rw [h1,h2]
  have h1 := h.chord ha hb hx.1 hx.2
  have h2 := h.chord ha hb hy.1 hy.2
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp)).mp
  linarith only [h1,h2,congrArg (fun t => t * g a) he,congrArg (fun t => t * g b) he]

lemma Width.increments (h : Width g) (hx : x ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc x w) (hz : z ∈ Icc x w) (he : y-x = w-z) :
    g x - g y ≤ g z - g w := by
  linarith [h.inward hx hw hy hz (by linarith)]

lemma Width.drop (h : Width g) (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hxy : x < y) (hyz : y ≤ z) :
    (g x-g y)/(y-x)*(z-y) ≤ g y-g z := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hxy)]
  linarith [h.chord hx hz hxy.le hyz]

lemma Width.strict_after (h : Width g) (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hxy : x < y) (hyz : y < z) (hdec : g y < g x) : g z < g y :=
  sub_pos.mp ((mul_pos (div_pos (sub_pos.mpr hdec) (sub_pos.mpr hxy))
    (sub_pos.mpr hyz)).trans_le (h.drop hx hz hxy hyz.le))

/-- The Abel remainder on the first half of the interval can be spent
twice. This is where concavity and the reflected primitive inequality enter. -/
theorem paired_credit {f : ℝ → ℝ} (hg : Width g) (hf : Continuous f)
    (hm : 0 ≤ m) (hb : 2*m ≤ b) (hb' : b ≤ 1)
    (hp : ∀ t ∈ Icc (0:ℝ) b, 0 ≤ primitive f t)
    (hs : ∀ t ∈ Icc (0:ℝ) m, primitive f t ≤ primitive f (2*m-t)) :
    2 * balance g f m ≤ primitive (fun t => g t * f t) b := by
  let H := balance g f
  let J := fun t => H (m+t) + H (m-t)
  have hc : Continuous H := balance_cont hg.cont hf
  have hJ : J 0 ≤ J m := by
    apply compare_continuous hm (show Continuous J by unfold J; fun_prop)
    intro z hz
    let D := fun t => frozen g f (m+z) (m+t) + frozen g f (m-z) (m-t)
    have hd : HasDerivAt D 0 z := by
      have h1 := (frozen_zero hg.cont hf (m+z)).comp z ((hasDerivAt_id' z).const_add m)
      have h2 := (frozen_zero hg.cont hf (m-z)).comp z ((hasDerivAt_id' z).const_sub m)
      exact (h1.add h2).congr_deriv (by ring)
    refine ⟨D,hd,?_⟩
    intro y hy
    have h0 : 0 ≤ m-z := sub_nonneg.mpr hz.2
    have h1 : m+z ≤ b := by linarith [hz.2]
    have hy0 : m-y ∈ Icc (0:ℝ) m := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have he := hg.increments (x := m-z) (y := m-y) (z := m+y) (w := m+z)
      ⟨h0,by linarith [hy.1,hy.2]⟩ ⟨by linarith [hz.1],by linarith⟩
      ⟨by linarith [hy.2],by linarith [hy.1,hz.1]⟩
      ⟨by linarith [hy.1,hz.1],by linarith [hy.2]⟩ (by ring)
    have hl := hs _ hy0
    rw [show 2*m-(m-y) = m+y by ring] at hl
    have hh : 0 ≤ g (m+y) - g (m+z) := sub_nonneg.mpr (hg.anti
      ⟨by linarith [hy.1],by linarith [hy.2]⟩ ⟨by linarith [hz.1],by linarith⟩
      (by linarith [hy.2]))
    have hlow := hp (m-y) ⟨hy0.1,by linarith [hy0.2]⟩
    have hmul := (mul_le_mul_of_nonneg_right he hlow).trans (mul_le_mul_of_nonneg_left hl hh)
    unfold D J H balance frozen
    linarith only [hmul]
  have he : H 0 = 0 := by simp [H,balance,frozen,primitive]
  simp only [J,add_zero,sub_zero,sub_self,he] at hJ
  have hle : H (2*m) ≤ H b :=
    balance_mono hg.cont hf (hg.anti.mono (Icc_subset_Icc le_rfl hb')) hp
      ⟨by linarith,hb⟩ ⟨by linarith,le_rfl⟩ hb
  have hlast : H b ≤ primitive (fun t => g t * f t) b :=
    sub_le_self _ (mul_nonneg (hg.nn ⟨by linarith,hb'⟩) (hp _ ⟨by linarith,le_rfl⟩))
  rw [two_mul]
  exact hJ.trans (by rw [← two_mul]; exact hle.trans hlast)

end Wang.Strip
