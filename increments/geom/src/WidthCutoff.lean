import WidthMoment

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Strip

variable {g : ℝ → ℝ} {a b m x y z : ℝ}

/-- In the nontrivial range, the upper end at which the two smallest
widths can first fail the triangle inequality lies strictly beyond 2m. -/
theorem Width.twice (h : Width g) (hm : 1/3 < m) (hm' : m < 1/2)
    (hmu : (∫ x in (0:ℝ)..1, (x-m)*g x) = 0) :
    1 < g m + g (2*m) := by
  by_contra! hn
  let a := 1-g m
  have ha : 0 < a := by
    have hz := h.pos (x := 2*m) ⟨by linarith,by linarith⟩
    unfold a; linarith
  have ha' : a ≤ 1/3 := h.at_mean ⟨by linarith,hm'.le⟩ hmu
  have ht : m ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hd (x : ℝ) (hx : x ∈ Icc (2*m) 1) : m*g x ≤ 3*m*a - a*x := by
    have hl := h.chord ht (show x ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩)
      (show m ≤ 2*m by linarith) hx.1
    have hle : g (2*m) ≤ a := by unfold a; linarith
    have he : g m = 1-a := by unfold a; ring
    rw [he] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left hle (show 0 ≤ x-m by linarith [hx.1]),
      mul_le_mul_of_nonneg_right ha' (show 0 ≤ x-2*m by linarith [hx.1])]
  let F := fun x => m*((x-m)*g x)
  have hf : Continuous F := continuous_const.mul (h.moment_cont m)
  have hi : (∫ x in (0:ℝ)..1, F x) = 0 := by
    unfold F
    rw [intervalIntegral.integral_const_mul,hmu,mul_zero]
  have h1 : (∫ x in (0:ℝ)..(2*m), F x) ≤ ∫ x in (0:ℝ)..(2*m), (x-m)*(m-a*x) := by
    apply intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t hy
    unfold F
    rw [mul_left_comm]
    exact h.tangent_bound ht ⟨hy.1,by linarith [hy.2]⟩
  have h2 : (∫ x in (2*m)..1, F x) ≤ ∫ x in (2*m)..1, (x-m)*(3*m*a-a*x) := by
    apply intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t hy
    unfold F
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd t hy) (by linarith [hy.1])
  have hh := add_le_add h1 h2
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _),hi,affine_moment,affine_moment] at hh
  have hpos := mul_pos ha (sq_pos_of_pos (show 0 < 3*m-1 by linarith))
  linarith only [hh,hpos]

structure Cutoff (g : ℝ → ℝ) (m b : ℝ) : Prop where
  lo : 1/3 ≤ m
  hi : m < 1/2
  left : 2*m < b
  right : b ≤ 1
  safe : 1 ≤ g b + g (3*m-b)
  tail : ∀ z ∈ Ioo b 1, g z + g (3*m-z) ≤ 1

theorem Width.cutoff (h : Width g) (hm : m = mean g) (hu : m < 1/2) :
    ∃ b, Cutoff g m b := by
  have hlo : 1/3 ≤ m := hm.symm ▸ h.mean_lower
  by_cases h1 : 1 ≤ g 1 + g (3*m-1)
  · exact ⟨1,hlo,hu,by linarith,le_rfl,h1,fun z hz => (hz.1.not_ge hz.2.le).elim⟩
  have hstrict : 1/3 < m := hlo.lt_of_ne fun he => by
    have hz := h.finish
    have hh : 3*m-1 = 0 := by linarith
    rw [hh,h.start] at h1
    linarith
  have h2 := h.twice hstrict hu (by rw [hm]; exact h.moment)
  let F := fun t => g t + g (3*m-t)
  have hf : Continuous F := h.cont.add (h.cont.comp (continuous_const.sub continuous_id))
  have h2' : 1 < F (2*m) := by
    unfold F
    rw [show 3*m-2*m=m by ring,add_comm]
    exact h2
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc' (show 2*m ≤ 1 by linarith)
    hf.continuousOn (show (1:ℝ) ∈ Icc (F 1) (F (2*m)) from ⟨le_of_not_ge h1,h2'.le⟩)
  have hb' : 2*m < b := hb.1.lt_of_ne fun h => (ne_of_lt h2') (by rw [h,he])
  refine ⟨b,hlo,hu,hb',hb.2,he.ge,?_⟩
  intro z hz
  have h0 : 0 ≤ 3*m-z := by linarith [hz.2]
  have hh := h.inward (a := 3*m-z) (b := z) (x := 3*m-b) (y := b)
    ⟨h0,by linarith [hz.1]⟩ ⟨by linarith [hz.1],hz.2.le⟩
    ⟨by linarith [hz.1],by linarith [hz.1]⟩ ⟨by linarith [hz.1],hz.1.le⟩ (by ring)
  unfold F at he
  linarith

lemma Cutoff.positive (h : Cutoff g m b) : 0 < m := by linarith [h.lo]

lemma Cutoff.valid (h : Cutoff g m b) : b ∈ Ioc (0:ℝ) 1 :=
  ⟨by linarith [h.left,h.positive],h.right⟩

lemma Cutoff.base (h : Cutoff g m b) (hg : Width g)
    (hx : x ∈ Icc (0:ℝ) b) (hy : y ∈ Icc (0:ℝ) b) (hs : x+y ≤ 3*m) :
    1 ≤ g x + g y := by
  have hb : b ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self h.valid
  have hr : 3*m-b ∈ Icc (0:ℝ) b :=
    ⟨by linarith [h.lo,h.right],by linarith [h.positive,h.left]⟩
  have ht : 3*m-b ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans h.right⟩
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans h.right⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans h.right⟩
  rcases le_total x (3*m-b) with hl|hl
  · have hl₁ := hg.anti hx' ht hl
    have hl₂ := hg.anti hy' hb hy.2
    linarith [h.safe]
  have hz : 3*m-x ∈ Icc (3*m-b) b := ⟨by linarith [hx.2],by linarith⟩
  have hh := hg.inward (x := x) ht hb ⟨hl,hx.2⟩ hz (by ring)
  have ha := hg.anti hy' (show 3*m-x ∈ Icc (0:ℝ) 1 from
    ⟨hr.1.trans hz.1,hz.2.trans h.right⟩) (by linarith)
  linarith [h.safe]

end Wang.Strip
