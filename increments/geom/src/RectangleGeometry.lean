import Rectangles
import Examples

noncomputable section
open MeasureTheory Set Filter
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

/-- Widths of the two transverse intervals, in units of half the base length. -/
structure Widths (r s : ℝ → ℝ) : Prop where
  cr : Continuous r
  cs : Continuous s
  br : ∀ t ∈ heights, r t ∈ Icc 0 1
  bs : ∀ t ∈ heights, s t ∈ Icc 0 1
  area : ∀ t ∈ heights, r t * s t = 1-t
  vr : ConcaveOn ℝ heights r
  vs : ConcaveOn ℝ heights s

variable {r s : ℝ → ℝ}

private lemma width_image {a x : ℝ} (ha : 0 ≤ a) :
    x ∈ (fun y => (0:ℝ) + a • y) '' unitSegment ↔ |x| ≤ a := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simp only [zero_add,smul_eq_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (abs_le.mpr hy)
  · intro h
    rcases ha.eq_or_lt with he|hp
    · subst a
      exact ⟨0,by simp [unitSegment],by simp [(abs_nonpos_iff.mp h)]⟩
    · refine ⟨x/a,abs_le.mp ?_,?_⟩
      · rw [abs_div,abs_of_pos hp]
        exact (div_le_one hp).mpr h
      · simp only [zero_add,smul_eq_mul,mul_div_cancel₀ _ hp.ne']

lemma Widths.mem (h : Widths r s) {t x y : ℝ} :
    ((t,x),y) ∈ rectangles r s ↔ t ∈ heights ∧ |x| ≤ r t ∧ |y| ≤ s t := by
  have hr (ht : t ∈ heights) : (t,x) ∈ strip r ↔ |x| ≤ r t := by
    change x ∈ Prod.mk t ⁻¹' band heights unitSegment r (fun _ => 0) ↔ _
    rw [band_slice ht]
    exact width_image (h.br t ht).1
  have hs (ht : (t,x) ∈ strip r) : ((t,x),y) ∈ rectangles r s ↔ |y| ≤ s t := by
    change y ∈ Prod.mk (t,x) ⁻¹' band (strip r) unitSegment (fun p => s p.1) (fun _ => 0) ↔ _
    rw [band_slice ht]
    exact width_image (h.bs t (strip_mem ht)).1
  constructor
  · intro hp
    have hx : (t,x) ∈ strip r := by
      obtain ⟨⟨p,q⟩,hz,he⟩ := hp
      have hp' : p = (t,x) := congrArg Prod.fst he
      exact hp' ▸ (show p ∈ strip r from hz.1)
    exact ⟨strip_mem hx,(hr (strip_mem hx)).mp hx,(hs hx).mp hp⟩
  · rintro ⟨ht,hx,hy⟩
    exact (hs ((hr ht).mpr hx)).mpr hy

private lemma in_strip {r : ℝ → ℝ} (hr : ConcaveOn ℝ heights r)
    {t u a b x y : ℝ} (ht : t ∈ heights) (hu : u ∈ heights)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hx : |x| ≤ r t) (hy : |y| ≤ r u) :
    |a*x + b*y| ≤ r (a*t+b*u) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans
    (hr.2 ht hu ha hb hab)

theorem Widths.body (h : Widths r s) : Body (rectangles r s) := by
  have hc : IsCompact (strip r) := (isCompact_Icc.prod isCompact_Icc).image
    (stretch_cont h.cr continuous_const)
  refine ⟨(hc.prod isCompact_Icc).image (stretch_cont (h.cs.comp continuous_fst)
    continuous_const),?_,?_⟩
  · rintro ⟨⟨t,x⟩,y⟩ ht ⟨⟨u,v⟩,z⟩ hu a b ha hb hab
    obtain ⟨ht,hx,hy⟩ := h.mem.mp ht
    obtain ⟨hu,hv,hz⟩ := h.mem.mp hu
    exact h.mem.mpr ⟨h.vr.1 ht hu ha hb hab,in_strip h.vr ht hu ha hb hab hx hv,
      in_strip h.vs ht hu ha hb hab hy hz⟩
  · let O : Set RectSpace := {p | p.1.1 ∈ Ioo (0:ℝ) 1} ∩
      {p | |p.1.2| < r p.1.1} ∩ {p | |p.2| < s p.1.1}
    have ho : IsOpen O := ((isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt (continuous_snd.comp continuous_fst).abs
        (h.cr.comp (continuous_fst.comp continuous_fst)))).inter
      (isOpen_lt continuous_snd.abs (h.cs.comp (continuous_fst.comp continuous_fst)))
    have hsub : O ⊆ rectangles r s := by
      rintro ⟨⟨t,x⟩,y⟩ ⟨⟨ht,hx⟩,hy⟩
      exact h.mem.mpr ⟨Ioo_subset_Icc_self ht,hx.le,hy.le⟩
    have ht : (1/2:ℝ) ∈ heights := by constructor <;> norm_num
    have hp := h.area _ ht
    have hr : 0 < r (1/2) := by nlinarith [(h.bs _ ht).1]
    have hs : 0 < s (1/2) := by nlinarith [(h.br _ ht).1]
    refine ⟨((1/2,0),0),interior_maximal hsub ho ?_⟩
    change ((1/2:ℝ) ∈ Ioo (0:ℝ) 1 ∧ |(0:ℝ)| < r (1/2)) ∧ |(0:ℝ)| < s (1/2)
    rw [abs_zero]
    exact ⟨⟨by constructor <;> norm_num,hr⟩,hs⟩

theorem Widths.asymmetric (h : Widths r s) : Asymmetric (rectangles r s) := by
  rintro ⟨⟨a,b⟩,c⟩ hc
  have h0 : (0:ℝ) ∈ heights := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ heights := ⟨zero_le_one,le_rfl⟩
  have hm (t) (ht : t ∈ heights) : ((t,0),0) ∈ rectangles r s :=
    h.mem.mpr ⟨ht, by simpa using (h.br t ht).1, by simpa using (h.bs t ht).1⟩
  have ha : a+a-0 = 1 := by
    have hl : 0 ≤ a+a-1 := (h.mem.mp (hc _ (hm 1 h1))).1.1
    have hu : a+a-0 ≤ 1 := (h.mem.mp (hc _ (hm 0 h0))).1.2
    linarith
  have he (x y : ℝ) (hx : |x| ≤ r 0) (hy : |y| ≤ s 0) :
      |b+b-x| ≤ r 1 ∧ |c+c-y| ≤ s 1 := by
    rw [← ha]
    exact (h.mem.mp (hc _ (h.mem.mpr ⟨h0,hx,hy⟩))).2
  have H0 := he 0 0 (by simpa using (h.br 0 h0).1) (by simpa using (h.bs 0 h0).1)
  have H1 := he (r 0) (s 0) (le_of_eq (abs_of_nonneg (h.br 0 h0).1))
    (le_of_eq (abs_of_nonneg (h.bs 0 h0).1))
  have hz : r 1 * s 1 = 0 := by rw [h.area 1 h1,sub_self]
  have hn : r 0 * s 0 = 1 := by rw [h.area 0 h0,sub_zero]
  rcases mul_eq_zero.mp hz with hx|hy
  · have hr : r 0 = 0 := by linarith [(abs_le.mp H0.1).1,(abs_le.mp H0.1).2,
      (abs_le.mp H1.1).1,(abs_le.mp H1.1).2]
    simp [hr] at hn
  · have hs : s 0 = 0 := by linarith [(abs_le.mp H0.2).1,(abs_le.mp H0.2).2,
      (abs_le.mp H1.2).1,(abs_le.mp H1.2).2]
    simp [hs] at hn

end Wang
