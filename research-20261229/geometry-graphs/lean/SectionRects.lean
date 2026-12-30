import SectionCenter

/-! Actual rectangular inner bounds on both chord endpoints. -/
noncomputable section
open Set MeasureTheory
namespace FourSection

lemma Defect.final_bound {δ : ℝ → ℝ} {u t : ℝ}
    (hd : Defect δ) (hu : 0 ≤ u) (hu' : u ≤ 1/75) (hl : cost δ 1 ≤ u/3)
    (ht : 0 ≤ t) (ht' : t ≤ 1-2*u) : δ t ≤ 1/6 := by
  rcases hu.eq_or_lt with h|h
  · have hp : ∀ x ∈ Ico (0:ℝ) 1, δ x ≤ 1/6 := by
      intro x hx
      let v := min ((1-x)/2) (1/75)
      have hv : 0 < v := lt_min (by linarith [hx.2]) (by norm_num)
      have hv' : v ≤ (1-x)/2 := min_le_left _ _
      exact hd.end_bound hv (min_le_right _ _) (by linarith) hx.1 (by linarith)
    have hmem : t ∈ closure (Ico (0:ℝ) 1) := by
      rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
      exact ⟨ht,by linarith⟩
    exact (closure_minimal (show Ico (0:ℝ) 1 ⊆ {x | δ x ≤ 1/6} from hp)
      (isClosed_le hd.cont continuous_const)) hmem
  exact hd.end_bound h hu' hl ht ht'

lemma inner_half {G : ℝ → ℝ} {u t : ℝ} (hu : 0 ≤ u)
    (hc : ConvexOn ℝ (Icc 0 1) G) (hz : G 0 = 0)
    (hbound : G (1/2) ≤ 2*u) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    G t ≤ 2*u := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,hz]; positivity
  rcases ht'.eq_or_lt with h'|h'
  · rwa [h']
  have hv := hc.secant_mono_aux1 (left_mem_Icc.mpr zero_le_one)
    (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) h h'
  rw [hz] at hv
  linarith [mul_le_mul hbound ht' ht (show 0 ≤ 2*u by positivity)]

lemma outer_half {G : ℝ → ℝ} {u t : ℝ} (hu : 0 ≤ u)
    (hc : ConvexOn ℝ (Icc (-1) 1) G) (hz : G 0 = 0)
    (hbound : G (-(1/2)) ≤ 2*u) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    -4*u ≤ G t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,hz]; linarith
  have hv := hc.secant_mono_aux1
    (show -(1/2:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num)
    (show t ∈ Icc (-1:ℝ) 1 from ⟨by linarith,ht'⟩) (by norm_num : -(1/2:ℝ) < 0) h
  rw [hz] at hv
  linarith [mul_le_mul hbound ht' ht (show 0 ≤ 2*u by positivity)]

/-- G and H are the losses from height one on the two sides of the chord.
An arbitrary choice of the upper side gives the conclusion for that side. -/
theorem rectangles {u : ℝ} {w G H δ : ℝ → ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/75)
    (hw : Continuous w) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t)
    (hw' : ∀ t ∈ Icc (0:ℝ) 1, w t ≤ 1)
    (hd : Defect δ) (heq : cost δ 1 = u*moment w 2)
    (hm : moment w 1 ≤ 2*moment w 2) (hp : 0 < moment w 2) (hm' : moment w 2 ≤ 1/3)
    (hg : Continuous G) (hg' : ConvexOn ℝ (Icc 0 1) G)
    (hh' : ConvexOn ℝ (Icc (-1) 1) H)
    (hg₀ : G 0 = 0) (hh₀ : H 0 = 0)
    (hflip : H (-(1/2)) = G (1/2))
    (hoff : loss w G = loss w δ)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, G t + H t = 2*δ t) :
    (∀ t ∈ Icc (0:ℝ) (1/2), 1-2*u ≤ 1-G t) ∧
    (∀ t ∈ Icc (0:ℝ) (1-2*u), 1/2 ≤ 1-G t) := by
  have hg₁ := center hw hn hw' hd heq hm hp hg hg' hg₀ hoff
  have hcost : cost δ 1 ≤ u/3 := by
    rw [heq]; linarith [mul_le_mul_of_nonneg_left hm' hu]
  constructor
  · intro t ht
    linarith only [inner_half hu hg' hg₀ hg₁ ht.1 ht.2]
  intro t ht
  have ht' : t ≤ 1 := by linarith [ht.2]
  have h' := outer_half hu hh' hh₀ (hflip.trans_le hg₁) ht.1 ht'
  have h'' := hd.final_bound hu hu' hcost ht.1 ht.2
  linarith only [hs t ⟨ht.1,ht'⟩,h',h'',hu']

#print axioms Defect.final_bound
#print axioms rectangles
end FourSection
