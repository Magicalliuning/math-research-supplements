import ThreeCopies

noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

/-- Clamping only outside the height range keeps the quotient continuous on ℝ. -/
def longRadius (a t : ℝ) := 1 - a * t
def shortRadius (a t : ℝ) := (1-t) / (1-a*min t 1)

lemma denominator {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (t : ℝ) :
    0 < 1 - a * min t 1 := by
  have h := mul_le_mul_of_nonneg_left (min_le_right t 1) ha.1
  linarith [ha.2]

lemma long_pos {a t : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ heights) :
    0 < 1 - a*t := by simpa only [min_eq_left ht.2] using denominator ha t

lemma short_eq {t : ℝ} (a : ℝ) (ht : t ∈ heights) :
    shortRadius a t = (1-t)/(1-a*t) := by rw [shortRadius,min_eq_left ht.2]

lemma short_concave {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) :
    ConcaveOn ℝ heights (shortRadius a) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy p q hp hq hpq
  have hu : p*x + q*y ∈ heights := convex_Icc (0:ℝ) 1 hx hy hp hq hpq
  have dx := long_pos ha hx
  have dy := long_pos ha hy
  have du := long_pos ha hu
  simp only [smul_eq_mul,short_eq a hx,short_eq a hy,short_eq a hu]
  apply sub_nonneg.mp
  have he :
      (1-(p*x+q*y))/(1-a*(p*x+q*y)) - (p*((1-x)/(1-a*x))+q*((1-y)/(1-a*y))) =
      (p*q*a*(1-a)*(x-y)^2) / ((1-a*x)*(1-a*y)*(1-a*(p*x+q*y))) := by
    rw [mul_div_assoc' p,mul_div_assoc' q,div_add_div _ _ dx.ne' dy.ne',
      div_sub_div _ _ du.ne' (mul_pos dx dy).ne',mul_comm (1-a*(p*x+q*y)) ((1-a*x)*(1-a*y))]
    congr 1
    rw [show q = 1-p by linarith]
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp hq) ha.1)
    (sub_nonneg.mpr ha.2.le)) (sq_nonneg _))
    (mul_pos (mul_pos dx dy) du).le

theorem rational_widths {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) :
    Widths (longRadius a) (shortRadius a) := by
  refine ⟨by unfold longRadius; fun_prop,?_,?_,?_,?_,?_,short_concave ha⟩
  · exact (continuous_const.sub continuous_id).div
      (continuous_const.sub (continuous_const.mul (continuous_id.min continuous_const)))
      (fun t => (denominator ha t).ne')
  · intro t ht
    exact ⟨(long_pos ha ht).le,sub_le_self _ (mul_nonneg ha.1 ht.1)⟩
  · intro t ht
    rw [short_eq _ ht]
    have hp := long_pos ha ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.2) hp.le,(div_le_one hp).mpr
      (sub_le_sub_left (mul_le_of_le_one_left ht.1 ha.2.le) _)⟩
  · intro t ht
    rw [longRadius,short_eq _ ht,mul_div_cancel₀ _ (long_pos ha ht).ne']
  · refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ p q _ _ hpq
    simp only [longRadius,smul_eq_mul]
    linarith

/-- A one-parameter family given directly in Cartesian inequalities.
All statements refer to the same normalized three-dimensional volume. -/
def curvedRegion (a : ℝ) : Set RectSpace :=
  {p | p.1.1 ∈ Icc 0 1 ∧ |p.1.2| ≤ 1-a*p.1.1 ∧
    |p.2| * (1-a*p.1.1) ≤ 1-p.1.1}

theorem curved_sharp {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (e : RectSpace ≃L[ℝ] V 3) :
    let K := e '' curvedRegion a
    IsConvexBody K ∧ Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K) ∧
      ∀ n : ℕ, 3 ≤ n →
        ∃ π : Measure (Fin n → V 3), IsProbabilityMeasure π ∧
          (∀ i, π.map (fun x => x i) = uniformOn K) ∧
          ∀ᵐ x ∂π, ∑ i, x i = n • ∫ y, y ∂uniformOn K := by
  have h := rational_widths ha
  have he : curvedRegion a = rectangles (longRadius a) (shortRadius a) := by
    ext ⟨⟨t,x⟩,y⟩
    rw [h.mem]
    change (t ∈ heights ∧ |x| ≤ 1-a*t ∧ |y| * (1-a*t) ≤ 1-t) ↔ _
    by_cases ht : t ∈ heights
    · rw [short_eq _ ht,le_div_iff₀ (long_pos ha ht)]
      rfl
    · simp [ht]
  rw [he]
  exact h.sharp e

end Wang
