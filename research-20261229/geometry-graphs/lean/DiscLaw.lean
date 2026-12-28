import DiscImage

/-! Entirely explicit families, including convexity of the image. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace AreaChart.Disc

def body (e : Coordinates) (q : ℕ) (ε : ℝ) (n : ℕ) (a : ℂ) :=
  e '' (chart (mono a n) '' zone q ε)

theorem root (q : ℕ) (hq : 0 < q) :
    ∃ r : ℂ, IsPrimitiveRoot r q ∧ Complex.normSq r = 1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_primitiveRoot ℂ hq.ne'
  refine ⟨r,hr,?_⟩
  apply (pow_left_inj₀ (Complex.normSq_nonneg r) zero_le_one hq.ne').mp
  rw [←map_pow,hr.pow_eq_one,map_one,one_pow]

lemma curvature60 : Curvature 60 (1/100000) (49/100) := by
  constructor <;> norm_num [pairs]

lemma curvature6 : Curvature 6 (1/100) (2/5) := by
  constructor <;> norm_num [pairs]

/-- Every complex phase and every amplitude up to 1/500, with any
invertible real linear change of coordinates. -/
theorem explicit_all (e : Coordinates) (a : ℂ) (ha : ‖a‖ ≤ 1/500) :
    IsConvexBody (body e 60 (1/100000) 22 a) ∧
    ∀ n : ℕ, 3 ≤ n → CompletelyMixable n (uniformOn (body e 60 (1/100000) 22 a)) := by
  have hb : ‖a‖ * (22:ℕ) ≤ (44:ℝ)/1000 := by norm_num; linarith
  have hr : ‖a‖ * pairs 22 ≤ (1-44/1000)*(49/100) := by norm_num [pairs]; linarith
  have hk := image_body e curvature60 hb (by norm_num) hr
  obtain ⟨r,hp,hs⟩ := root 60 (by decide)
  exact ⟨hk,all_mono22 e a r _ hp hs (fun _ hz => stays hs hp.pow_eq_one hz)
    (compact _ _).measurableSet (fun _ hz => hz.1.trans (by norm_num)) ha hk⟩

theorem explicit_three (e : Coordinates) (a : ℂ) (ha : ‖a‖ ≤ 1/30) :
    IsConvexBody (body e 6 (1/100) 4 a) ∧
    CompletelyMixable 3 (uniformOn (body e 6 (1/100) 4 a)) := by
  have hb : ‖a‖ * (4:ℕ) ≤ (2:ℝ)/15 := by norm_num; linarith
  have hr : ‖a‖ * pairs 4 ≤ (1-2/15)*(2/5) := by norm_num [pairs]; linarith
  have hk := image_body e curvature6 hb (by norm_num) hr
  obtain ⟨r,hp,hs⟩ := root 6 (by decide)
  exact ⟨hk,three_mono4 e a r _ hp hs (fun _ hz => stays hs hp.pow_eq_one hz)
    (compact _ _).measurableSet (fun _ hz => hz.1.trans (by norm_num)) ha hk⟩

#print axioms explicit_all
#print axioms explicit_three
end AreaChart.Disc
