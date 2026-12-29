import GeometricBound

/- Keeping both reflected copies in the centroid inclusion gives a
better sufficient count for an arbitrary body. -/

noncomputable section
open MeasureTheory Set Filter
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d n m : ℕ} {K : Set (V d)}

theorem union_fraction (hk : IsConvexBody K) (hd : 0 < d) :
    2 * volume.real K ≤ ((d:ℝ)^d + 1) * volume.real (centralPart K) := by
  let c := center K
  let f := fun x => c+c-x
  let a := (1-(d:ℝ)) • c
  let T (x : V d) := a + (d:ℝ) • x
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by positivity
  let q := fun x => c + (d:ℝ)⁻¹ • (x-c)
  have hq (x) (hx : x ∈ K) : q x ∈ centralPart K := by
    have h1 : q x ∈ K := by
      have hu : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd'
      have he : q x = (1-(d:ℝ)⁻¹) • c + (d:ℝ)⁻¹ • x := by
        unfold q; rw [sub_smul,one_smul,smul_sub]; abel
      rw [he]
      exact hk.2.1 (center_mem hk) hx (sub_nonneg.mpr hu) (by positivity) (sub_add_cancel _ _)
    have h2 : f (q x) ∈ K := by
      have he : f (q x) = c + (d:ℝ)⁻¹ • (c-x) := by
        unfold f q; simp only [smul_sub]; abel
      rw [he]
      exact centroid_reflection hk hd hx
    exact ⟨h1,h2⟩
  have hsub : K ∪ (f ⁻¹' K) ⊆ T '' centralPart K := by
    intro x hx
    refine ⟨q x,?_,?_⟩
    · rcases hx with hx|hx
      · exact hq x hx
      · have h0 := hq (f x) hx
        have he : f (q (f x)) = q x := by unfold f q; simp only [smul_sub,smul_add]; abel
        rw [← he]
        exact ⟨h0.2,show f (f (q (f x))) ∈ K by
          rw [show f (f (q (f x))) = q (f x) from sub_sub_cancel _ _]; exact h0.1⟩
    · unfold T a q
      rw [sub_smul,one_smul,smul_add,smul_inv_smul₀ hp.ne']
      abel
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_add_left volume (c+c)).comp (Measure.measurePreserving_neg volume)
  have hv : volume (f ⁻¹' K) = volume K := hf.measure_preimage hk.1.measurableSet.nullMeasurableSet
  have hI := measureReal_union_add_inter (μ := volume)
    (hk.1.measurableSet.preimage hf.measurable) hk.1.measure_lt_top.ne
    (hv.trans_ne hk.1.measure_lt_top.ne)
  have hQ : IsCompact (centralPart K) := lens_compact hk.1 _
  have hl := measureReal_mono (μ := volume) hsub
    (hQ.image (show Continuous T by unfold T; fun_prop)).measure_lt_top.ne
  have hV : volume.real (f ⁻¹' K) = volume.real K := congrArg ENNReal.toReal hv
  rw [hV] at hI
  unfold T at hl
  have he : volume.real ((fun x => a + (d:ℝ) • x) '' centralPart K) =
      (d:ℝ)^d * volume.real (centralPart K) := by
    rw [Measure.real,SimplexCone.scaled_volume _ _ hp.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hp.le _)]
    rfl
  rw [he] at hl
  change volume.real (K ∪ (f ⁻¹' K)) + volume.real (centralPart K) = _ at hI
  linarith

theorem union_count (hk : IsConvexBody K) (hd : 0 < d) (hm : Even m) (hr : d ≤ m)
    (hn : m ≤ n) (hb : (m:ℝ) * ((d:ℝ)^d+1) ≤ (n:ℝ) * (1-(d:ℝ)/m)^d * 2) :
    Exact n K := by
  apply sufficient_count hk hd hm hr hn
  have h1 := mul_le_mul_of_nonneg_left (union_fraction hk hd) (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_right hb (measureReal_nonneg (μ := volume) (s := centralPart K))
  linarith only [h1,h2]

theorem plane_34 (K : Set (V 2)) (hk : IsConvexBody K) (n : ℕ) (hn : 34 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  apply (exact_iff _ hk n).mp
  apply union_count hk (by decide) (m := 6) (by decide) (by decide) (by omega)
  have hh : (34:ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

theorem space_399 (K : Set (V 3)) (hk : IsConvexBody K) (n : ℕ) (hn : 399 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  apply (exact_iff _ hk n).mp
  apply union_count hk (by decide) (m := 12) (by decide) (by decide) (by omega)
  have hh : (399:ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

theorem dimension_four (K : Set (V 4)) (hk : IsConvexBody K) (n : ℕ) (hn : 6275 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  apply (exact_iff _ hk n).mp
  apply union_count hk (by decide) (m := 20) (by decide) (by decide) (by omega)
  have hh : (6275:ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

end Wang
