import Pyramid
import Original
import SimplexVolume

noncomputable section
open MeasureTheory Set Filter SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d n : ℕ}

theorem simplex_mix (hd : 1 ≤ d) (b : AffineBasis (Fin (d+1)) ℝ (V d)) :
    MixBody volume (convexHull ℝ (range b)) := by
  have hm : 2 ≤ d + 1 := by omega
  refine ⟨simplex_body b, ((↑(d+1 : ℕ) : ℝ)⁻¹ • ∑ j, b j),?_⟩
  rw [finrank_euclideanSpace_fin]
  intro n w T ht hw hs
  change Joint _ (fun _ => volumeLaw b)
  rw [← volume_eq b (simple_law hm)]
  apply (frame_joint hm w ht hw hs).push (fun _ => point b)
    (fun _ => (cont_point b).measurable) (level_closed _ _).measurableSet
  intro x hx
  have he (j : Fin (d+1)) : (∑ i, w i * x i j) = T := by
    have hj := congrFun (show ∑ i, w i • x i = fun _ => T from hx) j
    rw [Finset.sum_apply] at hj
    exact hj
  change (∑ i, w i • point b (x i)) = (∑ i, w i) • _
  have ht' : (∑ i, w i) * (↑(d+1:ℕ) : ℝ)⁻¹ = T := by
    rw [hs]; field_simp
  simp only [point,Finset.smul_sum,smul_smul,ht']
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, he]

/-- The stronger target, with the actual integral in the conclusion. -/
def Exact (n : ℕ) (K : Set (V d)) : Prop :=
  ∃ π : Measure (Fin n → V d), IsProbabilityMeasure π ∧
    (∀ i, π.map (fun x => x i) = uniformOn K) ∧
    ∀ᵐ x ∂π, ∑ i, x i = n • ∫ y, y ∂uniformOn K

theorem exact_iff (K : Set (V d)) (h : IsConvexBody K) (n : ℕ) :
    Exact n K ↔ CompletelyMixable n (uniformOn K) := by
  constructor
  · rintro ⟨π,hπ,hm,hs⟩
    exact ⟨π,hπ,hm,_,hs⟩
  rintro ⟨π,hπ,hm,s,hs⟩
  have := uniformOn_probability h
  have hi : Integrable (fun y => y) ((uniformOn K).restrict K) :=
    ContinuousOn.integrableOn_compact h.1 continuous_id.continuousOn
  rw [Measure.restrict_eq_self_of_ae_mem (uniformOn_ae h.1)] at hi
  have he := forced_sum hi hm hs
  exact ⟨π,hπ,hm,hs.mono fun _ hx => hx.trans he⟩

theorem MixBody.exact {K : Set (V d)} (h : MixBody volume K) (n : ℕ)
    (hn : d+1 ≤ n) : Exact n K := by
  obtain ⟨hk,c,hc⟩ := h
  rw [finrank_euclideanSpace_fin] at hc
  apply (exact_iff K hk n).mpr
  obtain ⟨π,hπ,hs,hm⟩ := hc.weaken (by omega) hn (fun _ : Fin n => 1) 1 one_pos
    (fun _ => ⟨zero_le_one,le_rfl⟩) (by simp)
  refine ⟨π,hπ,hm, (∑ _i : Fin n, (1:ℝ)) • c,?_⟩
  filter_upwards [hs] with x hx
  simpa only [level,mem_ofPred_eq,one_smul] using hx

/-- Every pyramid over the product of two full-dimensional simplices,
in any invertible linear coordinates. No hypothesis on coupling is needed. -/
theorem product_pyramid {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : AffineBasis (Fin (p+1)) ℝ (V p)) (b : AffineBasis (Fin (q+1)) ℝ (V q))
    (e : (ℝ × V p × V q) ≃L[ℝ] V (p+q+1)) :
    let K := e '' pyramid (convexHull ℝ (range a) ×ˢ convexHull ℝ (range b))
    IsConvexBody K ∧ Asymmetric K ∧ ∀ n : ℕ, p+q+2 ≤ n → Exact n K := by
  have hh := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
    ((volume : Measure (V p)).prod (volume : Measure (V q)))
  have h := ((MixBody.prod (simplex_mix hp a) (simplex_mix hq b)).pyramid).image volume e
  refine ⟨h.1,(pyramid_asymmetric ?_).image e, fun n hn => h.exact n hn⟩
  let i : Fin (p+1) := 0
  let j : Fin (p+1) := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have ha (k) : a k ∈ convexHull ℝ (range a) :=
    subset_convexHull ℝ _ (mem_range_self k)
  have hb : b 0 ∈ convexHull ℝ (range b) :=
    subset_convexHull ℝ _ (mem_range_self _)
  exact ⟨(a i,b 0),⟨ha i,hb⟩,(a j,b 0),⟨ha j,hb⟩,
    fun he => hij (a.ind.injective (congrArg Prod.fst he))⟩

/-- A concrete three-dimensional family with square base. -/
theorem square_pyramid (e : (ℝ × ℝ × ℝ) ≃L[ℝ] V 3) :
    let K := e '' pyramid (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    IsConvexBody K ∧ Asymmetric K ∧ ∀ n : ℕ, 4 ≤ n →
      CompletelyMixable n (uniformOn K) := by
  have hh := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have h := ((MixBody.prod interval_body interval_body).pyramid).image volume e
  refine ⟨h.1,(pyramid_asymmetric ?_).image e, fun n hn =>
    (exact_iff _ h.1 n).mp (h.exact n hn)⟩
  exact ⟨(0,0),by simp,(1,0),by simp,by simp⟩

end Wang
