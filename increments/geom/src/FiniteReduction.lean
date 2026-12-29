import TangentApproximation

/-! Every width test can be imposed already on circumscribed
polyhedra with its own prescribed normals. The limit retains all
marginals and the exact barycentric sum. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

variable {d n : ℕ} {K B : Set (V d)} {I : Type} {q : I → Cut d}
    {S : ℕ → Finset (Cut d)}

lemma eps_zero : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma Approx.body (h : Approx K B q S) (hk : IsConvexBody K) (m : ℕ) :
    IsConvexBody (poly (S m)) :=
  ⟨h.bound.of_isClosed_subset (poly_closed _) (h.outside m),poly_convex _,
    hk.2.2.mono (interior_mono (h.inside m))⟩

lemma Approx.limit_mem (h : Approx K B q S) (hk : IsConvexBody K) {z : ℕ → V d}
    {y : V d} {φ : ℕ → ℕ} (hz : ∀ m, z m ∈ poly (S (φ m)))
    (hφ : Tendsto φ atTop atTop) (hy : Tendsto z atTop (𝓝 y)) : y ∈ K := by
  have he : Tendsto (fun m => infDist (z m) K) atTop (𝓝 (infDist y K)) :=
    ((continuous_infDist_pt K).tendsto y).comp hy
  have hl : infDist y K ≤ 0 :=
    le_of_tendsto_of_tendsto he (eps_zero.comp hφ)
      (Eventually.of_forall fun m => (h.close _ _ (hz m)).le)
  have hu := (mem_closure_iff_infDist_zero (hk.2.2.mono interior_subset)).mpr
    (hl.antisymm infDist_nonneg)
  rwa [hk.1.isClosed.closure_eq] at hu

lemma Approx.stable (h : Approx K B q S) (hk : IsConvexBody K) (x : V d) :
    ∀ᶠ m in atTop, x ∈ poly (S m) ↔ x ∈ K := by
  by_cases hx : x ∈ K
  · exact Eventually.of_forall fun m => iff_of_true (h.inside m hx) hx
  have hp : 0 < infDist x K :=
    (infDist_pos_iff_notMem_closure (hk.2.2.mono interior_subset)).mp
      (by rwa [hk.1.isClosed.closure_eq])
  filter_upwards [eps_zero.eventually_lt_const hp] with m hm
  exact iff_of_false (fun hh => (h.close m x hh).not_ge hm.le) hx

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Approx.integral (h : Approx K B q S) (hk : IsConvexBody K) {f : V d → E}
    (hf : Continuous f) :
    Tendsto (fun m => ∫ x in poly (S m), f x) atTop (𝓝 (∫ x in K, f x)) := by
  have hi : Integrable (B.indicator (fun x => ‖f x‖)) :=
    (hf.norm.continuousOn.integrableOn_compact h.bound).integrable_indicator
      h.bound.measurableSet
  have hm (m) : AEStronglyMeasurable ((poly (S m)).indicator f) volume :=
    hf.aestronglyMeasurable.indicator (poly_closed _).measurableSet
  have hh (m) : ∀ᵐ x ∂volume, ‖(poly (S m)).indicator f x‖ ≤
      B.indicator (fun x => ‖f x‖) x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ poly (S m)
    · rw [indicator_of_mem hx,indicator_of_mem (h.outside m hx)]
    rw [indicator_of_notMem hx,norm_zero]
    exact indicator_nonneg (fun x _ => norm_nonneg (f x)) x
  have hl : ∀ᵐ x ∂volume, Tendsto (fun m => (poly (S m)).indicator f x) atTop
      (𝓝 (K.indicator f x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [h.stable hk x] with m hm
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,indicator_of_mem (hm.mpr hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (hm.not.mpr hx)]
  simpa only [integral_indicator hk.1.measurableSet,
    integral_indicator (poly_closed _).measurableSet] using
      tendsto_integral_of_dominated_convergence _ hm hi hh hl

lemma Approx.average (h : Approx K B q S) (hk : IsConvexBody K) {f : V d → E}
    (hf : Continuous f) :
    Tendsto (fun m => ∫ x, f x ∂uniformOn (poly (S m))) atTop
      (𝓝 (∫ x, f x ∂uniformOn K)) := by
  have hv : Tendsto (fun m => (volume (poly (S m))).toReal) atTop
      (𝓝 (volume K).toReal) := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def] using
      h.integral hk (continuous_const (y := (1:ℝ)))
  have hn : (volume K).toReal ≠ 0 := (body_real_pos hk).ne'
  simpa only [uniformOn,integral_smul_measure,ENNReal.toReal_inv] using
    (hv.inv₀ hn).smul (h.integral hk hf)

lemma pass_test [Fintype I] (hk : IsConvexBody K) (h : Approx K B q S)
    (ha : ∀ m, ∃ x ∈ candidates (S m) q n,
      totalCost q x ≤ (n:ℝ) * ∫ z, score q z ∂uniformOn (poly (S m))) :
    ∃ x ∈ fixedSum n K (n • center K), totalCost q x ≤
      (n:ℝ) * ∫ z, score q z ∂uniformOn K := by
  choose p hp he using ha
  obtain ⟨x,_,φ,hφ,hl⟩ := (isCompact_pi_infinite (fun _ : Fin n => h.bound)).isSeqCompact
    (x := p) (fun m i => h.outside m ((hp m).1.1 i))
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i
    exact h.limit_mem hk (fun m => (hp (φ m)).1.1 i) hφ.tendsto_atTop
      (((continuous_apply i).tendsto x).comp hl)
  · have hc : Continuous fun y : Fin n → V d => ∑ i, y i :=
      continuous_finsetSum _ fun _ _ => continuous_apply _
    have ht : Tendsto (fun m => n • center (poly (S (φ m)))) atTop (𝓝 (n • center K)) :=
      ((h.average hk (f := fun z => z) continuous_id).comp hφ.tendsto_atTop).const_smul n
    exact tendsto_nhds_unique ((hc.tendsto x).comp hl)
      (ht.congr' (Eventually.of_forall fun m => (hp (φ m)).1.2.symm))
  · have hc : Continuous (totalCost (n := n) q) :=
      continuous_finsetSum _ fun _ _ => (score_cont _).comp (continuous_apply _)
    exact le_of_tendsto_of_tendsto ((hc.tendsto x).comp hl)
      (((h.average hk (score_cont q)).comp hφ.tendsto_atTop).const_mul (n:ℝ))
      (Eventually.of_forall fun m => he (φ m))

def FiniteCheck (d n : ℕ) : Prop :=
  ∀ S : Finset (Cut d), IsConvexBody (poly S) → (∀ a ∈ S, touches (poly S) a) →
    ∀ (I : Type) [Fintype I] (q : I → Cut d), listed S q →
      ∃ x ∈ candidates S q n, totalCost q x ≤ (n:ℝ) * ∫ z, score q z ∂uniformOn (poly S)

theorem finite_check_iff (d n : ℕ) (hn : 0 < n) :
    FiniteCheck d n ↔ ∀ K : Set (V d), IsConvexBody K → Exact n K := by
  constructor
  · intro h K hk
    apply (width_iff hk hn).mp
    intro I _ q
    obtain ⟨B,S,hS⟩ := approximate hk q
    exact pass_test hk hS (fun m =>
      h (S m) (hS.body hk m) (hS.touch m) I q (hS.includes m))
  · intro h S hk _ I _ q _
    exact (polytest_iff hk hn).mpr (h _ hk) I q

/-- This is the remaining inequality. It is a test on finite systems
of hyperplanes at the critical count. No law or coupling is quantified
in the hypothesis of the backward implication. -/
theorem finite_reduction :
    WangProblem ↔ ∀ d : ℕ, 2 ≤ d → FiniteCheck d (d+1) := by
  rw [width_reduction]
  constructor
  · exact fun h d hd => (finite_check_iff _ _ (by omega)).mpr fun K hk =>
      (width_iff hk (by omega)).mp (h d K hd hk)
  intro h d K hd hk
  exact (width_iff hk (by omega)).mpr
    ((finite_check_iff _ _ (by omega)).mp (h d hd) K hk)

end Wang.Width
