import YangMillsCycleFourier

namespace YangMillsBareSkeleton
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsCycle YangMillsCut YangMillsResponse MeasureTheory Set Filter
open scoped Topology Pointwise
noncomputable section
variable {g : GaugeGroup} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Zero component mean forces a macroscopic displacement of an individual orbit. -/
theorem component_displacement {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (a : Y → g.image) (ha : ∀ x, a x ∈ connectedComponent (1:g.image))
    (f : g.image → E) (hf : ∀ x, ‖f x‖ = 1)
    (hi : Integrable (fun x => f (a x)) μ) (centered : (∫ x, f (a x) ∂μ) = 0) :
    ∃ z ∈ connectedComponent (1:g.image), 1 ≤ dist (f z) (f 1) := by
  by_contra! h
  have half (x : Y) : (1/2:ℝ) ≤ inner ℝ (f 1) (f (a x)) := by
    have hs := h (a x) (ha x)
    rw [dist_comm,dist_eq_norm] at hs
    have eqn := norm_sub_sq_real (f 1) (f (a x))
    rw [hf,hf] at eqn
    nlinarith [sq_lt_sq' (by linarith [norm_nonneg (f 1-f (a x))]) hs]
  have b := integral_mono (integrable_const (1/2:ℝ)) (hi.const_inner (f 1)) half
  rw [integral_const,probReal_univ,one_smul,integral_inner hi,centered,inner_zero_right] at b
  norm_num at b

/-- The same q applies to every Hilbert orbit with continuous vectors;
no operator-norm continuity of the representation is needed. -/
theorem uniform_orbit (g : GaugeGroup) {δ : ℝ} (hp : 0 < δ) :
    ∃ q : ℝ, 0 < q ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (U : Configuration g l)
      (e : YangMillsWilsonLink.Edge l) (β : ℝ), 0 ≤ β →
      ∀ f : g.image → E, Continuous f → (∀ z, ‖f z‖ = 1) →
      (∀ h x, dist (f (h*x)) (f h) = dist (f x) (f 1)) →
      (∃ z ∈ connectedComponent (1:g.image), 1 ≤ dist (f z) (f 1)) →
      ‖barycenter C (conditional C U e β) f‖ ≤ 1-q*Real.exp (-β*δ) := by
  let : CompactSpace g.image := compact_image g
  obtain ⟨W,wo,w1,hw⟩ := uniform_density_ratio g hp
  obtain ⟨K,hK,cov⟩ := bounded_words wo w1
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  refine ⟨1/(8*(K:ℝ)^2),by positivity,?_⟩
  intro C l U e β hβ f cf unit iso hd
  exact word_gap C hK cov _ (conditional_cont C U e β) (fun _ => (conditional_pos ..).le)
    (conditional_one ..) _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by nlinarith))
    (hw C l U e β hβ) f cf unit iso hd

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Iterating an L2 bound on the part orthogonal to coset constants. -/
theorem product_bound (v : ℕ → E) {A d : ℝ} (hA : ‖v 0‖ ≤ A)
    (step : ∀ k, ‖v (k+1)‖ ≤ (1-d)*‖v k‖) (n : ℕ) :
    ‖v n‖ ≤ A*Real.exp (-(n:ℝ)*d) := by
  induction n with
  | zero => simpa using hA
  | succ n ih =>
    calc
      _ ≤ (1-d)*‖v n‖ := step n
      _ ≤ Real.exp (-d)*‖v n‖ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-d)]) (norm_nonneg _)
      _ ≤ Real.exp (-d)*(A*Real.exp (-(n:ℝ)*d)) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm,← Real.exp_add]; push_cast; congr 2; ring

/-- Any polynomial amplitude is absorbed when log(D)=x and the number
of pivots times the one-link contraction deficit grows at least c*exp(b*x). -/
theorem polynomial_weight_vanishes (x : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    (p : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun n => Real.exp (p*x n-c*Real.exp (b*x n))) atTop (𝓝 0) := by
  have lim := Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
  apply squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) _ lim
  have hp : 0 < c*(b/2)^2 := by positivity
  filter_upwards [hx.eventually_ge_atTop 0,hx.eventually_ge_atTop ((p+1)/(c*(b/2)^2))] with n hn ht
  apply Real.exp_le_exp.mpr
  have h1 : b/2*x n ≤ Real.exp (b/2*x n) := by linarith [Real.add_one_le_exp (b/2*x n)]
  have h2 := mul_self_le_mul_self (mul_nonneg (half_pos hb).le hn) h1
  rw [← Real.exp_add,show b/2*x n+b/2*x n = b*x n by ring] at h2
  have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp ht) hn
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]

end
end YangMillsBareSkeleton
