import YangMillsWilsonSmallBall
import YangMillsWilsonPeeling

namespace YangMillsRegionalCurvature
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter YangMillsPlaquette YangMillsCycle YangMillsCut YangMillsResponse
open YangMillsWilsonLink YangMillsMatrixBalls YangMillsWilsonSmallBall YangMillsWilsonPeeling
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

abbrev pivot (p : Face l) : Edge l := (p.1,p.2.val.1)
def total (ps : List (Face l)) (U : Configuration g l) := (ps.map (cost U)).sum

private theorem tilt_row {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w f : X → ℝ) (iw : Integrable w μ) (nw : ∀ z, 0 ≤ w z) (norm : (∫ z, w z ∂μ) = 1)
    (nf : ∀ z, 0 ≤ f z) {b t : ℝ} (ht : 0 ≤ t) (tail : Real.exp (-t*b) = 1/8)
    (meas : MeasurableSet {z | f z ≤ b}) (small : (∫ z in {z | f z ≤ b}, w z ∂μ) ≤ 1/8) :
    (∫ z, w z * Real.exp (-t*f z) ∂μ) ≤ 1/4 := by
  let A := {z | f z ≤ b}
  have H (z) : w z * Real.exp (-t*f z) ≤ A.indicator w z + (1/8)*w z := by
    have h := YangMillsHaarPacking.tilt_split (f z) b t (nf z) ht
    rw [tail] at h
    by_cases hz : f z ≤ b
    · rw [if_pos hz] at h
      rw [indicator_of_mem (show z ∈ A from hz)]
      nlinarith [mul_le_mul_of_nonneg_left h (nw z)]
    · rw [if_neg hz,zero_add] at h
      rw [indicator_of_notMem (show z ∉ A from hz),zero_add,mul_comm (1/8:ℝ)]
      exact mul_le_mul_of_nonneg_left h (nw z)
  have bound := integral_mono_of_nonneg (μ := μ)
    (Eventually.of_forall fun z => mul_nonneg (nw z) (Real.exp_pos _).le)
    ((iw.indicator meas).add (iw.const_mul (1/8:ℝ))) (Eventually.of_forall H)
  change _ ≤ ∫ z, {z | f z ≤ b}.indicator w z + (1/8)*w z ∂μ at bound
  rw [integral_add (iw.indicator meas) (iw.const_mul _),integral_indicator meas,integral_const_mul,norm,mul_one] at bound
  linarith

/-- The coupling-independent constant scales the common Laplace parameter as t*beta. -/
theorem regional_moment (hg : g.IsSimple) :
    ∃ t : ℝ, 0 < t ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val) (β : ℝ) (_ : 1 ≤ β)
      (ps : List (Face l)), ps.Pairwise (fun p a => a ∉ neighborhood (pivot p)) →
      (∫ U, Real.exp (-(t*β)*total ps U) ∂wilsonLaw g l β C.haar) ≤ (1/4:ℝ)^ps.length := by
  obtain ⟨η,ep,ballBd⟩ := plaquette_ball hg
  let dim : ℝ := ((g.n+1:ℕ):ℝ)
  have dp : 0 < dim := by dsimp [dim]; positivity
  let b₀ := η^2/(2*dim)
  have bp : 0 < b₀ := by dsimp only [b₀]; positivity
  let t := Real.log 8/b₀
  have tp : 0 < t := div_pos (Real.log_pos (by norm_num)) bp
  refine ⟨t,tp,?_⟩
  intro C l hl β hβ ps sep
  have bet : 0 < β := by linarith
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let F (p : Face l) (U : Configuration g l) := Real.exp (-(t*β)*cost U p)
  have cf (p) : Continuous (F p) := Real.continuous_exp.comp (continuous_const.mul (cost_cont p))
  have row (p : Face l) (U : Configuration g l) :
      (∫ z, conditional C U (pivot p) β z * F p (Function.update U (pivot p) z) ∂C.haar) ≤ 1/4 := by
    let H (z : g.image) := plaquette (Function.update U (pivot p) z) p.1 p.2.val.1 p.2.val.2
    let f (z : g.image) := penalty (H z)
    have eqset : {z | f z ≤ b₀/β} = {z | chord (H z) 1 ≤ η/Real.sqrt β} := by
      ext z
      change f z ≤ b₀/β ↔ chord (H z) 1 ≤ η/Real.sqrt β
      have identity := chord_penalty (H z)
      change chord (H z) 1 ^ 2 = 2*dim*f z at identity
      have sp := Real.sqrt_pos.mpr bet
      have nn : 0 ≤ chord (H z) 1 := norm_nonneg _
      have iff1 : chord (H z) 1 ≤ η/Real.sqrt β ↔ (chord (H z) 1)^2 ≤ (η/Real.sqrt β)^2 :=
        (sq_le_sq₀ nn (div_nonneg ep.le sp.le)).symm
      rw [iff1,identity,div_pow,Real.sq_sqrt bet.le,le_div_iff₀ bet,le_div_iff₀ bet]
      dsimp only [b₀]
      rw [le_div_iff₀ (show 0 < 2*dim by positivity)]
      constructor <;> intro h <;> nlinarith only [h]
    have meas : MeasurableSet {z | f z ≤ b₀/β} := by
      apply measurableSet_le _ measurable_const
      apply (penalty_cont.comp _).measurable
      apply (plaq_cont ..).comp
      apply continuous_pi
      intro k
      by_cases h : k=pivot p
      · subst k; simp only [Function.update_self]; exact continuous_id
      · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : g.image => U k))
    apply tilt_row (conditional C U (pivot p) β) f (compact_int _ (conditional_cont ..)) (fun z => (conditional_pos ..).le)
      (conditional_one ..) (fun z => (unitary_trace_cost_bounds (H z)).1) (mul_pos tp bet).le _ meas
    · rw [eqset]; exact ballBd C l hl U p β hβ 1
    · rw [show -(t*β)*(b₀/β) = -Real.log 8 by dsimp only [t]; field_simp]
      rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  have hold : ps.Pairwise (fun p a => ∀ U z, F a (Function.update U (pivot p) z) = F a U) :=
    sep.imp fun h U z => by
      dsimp only [F]
      rw [cost_eq_off _ (fun k hk => Function.update_of_ne hk ..) _ h]
  have prodBd := product_estimate C bet.le pivot F cf (fun _ _ => (Real.exp_pos _).le) (by norm_num) row ps hold
  have eqn (s : List (Face l)) (U) : faceProduct s F U = Real.exp (-(t*β)*total s U) := by
    induction s with
    | nil => simp [faceProduct,total]
    | cons p s ih =>
      change Real.exp (-(t*β)*cost U p) * faceProduct s F U = Real.exp (-(t*β)*(cost U p+total s U))
      rw [ih,mul_add,Real.exp_add]
  simpa only [eqn] using prodBd

/-- Exponential lower-tail estimate in the true Wilson probability.
The face list only needs its later faces to avoid earlier base pivots. -/
theorem regional_tail (hg : g.IsSimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val) (β : ℝ) (_ : 1 ≤ β)
      (ps : List (Face l)), ps.Pairwise (fun p a => a ∉ neighborhood (pivot p)) →
      (∫ U, if total ps U ≤ c*ps.length/β then (1:ℝ) else 0 ∂wilsonLaw g l β C.haar) ≤
        (1/2:ℝ)^ps.length := by
  obtain ⟨t,tp,mom⟩ := regional_moment hg
  refine ⟨Real.log 2/t,div_pos (Real.log_pos (by norm_num)) tp,?_⟩
  intro C l hl β hb ps sep
  have bet : 0 < β := by linarith
  let : IsProbabilityMeasure (wilsonLaw g l β C.haar) := YangMillsReplica.law_probability C bet.le
  have cm (s : List (Face l)) : Continuous (total (g := g) s) := by
    induction s with
    | nil => exact continuous_const
    | cons p s ih => exact (cost_cont p).add ih
  have nn (s : List (Face l)) (U : Configuration g l) : 0 ≤ total s U := by
    induction s with
    | nil => exact le_rfl
    | cons p s ih => exact add_nonneg (unitary_trace_cost_bounds _).1 ih
  have em (k : ℕ) (x : ℝ) (xp : 0 < x) : (1/x)^k = Real.exp (-(k*Real.log x)) := by
    rw [neg_mul_eq_mul_neg,Real.exp_nat_mul,Real.exp_neg,Real.exp_log xp,one_div]
  have m := mom C l hl β hb ps sep
  rw [em _ 4 (by norm_num)] at m
  have H := YangMillsHaarPacking.low_cost_tail (total ps) (cm ps).measurable (nn ps)
    (mul_pos tp bet).le (b := Real.log 2/t*ps.length/β) m
  rw [em _ 2 (by norm_num)]
  convert H using 2
  have log4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring
  rw [log4]; field_simp; ring

end
end YangMillsRegionalCurvature
