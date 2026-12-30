import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
A strip estimate and its spectral consequence, for arbitrary finite measures.
No quantum field theory, Ward identity, or Wilson estimate is postulated
as an axiom. The analytic family and its bounds are explicit hypotheses.
-/
open Complex Set Filter Topology MeasureTheory Bornology Metric
namespace WardStrip

/-- Gaussian damping in a finite rectangle. No bound at infinite rapidity is needed. -/
theorem rectangle {b U a d : ℝ} {f : ℂ → ℂ}
    (hb : 0 < b) (hU : 0 < U) (hd : 0 ≤ d) (hpay : a ≤ d * U^2)
    (hf : DiffContOnCl ℂ f (im ⁻¹' Ioo (-b) b))
    (hside : ∀ z : ℂ, z.re ∈ ({-U, U} : Set ℝ) → z.im ∈ Icc (-b) b → ‖f z‖ ≤ 1)
    (hedge : ∀ z : ℂ, z.re ∈ Icc (-U) U → z.im ∈ ({-b, b} : Set ℝ) →
      ‖f z‖ ≤ Real.exp (-a)) :
    ‖f 0‖ ≤ Real.exp (d * b^2 - a) := by
  let g := fun z : ℂ => Complex.exp (-(d : ℂ) * (z * z))
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hnorm (z : ℂ) : ‖g z‖ = Real.exp (d * (z.im^2 - z.re^2)) := by
    simp only [g, Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im]
    congr 1
    ring
  have hh : DiffContOnCl ℂ (fun z => g z • f z) (Ioo (-U) U ×ℂ Ioo (-b) b) :=
    (hg.diffContOnCl.smul hf).mono inter_subset_right
  suffices h : ‖g 0 • f 0‖ ≤ Real.exp (d * b^2 - a) by simpa [g] using h
  refine norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hh ?_ ?_
  · intro z hz
    rw [frontier_reProdIm, closure_Ioo (neg_lt_self hU).ne, frontier_Ioo (neg_lt_self hb),
      closure_Ioo (neg_lt_self hb).ne, frontier_Ioo (neg_lt_self hU)] at hz
    rw [norm_smul, hnorm]
    rcases hz with hor | ver
    · refine (mul_le_mul_of_nonneg_left (hedge z hor.1 hor.2) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have he : z.im^2 = b^2 := by
        rcases (show z.im = -b ∨ z.im = b from hor.2) with h | h <;> simp [h]
      rw [he]
      nlinarith [mul_nonneg hd (sq_nonneg z.re)]
    · refine (mul_le_mul_of_nonneg_left (hside z ver.1 ver.2) (Real.exp_pos _).le).trans ?_
      rw [mul_one, Real.exp_le_exp]
      have he : z.re^2 = U^2 := by
        rcases (show z.re = -U ∨ z.re = U from ver.1) with h | h <;> simp [h]
      have hi : z.im^2 ≤ b^2 := by
        have hi' : z.im ∈ Icc (-b) b := ver.2
        nlinarith [mul_nonneg (sub_nonneg.mpr hi'.1) (sub_nonneg.mpr hi'.2)]
      rw [he, mul_sub]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hi hd) hpay
  · rw [closure_reProdIm, closure_Ioo (neg_lt_self hU).ne, closure_Ioo (neg_lt_self hb).ne]
    exact ⟨by simpa using (show (0:ℝ) ∈ Icc (-U) U from ⟨by linarith,hU.le⟩),
      by simpa using (show (0:ℝ) ∈ Icc (-b) b from ⟨by linarith,hb.le⟩)⟩

/-- Exponential edge bounds on every fixed compact interval of rapidities
exclude the whole open energy interval. R ranges over physical distances.
The Laplace measure is allowed to have an arbitrary continuous part. -/
theorem noSlowSpectrum {b m : ℝ} (hb : 0 < b) (hm : 0 < m)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (F : ℝ → ℂ → ℂ)
    (analytic : ∀ R : ℝ, 0 < R → DiffContOnCl ℂ (F R) (im ⁻¹' Ioo (-b) b))
    (bounded : ∀ R : ℝ, 0 < R → ∀ z : ℂ, z.im ∈ Icc (-b) b → ‖F R z‖ ≤ 1)
    (edge : ∀ c ∈ Ioo (0 : ℝ) m, ∀ U : ℝ, 0 < U → ∀ᶠ R : ℝ in atTop,
      ∀ z : ℂ, z.re ∈ Icc (-U) U → z.im ∈ ({-b, b} : Set ℝ) →
        ‖F R z‖ ≤ Real.exp (-(c * R)))
    (laplace : ∀ R : ℝ, 0 < R → Integrable (fun E => Real.exp (-(E * R))) ν ∧
      (∫ E, Real.exp (-(E * R)) ∂ν) ≤ ‖F R 0‖) :
    ν (Ioo 0 m) = 0 := by
  have exclude (u : ℝ) (hu : u < m) : ν (Iic u) = 0 := by
    obtain ⟨c, hc, hcm⟩ := exists_between (max_lt hm hu)
    have hcu := lt_of_le_of_lt (le_max_right (0 : ℝ) u) hc
    have hc0 := lt_of_le_of_lt (le_max_left (0 : ℝ) u) hc
    let d := (c - u) / (2 * b^2)
    have hd : 0 < d := div_pos (sub_pos.mpr hcu) (by positivity)
    have hscale : d * b^2 = (c - u) / 2 := by
      unfold d
      field_simp
    let U := Real.sqrt (c/d)
    have hU : 0 < U := by unfold U; positivity
    have he : d * U^2 = c := by
      unfold U
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hlim : Tendsto (fun R : ℝ => Real.exp (-(((c-u)/2) * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (show 0 < (c-u)/2 by linarith)))
    have hz : ν.real (Iic u) ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
      filter_upwards [edge c ⟨hc0,hcm⟩ U hU, eventually_gt_atTop (0:ℝ)] with R heR hR
      have h0 := rectangle hb hU (mul_pos hd hR).le
        (show c * R ≤ d * R * U^2 by rw [mul_right_comm, he])
        (analytic R hR) (fun z _ hz => bounded R hR z hz) heR
      obtain ⟨hint, hval⟩ := laplace R hR
      have hlower : ν.real (Iic u) * Real.exp (-(u*R)) ≤ ‖F R 0‖ := by
        rw [← smul_eq_mul, ← setIntegral_const]
        refine le_trans (setIntegral_mono_on (integrableOn_const (by finiteness))
          hint.integrableOn measurableSet_Iic ?_) ?_
        · intro E hE
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hE hR.le))
        · exact (integral_mono_measure Measure.restrict_le_self
            (Eventually.of_forall (fun E => (Real.exp_pos _).le)) hint).trans hval
      apply le_of_mul_le_mul_right _ (Real.exp_pos (-(u*R)))
      rw [← Real.exp_add]
      refine (hlower.trans h0).trans (Real.exp_le_exp.mpr ?_)
      rw [mul_right_comm d R, hscale]
      exact le_of_eq (by ring)
    exact (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm hz measureReal_nonneg)
  apply measure_mono_null (t := ⋃ q : {q : ℚ // (q : ℝ) < m}, Iic (q.val : ℝ))
  · intro E hE
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hE.2
    exact mem_iUnion.mpr ⟨⟨q,hq'⟩,hq.le⟩
  · exact measure_iUnion_null (fun q => exclude _ q.property)

/-- Compact phases and log-convex correlators. The phase on the left can
vary at each arbitrarily large physical distance. On the right one phase
works for all distances with no loss in the ratio. -/
theorem onePhase {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (G : ℕ → X → ℝ) (hc : ∀ n, Continuous (G n))
    (hp : ∀ n x, 0 < G n x)
    (hl : ∀ n x, G (n+1) x ^ 2 ≤ G n x * G (n+2) x) (q : ℝ) :
    (∀ N : ℕ, ∃ n ≥ N, ∃ x, G (n+1) x ≤ q * G n x) ↔
      ∃ x, ∀ n, G (n+1) x ≤ q * G n x := by
  let K := fun n : ℕ => {x | G (n+1) x ≤ q * G n x}
  have closed (n) : IsClosed (K n) := isClosed_le (hc _) (continuous_const.mul (hc _))
  have step (n) : K (n+1) ⊆ K n := by
    intro x hx
    change G (n+2) x ≤ q * G (n+1) x at hx
    show G (n+1) x ≤ q * G n x
    apply le_of_mul_le_mul_left _ (hp (n+1) x)
    calc
      _ = G (n+1) x ^ 2 := by ring
      _ ≤ G n x * G (n+2) x := hl n x
      _ ≤ G n x * (q * G (n+1) x) := mul_le_mul_of_nonneg_left hx (hp n x).le
      _ = _ := by ring
  constructor
  · intro h
    have hne (N) : (K N).Nonempty := by
      obtain ⟨n,hn,x,hx⟩ := h N
      exact ⟨x, (show Antitone K from antitone_nat_of_succ_le step) hn hx⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K step hne (closed 0).isCompact closed
    exact ⟨x,mem_iInter.mp hx⟩
  · rintro ⟨x,hx⟩ N
    exact ⟨N,le_rfl,x,hx N⟩

/-- No ratios have to be measured. Arbitrarily small scaled readings at
arbitrarily late single separations suffice, even with changing phases. -/
theorem singleSeparation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (G : ℕ → X → ℝ) (hc : ∀ n, Continuous (G n))
    (hp : ∀ n x, 0 < G n x)
    (hl : ∀ n x, G (n+1) x ^ 2 ≤ G n x * G (n+2) x)
    {q : ℝ} (hq : 0 < q)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ x, G n x < ε * q^n) :
    ∃ x, ∀ n, G (n+1) x ≤ q * G n x := by
  apply (onePhase G hc hp hl q).mp
  intro N
  by_contra! hN
  obtain ⟨_,_,x₀,_⟩ := h 1 one_pos 0
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn (f := G N) ⟨x₀,mem_univ x₀⟩
    (hc N).continuousOn
  let ε := G N y / q^N
  have hε : 0 < ε := div_pos (hp N y) (by positivity)
  obtain ⟨n,hn,x,hx⟩ := h ε hε N
  suffices hlow : ∀ k ≥ N, ε * q^k ≤ G k x from (not_lt.mpr (hlow n hn)) hx
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    unfold ε
    rw [div_mul_cancel₀ _ (by positivity)]
    exact hy (mem_univ x)
  | succ k hk ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ q]
    exact le_trans (mul_le_mul_of_nonneg_left ih hq.le) (hN k hk x).le

#print axioms WardStrip.rectangle
#print axioms WardStrip.noSlowSpectrum
#print axioms WardStrip.onePhase
#print axioms WardStrip.singleSeparation

end WardStrip
