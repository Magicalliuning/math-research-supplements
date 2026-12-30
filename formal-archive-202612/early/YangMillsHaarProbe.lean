import YangMillsGibbs

namespace YangMillsPlaquette
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica MeasureTheory Set Filter
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

open scoped ComplexOrder in
theorem penalty_pos (u : g.image) (hu : u ≠ 1) : 0 < penalty u := by
  apply lt_of_le_of_ne (unitary_trace_cost_bounds u).1
  intro hz
  let A := u.val.val
  have hs : A * A.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp u.val.property
  have hn : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  have ht : A.trace.re = ((g.n+1:ℕ):ℝ) := by
    change 0 = 1-A.trace.re / _ at hz
    apply (div_eq_one_iff_eq hn.ne').mp
    linarith
  have hB : (A-1) * (A-1).conjTranspose = 1-A.conjTranspose-A+1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mul_sub, sub_mul, hs, one_mul, mul_one]
    abel
  have htr : ((A-1) * (A-1).conjTranspose).trace = 0 := by
    rw [hB, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose]
    apply Complex.ext <;> simp [ht]
  have hA := sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr)
  exact hu (Subtype.ext (Subtype.ext hA))


set_option backward.isDefEq.respectTransparency false in
theorem infinite_image (hg : g.IsSimple) : Infinite g.image := by
  classical
  apply not_finite_iff_infinite.mp
  intro hf
  let : Finite g.image := hf
  obtain ⟨X,hX,Y,_,hne⟩ := hg.1
  let f := fun t : ℝ => NormedSpace.exp (t • X)
  have cf : Continuous f := (differentiable_exp_smul_const ℝ X).continuous
  have finiteR : (Set.range f).Finite := by
    apply (Set.finite_range (fun u : g.image => (u.val.val : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ))).subset
    rintro _ ⟨t,rfl⟩
    exact (g.generates X).mp hX t
  have hsub := (isPreconnected_range cf).isDiscrete_iff_subsingleton.mp finiteR.isDiscrete
  have he : f = fun _ => f 0 := funext fun t => hsub (Set.mem_range_self t) (Set.mem_range_self 0)
  have hd := hasDerivAt_exp_smul_const X (0:ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  change HasDerivAt f X 0 at hd
  rw [he] at hd
  have hz : X = 0 := by simpa only [deriv_const] using hd.deriv.symm
  simp [hz] at hne

theorem haar_one_zero (C : WilsonFamily g) (hg : g.IsSimple) : C.haar {1} = 0 := by
  let := infinite_image hg
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  by_contra hn
  exact (measure_ne_top C.haar Set.univ) ((Set.infinite_univ : (Set.univ : Set g.image).Infinite).meas_eq_top
    ⟨_, hn, fun x _ => (Measure.haar_singleton C.haar x).ge⟩)

def probe (k : ℕ) (u : g.image) : ℝ := Real.exp (-((k:ℝ)*penalty u))

theorem probe_cont (k : ℕ) : Continuous (probe (g := g) k) :=
  Real.continuous_exp.comp (continuous_const.mul penalty_cont).neg

theorem probe_bounds (k : ℕ) (u : g.image) : 0 ≤ probe k u ∧ probe k u ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (unitary_trace_cost_bounds u).1)

theorem probe_loss (k : ℕ) (u : g.image) : 1-probe k u ≤ (k:ℝ)*penalty u := by
  have hh := Real.add_one_le_exp (-((k:ℝ)*penalty u))
  unfold probe
  linarith

theorem haar_probe_zero (C : WilsonFamily g) (hg : g.IsSimple) :
    Tendsto (fun k : ℕ => ∫ u, probe k u ∂C.haar) atTop (𝓝 0) := by
  let : IsProbabilityMeasure C.haar := C.probability
  have hae : ∀ᵐ u ∂C.haar, u ≠ (1:g.image) := by
    rw [ae_iff]
    simpa using haar_one_zero C hg
  have hh := tendsto_integral_of_dominated_convergence (μ := C.haar) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun k => (probe_cont k).aestronglyMeasurable) (integrable_const 1)
    (fun k => Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (probe_bounds k u).1] using (probe_bounds k u).2)
    (show ∀ᵐ u ∂C.haar, Tendsto (fun k : ℕ => probe k u) atTop (𝓝 (0:ℝ)) from by
      filter_upwards [hae] with u hu
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (penalty_pos u hu)))
  simpa using hh

end
end YangMillsPlaquette
