import YangMillsWilsonSlab

/-! Exact change of variables for the mixed Wilson plaquettes on one time slab.
The test function may contain a common gauge-invariant spatial tilt. -/
namespace YangMillsWilsonTransfer
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab MeasureTheory Set Filter
open scoped Matrix.Norms.Frobenius BigOperators Topology
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private instance imageSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private theorem rightHaar (C : WilsonFamily g) : C.haar.IsMulRightInvariant := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  constructor
  intro a
  let ν := C.haar.map (· * a)
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const a).aemeasurable
  change ν = C.haar
  simpa using (measure_eq_div_smul ν C.haar (s := univ) (by simp) (by simp))

abbrev boundaryHaar (C : WilsonFamily g) (l : ℕ+) :=
  Measure.pi (fun _ : SpatialEdge l => C.haar)
abbrev timeHaar (C : WilsonFamily g) (l : ℕ+) :=
  Measure.pi (fun _ : SpatialSite l => C.haar)

def gauge (a : Temporal g l) (V : Slice g l) : Slice g l :=
  fun e => a e.1 * V e * (a (e.1 + Pi.single e.2 1))⁻¹

def GaugeInvariant (F : Slice g l → ℝ) := ∀ a V, F (gauge a V) = F V

def incrementWeight (β : ℝ) (x : g.image) : ℝ :=
  Real.exp (-β * (1 - (x⁻¹).val.val.trace.re / ((g.n+1:ℕ):ℝ)))

private def substitution (U : Slice g l) (τ : Temporal g l) :
    Slice g l ≃ᵐ Slice g l :=
  MeasurableEquiv.piCongrRight fun e : SpatialEdge l =>
    (MeasurableEquiv.mulLeft (τ e.1)⁻¹).trans
      (MeasurableEquiv.mulRight (U e * τ (e.1 + Pi.single e.2 1)))

private theorem substitution_preserves (C : WilsonFamily g) (U : Slice g l) (τ : Temporal g l) :
    MeasurePreserving (substitution U τ) (boundaryHaar C l) (boundaryHaar C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := rightHaar C
  let A : Slice g l := fun e => (τ e.1)⁻¹
  let B : Slice g l := fun e => U e * τ (e.1 + Pi.single e.2 1)
  have h (e : SpatialEdge l) : MeasurePreserving (fun x : g.image => A e * x * B e) C.haar C.haar :=
    (measurePreserving_mul_right C.haar (B e)).comp (measurePreserving_mul_left C.haar (A e))
  change MeasurePreserving (fun (X : Slice g l) e => A e * X e * B e)
    (Measure.pi (fun _ : SpatialEdge l => C.haar)) (Measure.pi (fun _ : SpatialEdge l => C.haar))
  exact measurePreserving_pi (α := fun _ : SpatialEdge l => g.image) (β := fun _ : SpatialEdge l => g.image)
    (fun _ => C.haar) (fun _ => C.haar) h

private theorem substitution_eq (U X : Slice g l) (τ : Temporal g l) :
    substitution U τ X = gauge (fun s => (τ s)⁻¹) (fun e => X e * U e) := by
  funext e
  change (τ e.1)⁻¹ * X e * (U e * τ _) = (τ e.1)⁻¹ * (X e * U e) * ((τ _)⁻¹)⁻¹
  simp [mul_assoc]

theorem mixed_substitution (U X : Slice g l) (τ : Temporal g l) (e : SpatialEdge l) :
    mixed U (substitution U τ X) τ e = (X e)⁻¹ := by
  change U e * (τ _ * (((τ e.1)⁻¹ * X e * (U e * τ _))⁻¹ * (τ e.1)⁻¹)) = _
  simp [mul_assoc]

/-- On gauge-invariant tests the temporal links disappear exactly, for each fixed τ. -/
theorem fixed_time_convolution (C : WilsonFamily g) (β : ℝ) (U : Slice g l)
    (τ : Temporal g l) (F : Slice g l → ℝ) (hF : GaugeInvariant F) :
    (∫ V, Real.exp (-β * temporalEnergy U V τ) * F V ∂boundaryHaar C l) =
      ∫ X, (∏ e, incrementWeight β (X e)) * F (fun e => X e * U e) ∂boundaryHaar C l := by
  rw [← (substitution_preserves C U τ).integral_comp']
  apply integral_congr_ae
  filter_upwards with X
  change Real.exp (-β * temporalEnergy U (substitution U τ X) τ) * F (substitution U τ X) = _
  unfold temporalEnergy
  simp only [mixed_substitution, Finset.mul_sum, Real.exp_sum, incrementWeight]
  rw [substitution_eq, hF]

private theorem slab_integrable (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (U : Slice g l)
    (F : Slice g l → ℝ) (hm : Measurable F) {b : ℝ} (hb : ∀ V, |F V| ≤ b) :
    Integrable (fun p : Slice g l × Temporal g l =>
      Real.exp (-β * temporalEnergy U p.1 p.2) * F p.1)
      ((boundaryHaar C l).prod (timeHaar C l)) := by
  let : IsProbabilityMeasure C.haar := C.probability
  have hp (e : SpatialEdge l) : Measurable (fun p : Slice g l × Temporal g l => mixed U p.1 p.2 e) := by
    unfold mixed
    exact measurable_const.mul (((measurable_pi_apply _).comp measurable_snd).mul
      (((measurable_pi_apply _).comp measurable_fst).inv.mul ((measurable_pi_apply _).comp measurable_snd).inv))
  have he : Measurable (fun p : Slice g l × Temporal g l => temporalEnergy U p.1 p.2) := by
    unfold temporalEnergy
    apply Finset.measurable_sum
    intro e _
    have htrace : Continuous (fun x : g.image => x.val.val.trace.re) := by
      apply Complex.continuous_re.comp
      exact continuous_finsetSum _ (fun i _ => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i i)
    exact measurable_const.sub ((htrace.measurable.comp (hp e)).div_const _)
  apply (integrable_const (μ := (boundaryHaar C l).prod (timeHaar C l)) b).mono'
    (((Real.measurable_exp.comp (measurable_const.mul he)).mul (hm.comp measurable_fst)).aestronglyMeasurable)
  filter_upwards with p
  change ‖Real.exp (-β * temporalEnergy U p.1 p.2) * F p.1‖ ≤ b
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (temporalEnergy_bounds U p.1 p.2).1))).trans (hb _)

/-- The integrated Wilson temporal slab acts by the product of single-edge Wilson
weights on any bounded measurable gauge-invariant test. -/
theorem slab_convolution (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (U : Slice g l)
    (F : Slice g l → ℝ) (hF : GaugeInvariant F) (hm : Measurable F) {b : ℝ} (hb : ∀ V, |F V| ≤ b) :
    (∫ V, slabWeight C β U V * F V ∂boundaryHaar C l) =
      ∫ X, (∏ e, incrementWeight β (X e)) * F (fun e => X e * U e) ∂boundaryHaar C l := by
  let : IsProbabilityMeasure C.haar := C.probability
  have h := integral_integral_swap (f := fun V τ => Real.exp (-β * temporalEnergy U V τ) * F V)
    (slab_integrable C hβ U F hm hb)
  unfold slabWeight
  simp_rw [← integral_mul_const]
  calc
    _ = _ := h
    _ = _ := by simp_rw [fixed_time_convolution C β U _ F hF]; simp

theorem slab_row_mass (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (U : Slice g l) :
    (∫ V, slabWeight C β U V ∂boundaryHaar C l) =
      (∫ x, incrementWeight β x ∂C.haar) ^ (Fintype.card (SpatialEdge l)) := by
  let : IsProbabilityMeasure C.haar := C.probability
  have h := slab_convolution C hβ U (fun _ => 1) (fun _ _ => rfl) measurable_const
    (b := 1) (fun _ => by simp)
  simpa [integral_fintype_prod_eq_prod] using h

/-! Spatial Wilson half-action for the symmetric one-slab operator. -/
abbrev SpatialDirections := {p : SpaceAxis × SpaceAxis // p.1 < p.2}
def spatialFace (V : Slice g l) (x : SpatialSite l) (i j : SpaceAxis) : g.image :=
  V (x,i) * (V (x + Pi.single i 1,j) *
    ((V (x + Pi.single j 1,i))⁻¹ * (V (x,j))⁻¹))

def spatialEnergy (V : Slice g l) : ℝ :=
  ∑ p : SpatialSite l × SpatialDirections,
    (1 - (spatialFace V p.1 p.2.1.1 p.2.1.2).val.val.trace.re / ((g.n+1:ℕ):ℝ))

def halfWeight (β : ℝ) (V : Slice g l) : ℝ := Real.exp (-(β/2) * spatialEnergy V)

theorem spatialFace_gauge (a : Temporal g l) (V : Slice g l) (x : SpatialSite l) (i j : SpaceAxis) :
    spatialFace (gauge a V) x i j = a x * spatialFace V x i j * (a x)⁻¹ := by
  unfold spatialFace gauge
  rw [show x + Pi.single i 1 + Pi.single j 1 = x + Pi.single j 1 + Pi.single i 1 from add_right_comm ..]
  simp [mul_assoc]

private theorem trace_conj (a v : g.image) :
    (a * v * a⁻¹).val.val.trace = v.val.val.trace := by
  change (a.val.val * v.val.val * (a⁻¹).val.val).trace = _
  rw [Matrix.trace_mul_cycle]
  have h : (a⁻¹).val.val * a.val.val = 1 :=
    congrArg (fun u : g.image => u.val.val) (inv_mul_cancel a)
  rw [h, one_mul]

theorem halfWeight_gauge (β : ℝ) : GaugeInvariant (halfWeight (g := g) (l := l) β) := by
  intro a V
  simp only [halfWeight, spatialEnergy, spatialFace_gauge, trace_conj]

private theorem halfWeight_measurable (β : ℝ) : Measurable (halfWeight (g := g) (l := l) β) := by
  have hs : Measurable (spatialEnergy (g := g) (l := l)) := by
    unfold spatialEnergy
    apply Finset.measurable_sum
    intro p _
    have hf : Measurable (fun V : Slice g l => spatialFace V p.1 p.2.1.1 p.2.1.2) := by
      unfold spatialFace
      exact (measurable_pi_apply _).mul ((measurable_pi_apply _).mul
        ((measurable_pi_apply _).inv.mul (measurable_pi_apply _).inv))
    have ht : Continuous (fun x : g.image => x.val.val.trace.re) := by
      apply Complex.continuous_re.comp
      exact continuous_finsetSum _ (fun i _ => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i i)
    exact measurable_const.sub ((ht.measurable.comp hf).div_const _)
  exact Real.measurable_exp.comp (measurable_const.mul hs)

theorem halfWeight_bounds {β : ℝ} (hβ : 0 ≤ β) (V : Slice g l) :
    0 < halfWeight β V ∧ halfWeight β V ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
  unfold spatialEnergy
  exact Finset.sum_nonneg fun (p : SpatialSite l × SpatialDirections) _ => (YangMillsWilsonLink.unitary_trace_cost_bounds
    (spatialFace V p.1 p.2.1.1 p.2.1.2)).1

/-- Exact interacting slab. The final spatial half-action still depends on every
increment incident to a spatial plaquette. -/
theorem wilson_spatial_transfer (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (U : Slice g l) (F : Slice g l → ℝ) (hF : GaugeInvariant F) (hm : Measurable F)
    {b : ℝ} (hb : ∀ V, |F V| ≤ b) :
    halfWeight β U * (∫ V, slabWeight C β U V * (halfWeight β V * F V) ∂boundaryHaar C l) =
    halfWeight β U * ∫ X, (∏ e, incrementWeight β (X e)) *
      (halfWeight β (fun e => X e * U e) * F (fun e => X e * U e)) ∂boundaryHaar C l := by
  apply congrArg (halfWeight β U * ·)
  apply slab_convolution C hβ U (fun V => halfWeight β V * F V)
  · intro a V
    change halfWeight β (gauge a V) * F (gauge a V) = _
    rw [halfWeight_gauge β a V, hF a V]
  · exact (halfWeight_measurable β).mul hm
  · intro V
    rw [abs_mul, abs_of_pos (halfWeight_bounds hβ V).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (halfWeight_bounds hβ V).2).trans (hb V)

/-- A flat slice with one holonomy across the periodic cut in direction i. -/
def flatCut (l : ℕ+) (i : SpaceAxis) (u : g.image) : Slice g l :=
  fun e => if e.2 = i ∧ e.1 i = 0 then u else 1

theorem flatCut_face (i : SpaceAxis) (u : g.image) (x : SpatialSite l)
    (j k : SpaceAxis) (h : j < k) : spatialFace (flatCut l i u) x j k = 1 := by
  by_cases hj : j = i
  · subst j
    have hk : k ≠ i := (ne_of_lt h).symm
    simp [spatialFace, flatCut, hk, Ne.symm hk]
  · by_cases hk : k = i
    · subst k
      simp [spatialFace, flatCut, hj, Ne.symm hj]
    · simp [spatialFace, flatCut, hj, hk]

theorem flatCut_energy (i : SpaceAxis) (u : g.image) : spatialEnergy (flatCut l i u) = 0 := by
  unfold spatialEnergy
  apply Finset.sum_eq_zero
  intro p _
  rw [flatCut_face i u _ _ _ p.2.property]
  change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re / _ = 0
  simp
  rw [div_self (by positivity : (g.n : ℝ)+1 ≠ 0), sub_self]

theorem flatCut_halfWeight (β : ℝ) (i : SpaceAxis) (u : g.image) :
    halfWeight β (flatCut l i u) = 1 := by simp [halfWeight, flatCut_energy]

/-- At any lattice period, a nontrivial cut holonomy cannot be removed by
periodic site gauge transformations, although every spatial plaquette is one. -/
theorem flatCut_not_pure_gauge (i : SpaceAxis) (u : g.image) (hu : u ≠ 1) :
    ¬ ∃ a : Temporal g l, gauge a (fun _ => 1) = flatCut l i u := by
  rintro ⟨a, heq⟩
  let x (n : ℕ) : SpatialSite l := Pi.single i (n : ZMod l.val)
  have step (n : ℕ) : x n + Pi.single i 1 = x (n+1) := by
    funext j
    by_cases hj : j = i <;> simp [x, hj]
  have close : x l.val = x 0 := by simp [x]
  have edge (n : ℕ) : a (x n) * (a (x (n+1)))⁻¹ =
      if (n : ZMod l.val) = 0 then u else 1 := by
    simpa [gauge, flatCut, step, show x n i = (n : ZMod l.val) from Pi.single_eq_same ..] using
      congrFun heq (x n,i)
  have along (n : ℕ) (hn : n+1 ≤ l.val) : a (x (n+1)) = a (x 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n+1 < l.val := by omega
      have hne : ((n+1 : ℕ) : ZMod l.val) ≠ 0 := by
        intro hz
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        omega
      have h := edge (n+1)
      rw [if_neg hne, mul_inv_eq_one] at h
      exact h.symm.trans (ih (by omega))
  have hl : l.val-1+1 = l.val := Nat.sub_add_cancel l.property
  have hz := along (l.val-1) (by omega)
  rw [hl, close] at hz
  have h := edge 0
  simp [hz] at h
  exact hu h.symm

private theorem zero_of_constant_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X : A) (h : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1) : X = 0 := by
  have hd := hasDerivAt_exp_smul_const X (0:ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  rw [h] at hd
  simpa only [deriv_const] using hd.deriv.symm

set_option backward.isDefEq.respectTransparency false in
/-- Lie simplicity in the problem includes a nonzero commutator. It supplies
a nonidentity group element for every gauge group in the target. -/
theorem simple_has_holonomy (hg : g.IsSimple) : ∃ u : g.image, u ≠ 1 := by
  by_contra! h
  obtain ⟨X,hX,Y,_,hne⟩ := hg.1
  have hexp : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
    funext t
    obtain ⟨u, he⟩ := (g.generates X).mp hX t
    rw [← he, h u]
    rfl
  have hz : X = 0 := zero_of_constant_exp X (by exact hexp)
  simp [hz] at hne

theorem exists_flat_orbit (hg : g.IsSimple) (l : ℕ+) :
    ∃ V : Slice g l, spatialEnergy V = 0 ∧ ¬ ∃ a : Temporal g l, gauge a (fun _ => 1) = V := by
  obtain ⟨u,hu⟩ := simple_has_holonomy hg
  exact ⟨flatCut l 0 u, flatCut_energy 0 u, flatCut_not_pure_gauge 0 u hu⟩

end
end YangMillsWilsonTransfer
