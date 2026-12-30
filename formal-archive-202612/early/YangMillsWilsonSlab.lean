import YangMillsWilsonLink

/-! Bounds on the explicit temporal-plaquette factor on one Wilson slab and
its tilt by a positive boundary weight. An application to a physical transfer
operator needs its Perron vector and the identification of that operator. -/
namespace YangMillsWilsonSlab
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section

abbrev SpatialSite (l : ℕ+) := SpaceAxis → ZMod l.val
abbrev SpatialEdge (l : ℕ+) := SpatialSite l × SpaceAxis
abbrev Slice (g : GaugeGroup) (l : ℕ+) := SpatialEdge l → g.image
abbrev Temporal (g : GaugeGroup) (l : ℕ+) := SpatialSite l → g.image
variable {g : GaugeGroup} {l : ℕ+}

/-- The mixed plaquette in direction (i,time), joining adjacent time slices. -/
def mixed (U V : Slice g l) (τ : Temporal g l) (e : SpatialEdge l) : g.image :=
  U e * (τ (e.1 + Pi.single e.2 1) * ((V e)⁻¹ * (τ e.1)⁻¹))


/-- Read the two spatial slices and temporal links from an actual configuration
of the original periodic Wilson family. -/
def siteAt (x : SpatialSite l) (t : ZMod l.val) : Site l := Fin.snoc x t

def spatialSlice (A : Configuration g l) (t : ZMod l.val) : Slice g l :=
  fun e => A (siteAt e.1 t, e.2.castSucc)

def temporalSlice (A : Configuration g l) (t : ZMod l.val) : Temporal g l :=
  fun x => A (siteAt x t, timeAxis)

private theorem siteAt_space (x : SpatialSite l) (t : ZMod l.val) (i : SpaceAxis) :
    siteAt (x + Pi.single i 1) t = siteAt x t + Pi.single i.castSucc 1 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change siteAt (x + Pi.single i 1) t (Fin.last 3) = siteAt x t (Fin.last 3) +
      (Pi.single i.castSucc 1 : Site l) (Fin.last 3)
    unfold siteAt
    rw [Fin.snoc_last, Fin.snoc_last, Pi.single_apply, if_neg (Ne.symm (Fin.castSucc_ne_last i)), add_zero]
  · simp [siteAt, Pi.single_apply]

private theorem siteAt_time (x : SpatialSite l) (t : ZMod l.val) :
    siteAt x (t+1) = siteAt x t + Pi.single timeAxis 1 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change siteAt x (t+1) (Fin.last 3) = siteAt x t (Fin.last 3) +
      (Pi.single (Fin.last 3) 1 : Site l) (Fin.last 3)
    unfold siteAt
    rw [Fin.snoc_last, Fin.snoc_last, Pi.single_eq_same]
  · change siteAt x (t+1) k.castSucc = siteAt x t k.castSucc +
      (Pi.single (Fin.last 3) 1 : Site l) k.castSucc
    unfold siteAt
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Pi.single_apply, if_neg (Fin.castSucc_ne_last k), add_zero]

theorem mixed_eq_plaquette (A : Configuration g l) (t : ZMod l.val) (e : SpatialEdge l) :
    mixed (spatialSlice A t) (spatialSlice A (t+1)) (temporalSlice A t) e =
      plaquette A (siteAt e.1 t) e.2.castSucc timeAxis := by
  simp only [mixed, spatialSlice, temporalSlice, plaquette, siteAt_space, siteAt_time]

def temporalEnergy (U V : Slice g l) (τ : Temporal g l) : ℝ :=
  ∑ e, (1 - (mixed U V τ e).val.val.trace.re / ((g.n+1:ℕ):ℝ))

theorem spatialEdge_count (l : ℕ+) : Fintype.card (SpatialEdge l) = 3 * l.val^3 := by
  simp [SpatialEdge, SpatialSite, SpaceAxis, Nat.mul_comm]

theorem temporalEnergy_bounds (U V : Slice g l) (τ : Temporal g l) :
    0 ≤ temporalEnergy U V τ ∧ temporalEnergy U V τ ≤ 2 * (Fintype.card (SpatialEdge l):ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun e _ => (unitary_trace_cost_bounds (mixed U V τ e)).1)
  · unfold temporalEnergy
    calc
      _ ≤ ∑ _e : SpatialEdge l, (2:ℝ) := Finset.sum_le_sum (fun e _ =>
        (unitary_trace_cost_bounds (mixed U V τ e)).2)
      _ = _ := by simp [mul_comm]

private theorem continuous_temporalEnergy (U V : Slice g l) :
    Continuous (temporalEnergy U V) := by
  unfold temporalEnergy
  apply continuous_finsetSum
  intro e _
  have hp : Continuous (fun τ : Temporal g l => mixed U V τ e) := by
    unfold mixed
    exact continuous_const.mul ((continuous_apply _).mul
      (continuous_const.mul (continuous_apply _).inv))
  have hm : Continuous fun τ : Temporal g l => (mixed U V τ e).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hp)
  apply Continuous.sub continuous_const
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ (fun i _ => hm.matrix_elem i i)

/-- Integration over the temporal links uses their product Haar probability. -/
def slabWeight (C : WilsonFamily g) (β : ℝ) (U V : Slice g l) : ℝ :=
  ∫ τ : Temporal g l, Real.exp (-β * temporalEnergy U V τ)
    ∂(Measure.pi (fun _ : SpatialSite l => C.haar))

theorem slabWeight_bounds (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (U V : Slice g l) :
    Real.exp (-(2*β*(Fintype.card (SpatialEdge l):ℝ))) ≤ slabWeight C β U V ∧
      slabWeight C β U V ≤ 1 := by
  let : IsProbabilityMeasure C.haar := C.probability
  let μ := Measure.pi (fun _ : SpatialSite l => C.haar)
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let f := fun τ : Temporal g l => Real.exp (-β * temporalEnergy U V τ)
  have hb (τ : Temporal g l) : Real.exp (-(2*β*(Fintype.card (SpatialEdge l):ℝ))) ≤ f τ ∧ f τ ≤ 1 := by
    have h := temporalEnergy_bounds U V τ
    constructor
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left h.2 hβ]
    · apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) h.1
  have cont : Continuous f := Real.continuous_exp.comp (continuous_const.mul (continuous_temporalEnergy U V))
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology g.image :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : OpensMeasurableSpace (Temporal g l) :=
    Pi.opensMeasurableSpace (ι := SpatialSite l) (X := fun _ => g.image)
  have hf : Integrable f μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' cont.aestronglyMeasurable
    exact Eventually.of_forall fun τ => by
      rw [Real.norm_of_nonneg (show 0 ≤ f τ from (Real.exp_pos _).le)]
      exact (hb τ).2
  change Real.exp _ ≤ ∫ τ, f τ ∂μ ∧ ∫ τ, f τ ∂μ ≤ 1
  constructor
  · simpa using integral_mono (integrable_const _) hf (fun τ => (hb τ).1)
  · simpa using integral_mono hf (integrable_const _) (fun τ => (hb τ).2)

/-- A common positive boundary tilt J (W times the Perron vector in a Doob
transform) cancels from the minorization constant. -/
theorem tilted_density_lower {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c J : X → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hlo : ∀ y, a ≤ c y) (hhi : ∀ y, c y ≤ 1) (hJ : ∀ y, 0 ≤ J y)
    (hZ : 0 < ∫ y, J y ∂μ) (ha' : 0 < a)
    (hI : Integrable J μ) (hrow : Integrable (fun y => c y * J y) μ) (y : X) :
    a * (J y / ∫ z, J z ∂μ) ≤ c y * J y / ∫ z, c z * J z ∂μ := by
  have lower : a * (∫ z, J z ∂μ) ≤ ∫ z, c z * J z ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hI.const_mul a) hrow (fun z => mul_le_mul_of_nonneg_right (hlo z) (hJ z))
  have upper : (∫ z, c z * J z ∂μ) ≤ ∫ z, J z ∂μ :=
    integral_mono hrow hI (fun z => mul_le_of_le_one_left (hJ z) (hhi z))
  have hD := (mul_pos ha' hZ).trans_le lower
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (mul_nonneg ha (hJ y)) hD upper).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hlo y) (hJ y)) hD.le)

/-- In a finite slice this lower density is independent of the chosen common
boundary tilt. It applies in particular when J is the spatial half-action
factor times a positive Perron eigenfunction and the indicated integrals exist. -/
theorem wilson_tilted_slab (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (μ : Measure (Slice g l)) (J : Slice g l → ℝ) (U V : Slice g l)
    (hJ : ∀ y, 0 ≤ J y) (hZ : 0 < ∫ y, J y ∂μ) (hI : Integrable J μ)
    (hrow : Integrable (fun y => slabWeight C β U y * J y) μ) :
    Real.exp (-(2*β*(Fintype.card (SpatialEdge l):ℝ))) * (J V / ∫ z, J z ∂μ) ≤
      slabWeight C β U V * J V / ∫ z, slabWeight C β U z * J z ∂μ := by
  exact tilted_density_lower μ _ J (Real.exp_pos _).le (fun y => (slabWeight_bounds C hβ U y).1)
    (fun y => (slabWeight_bounds C hβ U y).2) hJ hZ (Real.exp_pos _) hI hrow V

/-- Even repeating the raw finite-slice Doeblin coefficient over one physical
time unit cannot give a strict bound surviving refinement when k ≥ 2D.
Here D is the number of time steps and exp(-k) is the single-step floor. -/
theorem iterated_floor_lower (D : ℕ) {k : ℝ} (hk : 2*(D:ℝ) ≤ k) :
    1 - 1/((D:ℝ)+1) ≤ (1 - Real.exp (-k))^D := by
  let d := (D:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hsum : 0 < d+1 := by positivity
  have hx : (d+1)^2 ≤ Real.exp k := by
    calc
      _ ≤ (Real.exp d)^2 := by
        exact pow_le_pow_left₀ hsum.le (Real.add_one_le_exp d) _
      _ = Real.exp (d+d) := by rw [pow_two, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [d]; linarith)
  have hdamp : d * Real.exp (-k) ≤ 1/(d+1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos k) hsum).mpr
    nlinarith [hx]
  have he : Real.exp (-k) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [d] at *; linarith)
  have hbern := one_add_mul_le_pow (a := - Real.exp (-k)) (by linarith : (-2:ℝ) ≤ -Real.exp (-k)) D
  change 1 - 1/(d+1) ≤ _
  have hm : 1 - d * Real.exp (-k) ≤ (1 - Real.exp (-k))^D := by
    simpa [d, sub_eq_add_neg] using hbern
  exact (sub_le_sub_left hdamp 1).trans hm

theorem iterated_floor_tendsto_one (k : ℕ → ℝ) (hk : ∀ᶠ D : ℕ in atTop, 2*(D:ℝ) ≤ k D) :
    Tendsto (fun D => (1 - Real.exp (-k D))^D) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun D : ℕ => (1 - Real.exp (-k D))^D)
    (g := fun D : ℕ => 1 - 1/((D:ℝ)+1)) (h := fun _ : ℕ => (1:ℝ))
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact tendsto_const_nhds
  · exact hk.mono (fun D h => iterated_floor_lower D h)
  · filter_upwards [hk] with D h
    have h0 : 0 ≤ k D := by linarith [Nat.cast_nonneg (α:=ℝ) D]
    apply pow_le_one₀
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0))
    · linarith [Real.exp_pos (-k D)]

/-- For a lattice with D time steps per physical unit, the global Haar-floor
estimate degenerates at least this fast whenever the side in sites is ≥D. -/
theorem physical_unit_floor (D : ℕ) (l : ℕ+) (hside : D ≤ l.val) {β : ℝ} (hβ : 1 ≤ β) :
    1 - 1/((D:ℝ)+1) ≤
      (1-Real.exp (-(2*β*(Fintype.card (SpatialEdge l):ℝ))))^D := by
  apply iterated_floor_lower
  have hcard : D ≤ Fintype.card (SpatialEdge l) := by
    rw [spatialEdge_count]
    have hpow : l.val^1 ≤ l.val^3 :=
      Nat.pow_le_pow_right l.property (by decide : 1 ≤ 3)
    simp only [pow_one] at hpow
    omega
  have hc : (D:ℝ) ≤ (Fintype.card (SpatialEdge l):ℝ) := by exact_mod_cast hcard
  nlinarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) (Fintype.card (SpatialEdge l)))]

end
end YangMillsWilsonSlab
