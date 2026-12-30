import YangMillsGibbs

/-! Exact time slicing for the original periodic Wilson law. -/
namespace YangMillsPeriodicTransfer
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsWilsonLink
open YangMillsReplica YangMillsPlaquette MeasureTheory Set Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

abbrev Time (l : ℕ+) := ZMod l.val
abbrev Paths (g : GaugeGroup) (l : ℕ+) := Time l → Slice g l
abbrev Clocks (g : GaugeGroup) (l : ℕ+) := Time l → Temporal g l
abbrev EdgeIndex (l : ℕ+) := (Time l × SpatialEdge l) ⊕ (Time l × SpatialSite l)

def siteIndex (l : ℕ+) : Time l × SpatialSite l ≃ Site l where
  toFun p := siteAt p.2 p.1
  invFun y := (y timeAxis, fun i => y i.castSucc)
  left_inv := by rintro ⟨t,x⟩; simp only [siteAt, timeAxis, Fin.snoc_last, Fin.snoc_castSucc]
  right_inv y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [siteAt, timeAxis, Fin.snoc_last, Fin.snoc_castSucc]

def edgeIndex (l : ℕ+) : EdgeIndex l ≃ Edge l where
  toFun := Sum.elim (fun p => (siteAt p.2.1 p.1, p.2.2.castSucc))
    (fun p => (siteAt p.2 p.1, timeAxis))
  invFun e := Fin.lastCases (.inr ((siteIndex l).symm e.1))
    (fun i => .inl (((siteIndex l).symm e.1).1, ((siteIndex l).symm e.1).2, i)) e.2
  left_inv := by
    rintro (⟨t,x,i⟩ | ⟨t,x⟩) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last, Fin.lastCases_castSucc, timeAxis,
        siteIndex, siteAt, Equiv.coe_fn_symm_mk, Fin.snoc_last, Fin.snoc_castSucc]
  right_inv := by
    rintro ⟨y,i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (siteAt ((siteIndex l).symm y).2 ((siteIndex l).symm y).1, timeAxis) = _
      exact Prod.ext ((siteIndex l).apply_symm_apply y) rfl
    · simp only [Fin.lastCases_castSucc, Sum.elim_inl]
      exact Prod.ext ((siteIndex l).apply_symm_apply y) rfl

private def stitch (p : Paths g l × Clocks g l) (e : Edge l) : g.image :=
  Sum.elim (fun i : Time l × SpatialEdge l => p.1 i.1 i.2)
    (fun i : Time l × SpatialSite l => p.2 i.1 i.2) ((edgeIndex l).symm e)

private theorem stitch_space (p : Paths g l × Clocks g l) (t : Time l) (e : SpatialEdge l) :
    stitch p ((edgeIndex l) (.inl (t,e))) = p.1 t e := by simp [stitch]

private theorem stitch_time (p : Paths g l × Clocks g l) (t : Time l) (x : SpatialSite l) :
    stitch p ((edgeIndex l) (.inr (t,x))) = p.2 t x := by simp [stitch]

/-- All spatial and time links, with the period-one case included. -/
def assemble (g : GaugeGroup) (l : ℕ+) :
    (Paths g l × Clocks g l) ≃ᵐ Configuration g l where
  toFun := stitch
  invFun A := (spatialSlice A, temporalSlice A)
  left_inv p := Prod.ext (funext fun t => funext fun e => stitch_space p t e)
    (funext fun t => funext fun x => stitch_time p t x)
  right_inv A := by
    funext e
    obtain ⟨q,rfl⟩ := (edgeIndex l).surjective e
    rcases q with ⟨t,e⟩ | ⟨t,x⟩
    · exact stitch_space _ t e
    · exact stitch_time _ t x
  measurable_toFun := by
    refine measurable_pi_lambda _ fun e => ?_
    obtain ⟨q,rfl⟩ := (edgeIndex l).surjective e
    rcases q with ⟨t,e⟩ | ⟨t,x⟩
    · change Measurable (fun p : Paths g l × Clocks g l => stitch p ((edgeIndex l) (.inl (t,e))))
      simp only [stitch_space]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
    · change Measurable (fun p : Paths g l × Clocks g l => stitch p ((edgeIndex l) (.inr (t,x))))
      simp only [stitch_time]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  measurable_invFun := (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ =>
    measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ =>
    measurable_pi_apply _)

abbrev pathHaar (C : WilsonFamily g) (l : ℕ+) := Measure.pi fun _ : Time l => boundaryHaar C l
abbrev clockHaar (C : WilsonFamily g) (l : ℕ+) := Measure.pi fun _ : Time l => timeHaar C l

/-- Pulling independent edge Haar coordinates into time slices preserves the full product law. -/
theorem haar_assemble (C : WilsonFamily g) (l : ℕ+) :
    MeasurePreserving (assemble g l) ((pathHaar C l).prod (clockHaar C l)) (prior C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  refine ⟨(assemble g l).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have he : (assemble g l) ⁻¹' (univ.pi s) =
      (univ.pi fun t => univ.pi fun e => s ((edgeIndex l) (.inl (t,e)))) ×ˢ
      (univ.pi fun t => univ.pi fun x => s ((edgeIndex l) (.inr (t,x)))) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨fun t e => (stitch_space p t e) ▸ h ((edgeIndex l) (.inl (t,e))),
        fun t x => (stitch_time p t x) ▸ h ((edgeIndex l) (.inr (t,x)))⟩
    · rintro ⟨h₁,h₂⟩ e
      obtain ⟨q,rfl⟩ := (edgeIndex l).surjective e
      rcases q with ⟨t,e⟩ | ⟨t,x⟩
      · change stitch p ((edgeIndex l) (.inl (t,e))) ∈ s ((edgeIndex l) (.inl (t,e)))
        rw [stitch_space]
        exact h₁ t e
      · change stitch p ((edgeIndex l) (.inr (t,x))) ∈ s ((edgeIndex l) (.inr (t,x)))
        rw [stitch_time]
        exact h₂ t x
  rw [MeasurableEquiv.map_apply,he,Measure.prod_prod]
  simp only [pathHaar,clockHaar,boundaryHaar,timeHaar,Measure.pi_pi]
  exact (show _ = ∏ q : EdgeIndex l, C.haar (s ((edgeIndex l) q)) by
    rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]).trans
    ((edgeIndex l).prod_comp (fun e => C.haar (s e)))

private theorem shift_space (x : SpatialSite l) (t : Time l) (i : SpaceAxis) :
    siteAt (x + Pi.single i 1) t = siteAt x t + Pi.single i.castSucc 1 := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change siteAt (x + Pi.single i 1) t (Fin.last 3) = siteAt x t (Fin.last 3) +
      (Pi.single i.castSucc 1 : Site l) (Fin.last 3)
    unfold siteAt
    rw [Fin.snoc_last, Fin.snoc_last, Pi.single_apply, if_neg (Ne.symm (Fin.castSucc_ne_last i)), add_zero]
  · simp [siteAt, Pi.single_apply]

theorem spatial_plaquette (A : Configuration g l) (t : Time l) (x : SpatialSite l) (i j : SpaceAxis) :
    spatialFace (spatialSlice A t) x i j = plaquette A (siteAt x t) i.castSucc j.castSucc := by
  simp only [spatialFace,spatialSlice,plaquette,shift_space]

private def spatialDir (d : SpatialDirections) : Directions :=
  ⟨(d.val.1.castSucc,d.val.2.castSucc), d.property⟩

private def temporalDir (i : SpaceAxis) : Directions := ⟨(i.castSucc,timeAxis), Fin.castSucc_lt_last i⟩

private def dirIndex : SpatialDirections ⊕ SpaceAxis ≃ Directions :=
  Equiv.ofBijective (Sum.elim spatialDir temporalDir) (by decide)

private theorem spatial_part (A : Configuration g l) (t : Time l) :
    (∑ x : SpatialSite l, ∑ d : SpatialDirections, cost A ((siteIndex l) (t,x),dirIndex (.inl d))) =
      spatialEnergy (spatialSlice A t) := by
  unfold spatialEnergy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro d _
  change 1 - (plaquette A (siteAt x t) d.1.1.castSucc d.1.2.castSucc).val.val.trace.re / _ = _
  rw [← spatial_plaquette]

private theorem temporal_part (A : Configuration g l) (t : Time l) :
    (∑ x : SpatialSite l, ∑ i : SpaceAxis, cost A ((siteIndex l) (t,x),dirIndex (.inr i))) =
      temporalEnergy (spatialSlice A t) (spatialSlice A (t+1)) (temporalSlice A t) := by
  unfold temporalEnergy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  change 1 - (plaquette A (siteAt x t) i.castSucc timeAxis).val.val.trace.re / _ = _
  exact congrArg (fun a : g.image => 1 - a.val.val.trace.re / ((g.n+1:ℕ):ℝ))
    (mixed_eq_plaquette A t (x,i)).symm

/-- Each periodic plaquette occurs exactly once as spatial or mixed. -/
theorem energy_time_slices (A : Configuration g l) :
    wilsonEnergy A = ∑ t : Time l, (spatialEnergy (spatialSlice A t) +
      temporalEnergy (spatialSlice A t) (spatialSlice A (t+1)) (temporalSlice A t)) := by
  change (∑ p : Site l × Directions, cost A p) = _
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ p : Time l × SpatialSite l, ∑ q : SpatialDirections ⊕ SpaceAxis,
        cost A ((siteIndex l) p,dirIndex q) := by
      have hd (y : Site l) := dirIndex.sum_comp (fun d => cost A (y,d))
      have hs := (siteIndex l).sum_comp (fun y => ∑ d, cost A (y,d))
      simp_rw [hd]
      exact hs.symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (spatial_part A t) (temporal_part A t)

def ringWeight (β : ℝ) (U : Paths g l) (τ : Clocks g l) : ℝ :=
  ∏ t : Time l, (halfWeight β (U t) * Real.exp (-β * temporalEnergy (U t) (U (t+1)) (τ t)) *
    halfWeight β (U (t+1)))

theorem raw_time_product (A : Configuration g l) (β : ℝ) :
    raw β A = ringWeight β (spatialSlice A) (temporalSlice A) := by
  let S := fun t : Time l => spatialEnergy (spatialSlice A t)
  let V := fun t : Time l => temporalEnergy (spatialSlice A t) (spatialSlice A (t+1)) (temporalSlice A t)
  have shift : (∑ t : Time l, S (t+1)) = ∑ t, S t :=
    Equiv.sum_comp (Equiv.addRight (1 : Time l)) S
  unfold raw ringWeight halfWeight
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum, energy_time_slices]
  apply congrArg Real.exp
  change -β * (∑ t : Time l, (S t + V t)) =
    ∑ t : Time l, ((-(β/2)*S t + -β*V t) + -(β/2)*S (t+1))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,shift]
  ring

theorem raw_assemble (p : Paths g l × Clocks g l) (β : ℝ) :
    raw β (assemble g l p) = ringWeight β p.1 p.2 := by
  have h := (assemble g l).left_inv p
  have h₁ : spatialSlice (assemble g l p) = p.1 := congrArg Prod.fst h
  have h₂ : temporalSlice (assemble g l p) = p.2 := congrArg Prod.snd h
  rw [raw_time_product,h₁,h₂]

def partition (C : WilsonFamily g) (l : ℕ+) (β : ℝ) : ℝ :=
  ∫ p : Paths g l × Clocks g l, ringWeight β p.1 p.2 ∂(pathHaar C l).prod (clockHaar C l)

theorem partition_eq (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :
    part C l β = partition C l β := by
  unfold part partition
  rw [← (haar_assemble C l).integral_comp']
  exact integral_congr_ae (ae_of_all _ fun p => raw_assemble p β)

def slicedLaw (C : WilsonFamily g) (l : ℕ+) (β : ℝ) : Measure (Paths g l × Clocks g l) :=
  ((pathHaar C l).prod (clockHaar C l)).withDensity (fun p => ENNReal.ofReal
    (ringWeight β p.1 p.2 / partition C l β))

/-- The original normalized Wilson measure is exactly the reassembled sliced law. -/
theorem wilson_assemble (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :
    MeasurePreserving (assemble g l) (slicedLaw C l β) (wilsonLaw g l β C.haar) := by
  let a := assemble g l
  let d := fun A : Configuration g l => ENNReal.ofReal (raw β A / part C l β)
  let μ := (pathHaar C l).prod (clockHaar C l)
  have hden (p : Paths g l × Clocks g l) :
      ENNReal.ofReal (ringWeight β p.1 p.2 / partition C l β) = d (a p) := by
    change _ = ENNReal.ofReal (raw β (assemble g l p) / part C l β)
    rw [raw_assemble,partition_eq]
  refine ⟨a.measurable, ?_⟩
  change (μ.withDensity _).map a = (prior C l).withDensity d
  ext s hs
  rw [Measure.map_apply a.measurable hs,withDensity_apply _ (a.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator (a.measurable hs), ← lintegral_indicator hs]
  have h (p : Paths g l × Clocks g l) :
      (a ⁻¹' s).indicator (fun v => ENNReal.ofReal (ringWeight β v.1 v.2 / partition C l β)) p =
        s.indicator d (a p) := by
    by_cases hp : a p ∈ s <;> simp [Set.indicator, hp, hden, Set.mem_preimage]
  simp_rw [h]
  exact ((haar_assemble C l).lintegral_map_equiv (s.indicator d) a).symm

/-- Site-level complex moments with all temporal links retained, for arbitrary insertions. -/
theorem finiteMoment_ring (C : WilsonFamily g) (N p : ℕ) {n : ℕ}
    (labels : Fin n → C.Token) (x : Fin n → Site (C.period p * C.denominator N)) :
    C.finiteMoment N p labels x = ∫ v, ∏ i, C.insertion N p (labels i) (x i)
      (assemble g (C.period p * C.denominator N) v)
      ∂slicedLaw C (C.period p * C.denominator N) (C.beta N p) := by
  unfold WilsonFamily.finiteMoment
  exact ((wilson_assemble C _ _).integral_comp' _).symm

def slabRing (C : WilsonFamily g) (β : ℝ) (U : Paths g l) : ℝ :=
  ∏ t : Time l, (halfWeight β (U t) * slabWeight C β (U t) (U (t+1)) * halfWeight β (U (t+1)))

/-- Exact integration of all independent temporal-link layers, including one-period rings. -/
theorem integrate_clocks (C : WilsonFamily g) (β : ℝ) (U : Paths g l) :
    (∫ τ, ringWeight β U τ ∂clockHaar C l) = slabRing C β U := by
  let : IsProbabilityMeasure C.haar := C.probability
  let f := fun (t : Time l) (τ : Temporal g l) => halfWeight β (U t) *
    Real.exp (-β * temporalEnergy (U t) (U (t+1)) τ) * halfWeight β (U (t+1))
  change (∫ τ, ∏ t, f t (τ t) ∂Measure.pi (fun _ : Time l => timeHaar C l)) = _
  rw [integral_fintype_prod_eq_prod]
  unfold slabRing
  apply Finset.prod_congr rfl
  intro t _
  unfold f
  rw [integral_mul_const,integral_const_mul]
  rfl

/-- The full periodic law applied to a continuous spatial-trajectory observable. -/
theorem spatial_observable_ring (C : WilsonFamily g) (β : ℝ)
    (F : Paths g l → ℝ) (hF : Continuous F) :
    (∫ A, F (spatialSlice A) ∂wilsonLaw g l β C.haar) =
      (∫ U, slabRing C β U * F U ∂pathHaar C l) / partition C l β := by
  let : IsProbabilityMeasure C.haar := C.probability
  let μ := (pathHaar C l).prod (clockHaar C l)
  have hget : Continuous (fun A : Configuration g l => spatialSlice A) :=
    continuous_pi (fun _ => continuous_pi (fun _ => continuous_apply _))
  have hi : Integrable (fun A : Configuration g l => raw β A * F (spatialSlice A)) (prior C l) :=
    prior_int C ((Real.continuous_exp.comp (continuous_const.mul energy_cont)).mul (hF.comp hget))
  have get (p : Paths g l × Clocks g l) : spatialSlice (assemble g l p) = p.1 :=
    congrArg Prod.fst ((assemble g l).left_inv p)
  have hj : Integrable (fun p : Paths g l × Clocks g l => ringWeight β p.1 p.2 * F p.1) μ := by
    have hh : Integrable (fun p : Paths g l × Clocks g l =>
      raw β (assemble g l p) * F (spatialSlice (assemble g l p))) μ :=
      (haar_assemble C l).integrable_comp_of_integrable hi
    simpa only [raw_assemble,get] using hh
  rw [gibbs_integral,partition_eq,← (haar_assemble C l).integral_comp']
  congr 1
  calc
    _ = ∫ p : Paths g l × Clocks g l, ringWeight β p.1 p.2 * F p.1 ∂μ := by
      exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [raw_assemble,get])
    _ = ∫ U, ∫ τ, ringWeight β U τ * F U ∂clockHaar C l ∂pathHaar C l := integral_prod _ hj
    _ = _ := by simp_rw [integral_mul_const,integrate_clocks]

/-- A finite periodic two-time measurement under the original law. -/
theorem spatial_two_point (C : WilsonFamily g) (β : ℝ) (s t : Time l)
    (F G : Slice g l → ℝ) (hF : Continuous F) (hG : Continuous G) :
    (∫ A, F (spatialSlice A s) * G (spatialSlice A t) ∂wilsonLaw g l β C.haar) =
      (∫ U, slabRing C β U * (F (U s) * G (U t)) ∂pathHaar C l) / partition C l β :=
  spatial_observable_ring C β (fun U : Paths g l => F (U s) * G (U t))
    ((hF.comp (continuous_apply s)).mul (hG.comp (continuous_apply t)))

end
end YangMillsPeriodicTransfer

