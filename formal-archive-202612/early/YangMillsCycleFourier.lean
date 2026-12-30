import YangMillsCycleConditional
import YangMillsCycleTransport
import YangMillsCycleOrbit
import YangMillsCycleScale
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsCut YangMillsResponse MeasureTheory Filter Set
open scoped Topology
noncomputable section
universe u
variable {g : GaugeGroup} {l : ℕ+} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def linkOperator (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) (ρ : g.image →* E →L[ℝ] E) :=
  ∫ z, conditional C U e β z • ρ z ∂C.haar

omit [CompleteSpace E] in
private theorem action_distance (ρ : g.image →* E →L[ℝ] E) (nρ : ∀ z v, ‖ρ z v‖ = ‖v‖)
    (v : E) (h x : g.image) : dist (ρ (h*x) v) (ρ h v) = dist (ρ x v) (ρ 1 v) := by
  simp only [map_mul,map_one,mul_apply_eq_comp,one_apply_eq_self,dist_eq_norm]
  rw [← map_sub,nρ]

/-- No irreducible-representation index, Hilbert space, box, exterior link value,
or choice of a lattice link enters the mesh threshold. The physical rate is arbitrary. -/
theorem running_link_operator (C : WilsonFamily g) (W : WilsonRegularity C) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (U : Configuration g l) (e : Edge l)
      (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (ρ : g.image →* E →L[ℝ] E), Continuous ρ → (∀ z v, ‖ρ z v‖ = ‖v‖) → NoComponentFixed ρ →
      ‖linkOperator C U e (C.beta N p) ρ‖ ≤ Real.exp (-M*C.mesh N) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  obtain ⟨δ,dp,ds⟩ := arbitrarily_large_physical_rate W
  obtain ⟨W₀,wo,w1,hr⟩ := uniform_density_ratio g dp
  obtain ⟨K,hK,hcov⟩ := bounded_words wo w1
  let q := 1/(8*(K:ℝ)^2)
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  have qp : 0 < q := by dsimp [q]; positivity
  filter_upwards [ds q qp M hM, YangMillsInfrared.beta_eventually_exceeds W 0] with N hN hb
  intro p l U e E _ _ _ ρ cρ nρ nf
  let β := C.beta N p
  let r := conditional C U e β
  let t := Real.exp (-β*δ)
  have cr := conditional_cont C U e β
  have ht : t ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb p).le) dp.le)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.exp_pos _).le
  intro v hv
  let f (z : g.image) := ρ z v
  have cf : Continuous f := cρ.clm_apply continuous_const
  obtain ⟨z,hz,hv'⟩ := unit_displacement ρ cρ nρ nf v hv
  have hx : ∃ z ∈ connectedComponent (1:g.image), 1 ≤ dist (f z) (f 1) := by
    exact ⟨z,hz,by simpa [f] using hv'⟩
  have h := word_gap C hK hcov r cr (fun z => (conditional_pos C U e β z).le) (conditional_one C U e β)
    t (Real.exp_pos _) ht (hr C l U e β (hb p).le) f cf (fun z => (nρ z v).trans hv) (action_distance ρ nρ v) hx
  have he : linkOperator C U e β ρ v = barycenter C r f := by
    unfold linkOperator barycenter
    have ci : Integrable (fun z => conditional C U e β z • ρ z) C.haar := compact_int _ (cr.smul cρ)
    rw [ContinuousLinearMap.integral_apply ci]
    rfl
  change ‖linkOperator C U e β ρ v‖ ≤ _
  rw [he]
  change ‖barycenter C r f‖ ≤ 1-q*t at h
  have hN' : M*C.mesh N ≤ q*t := hN p
  linarith [Real.add_one_le_exp (-M*C.mesh N)]

end
end YangMillsCycle
