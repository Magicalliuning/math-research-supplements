import YangMillsCyclePhase
import YangMillsCycleSinglet
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsCycle YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse
open YangMillsPhaseInfrared MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
universe u
variable {g : GaugeGroup} {l : ℕ+}

example (C : WilsonFamily g) (W : WilsonRegularity C) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (U : Configuration g l) (e : Edge l)
      (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (ρ : g.image →* E →L[ℝ] E), Continuous ρ → (∀ z v, ‖ρ z v‖ = ‖v‖) →
      NoComponentFixed ρ → ‖linkOperator C U e (C.beta N p) ρ‖ ≤ Real.exp (-M*C.mesh N) :=
  running_link_operator C W M hM

example {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) (s : List (Edge l))
    (hs : s.Pairwise separated) (A : Edge l → g.image → B) (cA : ∀ e, Continuous (A e)) :
    (∫ Z, raw β (put s U Z) • word s A Z ∂prior C l) =
      (∫ Z, raw β (put s U Z) ∂prior C l) •
        (s.map fun e => ∫ z, conditional C U e β z • A e z ∂C.haar).prod :=
  row_word C β U s hs A cA

example (C : WilsonFamily g) (W : WilsonRegularity C) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (s : List (Edge l)), s.Pairwise separated →
    ∀ tails : Edge l → List (Step l), (∀ e ∈ s, ∀ j ∈ tails e, j.1 ∉ s) →
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (ρ : g.image →* E →L[ℝ] E), Continuous ρ → (∀ z v, ‖ρ z v‖ = ‖v‖) → NoComponentFixed ρ →
    ∀ L : Configuration g l → (E →L[ℝ] E) →L[ℝ] ℝ, Continuous L →
    (∀ U Z, L (put s U Z) = L U) → (∀ U, ‖L U‖ ≤ 1) →
    |∫ U, L U (ρ (pathProduct s tails U)) ∂wilsonLaw g l (C.beta N p) C.haar| ≤
      Real.exp (-M*(s.length*C.mesh N)) :=
  running_exterior_path C W M hM

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A B H J : ColorMatrix ι)
    (hj : H*J = 1) (jh : J*H = 1) : normalizedTrace (A*(H*B*J)) =
      normalizedTrace A * normalizedTrace B + normalizedTrace (traceless A * (H*traceless B*J)) :=
  singlet_split A B H J hj jh

example {C : WilsonFamily g} {o : ℕ → ℕ} (T : Hierarchy C) (P : T.Properties o)
    (W : WilsonRegularity C) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ : g.image →* E →L[ℝ] E) (cρ : Continuous ρ)
    (nρ : ∀ z v, ‖ρ z v‖ = ‖v‖) (nf : NoComponentFixed ρ)
    (a : WilsonProbe C) {R : ℝ} (hR : 0 < R)
    (rep : ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, BareReading C ρ R N (o k) (a.finiteReading N (o k)))
    (hi : Integrable (fun z : Points a.arity × T.Character =>
      a.test z.1 * T.correlation (some z.2) (T.project ∘ a.tokens) z.1) (volume.prod T.phaseMeasure))
    (hc : Continuous (a.phaseReading T)) (nn : ∀ i, 0 ≤ a.phaseReading T i) :
    a.phaseReading T T.selected = 0 :=
  selected_zero_of_bare_reading T P W ρ cρ nρ nf a hR rep hi hc nn

end
#print axioms YangMillsCycle.bounded_words
#print axioms YangMillsCycle.word_displacement
#print axioms YangMillsCycle.translation_bound
#print axioms YangMillsCycle.spread_center
#print axioms YangMillsCycle.word_gap
#print axioms YangMillsCycle.unit_displacement
#print axioms YangMillsCycle.short_action
#print axioms YangMillsCycle.uniform_density_ratio
#print axioms YangMillsCycle.conditional_law
#print axioms YangMillsCycle.conditional_one
#print axioms YangMillsCycle.arbitrarily_large_physical_rate
#print axioms YangMillsCycle.block_energy
#print axioms YangMillsCycle.block_weight
#print axioms YangMillsCycle.rawFactor_density
#print axioms YangMillsCycle.prior_resample
#print axioms YangMillsCycle.wilson_of_block_rows
#print axioms YangMillsCycle.prior_word
#print axioms YangMillsCycle.row_word
#print axioms YangMillsCycle.running_link_operator
#print axioms YangMillsCycle.running_path
#print axioms YangMillsCycle.running_exterior_path
#print axioms YangMillsCycle.normalizedTrace_traceless
#print axioms YangMillsCycle.singlet_split
#print axioms YangMillsCycle.wilson_singlet_covariance
#print axioms YangMillsCycle.bare_readings_small
#print axioms YangMillsCycle.selected_zero_of_bare_reading
