import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2

/-!
# Detecting a nonvacuum state in the selected Yang–Mills hierarchy

Cyclicity reduces nontriviality of the Hilbert space to a single smeared field
whose vacuum fluctuation is nonzero. The centered trace gives a separate
sufficient test using only the two-point function with zero field tags.
-/

namespace YangMillsNonvacuum

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set
open scoped Topology

variable {H : HilbertSpace} {L : FieldLabels}

/-- A state outside the vacuum line exists exactly when one field insertion
already takes the vacuum outside that line. -/
theorem nonvacuum_iff_one_insertion (F : FieldSystem H L) (hD : F.DomainAxioms) :
    (∃ v : H.carrier, ¬ ∃ z : ℂ, z • F.vacuum.1 = v) ↔
      ∃ (a : L.carrier) (f : YangMills.TestFunction),
        ¬ ∃ z : ℂ, z • F.vacuum.1 = (F.field a f F.vacuum).1 := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra! hline
    let V : Submodule ℂ H.carrier := ℂ ∙ F.vacuum.1
    have word_mem (w : List (L.carrier × YangMills.TestFunction)) : (F.vector w).1 ∈ V := by
      induction w with
      | nil => exact Submodule.mem_span_singleton_self _
      | cons letter tail ih =>
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp ih
        have heq : s • F.vacuum = F.vector tail := Subtype.ext hs
        change (F.field letter.1 letter.2 (F.vector tail)).1 ∈ V
        rw [← heq, map_smul]
        exact V.smul_mem s (Submodule.mem_span_singleton.mpr (hline letter.1 letter.2))
    have hin : F.domain ≤ V := by
      rw [hD.cyclicVacuum, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      exact word_mem w
    have hclosed : IsClosed (V : Set H.carrier) := V.closed_of_finiteDimensional
    have hmem : v ∈ V :=
      closure_minimal (show (F.domain : Set H.carrier) ⊆ V from hin) hclosed (hD.denseDomain v)
    exact hv (Submodule.mem_span_singleton.mp hmem)
  · rintro ⟨a, f, h⟩
    exact ⟨(F.field a f F.vacuum).1, h⟩

/-- The norm of the fluctuation uses the normalized vacuum and its usual
complex Hilbert space inner product. -/
theorem nonvacuum_iff_positive_fluctuation (F : FieldSystem H L) (hD : F.DomainAxioms) :
    (∃ v : H.carrier, ¬ ∃ z : ℂ, z • F.vacuum.1 = v) ↔
      ∃ (a : L.carrier) (f : YangMills.TestFunction),
        let u := (F.field a f F.vacuum).1
        0 < ‖u - (inner ℂ F.vacuum.1 u) • F.vacuum.1‖ := by
  have hnorm : inner ℂ F.vacuum.1 F.vacuum.1 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hD.normalizedVacuum]
    norm_num
  have residual (v : H.carrier) :
      (¬ ∃ z : ℂ, z • F.vacuum.1 = v) ↔ 0 < ‖v - (inner ℂ F.vacuum.1 v) • F.vacuum.1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    constructor
    · intro h heq
      exact h ⟨_, heq.symm⟩
    · rintro h ⟨c, rfl⟩
      exact h (by rw [inner_smul_right, hnorm, mul_one])
  rw [nonvacuum_iff_one_insertion F hD]
  exact exists_congr fun a => exists_congr fun f => residual (F.field a f F.vacuum).1

private theorem centered_operator_on_vacuum_line (F : FieldSystem H L)
    (A : F.domain →ₗ[ℂ] F.domain) (hc : inner ℂ F.vacuum.1 (A F.vacuum).1 = 0)
    (line : ∀ v : H.carrier, ∃ z : ℂ, z • F.vacuum.1 = v) : A = 0 := by
  obtain ⟨s, hs⟩ := line (A F.vacuum).1
  have hsquare : inner ℂ (A F.vacuum).1 (A F.vacuum).1 = 0 := by
    calc
      _ = inner ℂ (s • F.vacuum.1) (A F.vacuum).1 :=
        congrArg (fun u => inner ℂ u (A F.vacuum).1) hs.symm
      _ = 0 := by simp [hc]
  have hz : A F.vacuum = 0 := Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp hsquare)
  apply LinearMap.ext
  intro v
  obtain ⟨t, ht⟩ := line v.1
  have heq : t • F.vacuum = v := Subtype.ext ht
  rw [← heq, map_smul, hz, smul_zero]
  rfl

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- Faithfulness and centering turn a nonzero trace field into a nonvacuum
state, without requiring the trace operator to create a state from the vacuum. -/
theorem nonvacuum_of_trace_ne (T : Hierarchy C) (R : T.Reconstructed)
    (tr : T.TraceTest) (hne : T.centeredTrace ≠ 0) :
    ∃ v : T.H.carrier, ¬ ∃ z : ℂ, z • T.theory.fields.vacuum.1 = v := by
  have hlabel : T.toLabel 4 T.centeredTrace ≠ 0 := by
    intro hz
    apply hne
    apply R.injective 4
    simpa using hz
  obtain ⟨f, hf⟩ := R.faithful _ hlabel
  by_contra! line
  exact hf (centered_operator_on_vacuum_line _ _ (tr.centered f) line)

/-- The positive short-distance coefficient forces the trace two-point
function to be nonzero for every sufficiently small positive separation. -/
theorem eventually_traceTwo_ne (T : Hierarchy C) (tr : T.TraceTest) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, T.traceTwo r ≠ 0 := by
  have hc : ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast tr.amplitudePositive.ne'
  filter_upwards [tr.shortDistance.eventually_ne hc] with r hr
  intro hz
  exact hr (by rw [hz, smul_zero])

/-- For the selected phase it suffices that the two-point function with two
zero degree-four labels vanishes at arbitrarily small positive separations. -/
theorem nonvacuum_of_zero_tag (T : Hierarchy C) (R : T.Reconstructed)
    (tr : T.TraceTest)
    (zeroTag : ∃ᶠ r : ℝ in 𝓝[>] 0,
      T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4, 0⟩) (Hierarchy.timePair r) = 0) :
    ∃ v : T.H.carrier, ¬ ∃ z : ℂ, z • T.theory.fields.vacuum.1 = v := by
  apply nonvacuum_of_trace_ne T R tr
  intro hz
  obtain ⟨r, hzero, hne⟩ := (zeroTag.and_eventually (eventually_traceTwo_ne T tr)).exists
  exact hne (by simpa [Hierarchy.traceTwo, hz] using hzero)


/-- On this same hierarchy a nonzero centered trace already gives the upper
cutoff in the target. No long-time decay estimate enters this conclusion. -/
theorem finite_cutoff_of_trace_ne (T : Hierarchy C) (R : T.Reconstructed)
    (tr : T.TraceTest) (hne : T.centeredTrace ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < c} ≠ 0 := by
  obtain ⟨v, hv⟩ := nonvacuum_of_trace_ne T R tr hne
  exact OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.finite_cutoff_of_positive_weight _ v
    (OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.positive_weight_of_nonvacuum _ R.wightman.w0 v hv)

/-- For the two physical points used in the trace test, their times are
strictly ordered at every positive separation. -/
private theorem ordered_timePair {r : ℝ} (hr : 0 < r) :
    StrictMono (fun i : Fin 2 => time (Hierarchy.timePair r i)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | exact (absurd hij (by decide)) | (change -(r / 2) < r / 2; linarith)

/-- This interface retains the label multilinearity of the concrete
construction's two-point waves. It is a property of the selected hierarchy. -/
def TwoPointMultilinear (T : Hierarchy C) : Prop :=
  ∀ (z : Fin 2 → ℂ) (x : Fin 2 → YangMills.Space),
    ∃ A : MultilinearMap ℂ (fun _ : Fin 2 => T.labels.carrier) ℂ,
      ∀ a : Fin 2 → T.Tag, T.continuation a z x = A (fun i => T.toLabel (a i).1 (a i).2)

/-- At strictly ordered imaginary times the root identity transfers the
vanishing of a multilinear wave to the selected Euclidean correlation. -/
theorem zero_tag_of_multilinear (T : Hierarchy C) (R : T.Reconstructed)
    (waves : TwoPointMultilinear T) {r : ℝ} (hr : 0 < r) :
    T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4, 0⟩) (Hierarchy.timePair r) = 0 := by
  let x := Hierarchy.timePair r
  let a : Fin 2 → T.Tag := fun _ => ⟨4, 0⟩
  obtain ⟨A, hA⟩ := waves (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x)
  change T.correlation (some T.selected) a x = 0
  rw [← R.root a x (ordered_timePair hr), hA a]
  apply A.map_coord_zero (0 : Fin 2)
  exact map_zero (T.toLabel 4)

/-- A hierarchy retaining multilinear waves automatically has an excitation
in a bounded positive-energy window under the reconstruction and trace axioms. -/
theorem finite_cutoff_of_multilinear (T : Hierarchy C) (R : T.Reconstructed)
    (tr : T.TraceTest) (waves : TwoPointMultilinear T) :
    ∃ c : ℝ, 0 < c ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < c} ≠ 0 := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hz : ∀ᶠ r : ℝ in 𝓝[>] 0,
      T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4, 0⟩) (Hierarchy.timePair r) = 0 :=
    hp.mono (fun r hr => zero_tag_of_multilinear T R waves hr)
  obtain ⟨v, hv⟩ := nonvacuum_of_zero_tag T R tr hz.frequently
  exact OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.finite_cutoff_of_positive_weight _ v
    (OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.positive_weight_of_nonvacuum _ R.wightman.w0 v hv)

/-- For a reconstructed hierarchy with multilinear two-point waves and the
positive trace amplitude, the target gap condition is equivalent to its
open-band lower bound alone. Both sides refer to the same spectral measure. -/
theorem gap_iff_empty_band (T : Hierarchy C) (R : T.Reconstructed) (tr : T.TraceTest)
    (waves : TwoPointMultilinear T) :
    PositiveFiniteMassGap T.theory ↔ ∃ m : ℝ, 0 < m ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  constructor
  · rintro ⟨m, _, hm, _, hband, _⟩
    exact ⟨m, hm, hband⟩
  · rintro ⟨m, hm, hband⟩
    obtain ⟨c, hc, hexc⟩ := finite_cutoff_of_multilinear T R tr waves
    exact ⟨m, c, hm, hc, hband, hexc⟩

/-- Apply the prior local reduction to the exact target using the zero-tag
test at the same selected phase. The two input estimates remain hypotheses. -/
theorem target_of_decay_and_zero_tag (decay : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H1)
    (zeroTag : ∀ (g : GaugeGroup), g.IsSimple → ∀ C : WilsonFamily g, WilsonRegularity C →
      ∀ order : ℕ → ℕ, StrictMono order → ∀ T : Hierarchy C,
      T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
      ∃ᶠ r : ℝ in 𝓝[>] 0,
        T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4, 0⟩) (Hierarchy.timePair r) = 0) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.main decay
  intro g hg C hC order ho T ht hF hS
  exact nonvacuum_of_zero_tag _ ht.reconstruction ht.nonfree
    (zeroTag g hg C hC order ho T ht hF hS)

end YangMillsNonvacuum
