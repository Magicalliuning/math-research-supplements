import YangMillsReplica

namespace YangMillsReplica
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped BigOperators Topology Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup}

private theorem compact_image (g : GaugeGroup) : CompactSpace g.image := by
  let I := Fin (g.n+1)
  let B : Set (I → I → ℂ) := univ.pi fun _ => univ.pi fun _ => Metric.closedBall (0:ℂ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hU : IsCompact (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) := by
    have hclosed : IsClosed (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) :=
      isClosed_unitary (R := Matrix I I ℂ)
    apply hB.of_isClosed_subset hclosed
    intro A hA i _ j _
    let M : Matrix I I ℂ := A
    have hu : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hA
    have row : ∑ k, Complex.normSq (M i k) = 1 := by
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.re_sum] using
        congrArg (fun M : Matrix I I ℂ => (M i i).re) hu
    have h := Finset.single_le_sum (f := fun k => Complex.normSq (M i k))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    rw [row, Complex.normSq_eq_norm_sq] at h
    change dist (M i j) 0 ≤ 1
    rw [dist_zero_right]
    nlinarith [norm_nonneg (M i j)]
  let : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.mp hU
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

theorem finite_continuous_integrable {l : ℕ+} (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {F : Configuration g l → ℂ} (hF : Continuous F) : Integrable F (wilsonLaw g l β C.haar) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure (wilsonLaw g l β C.haar) := law_probability C hβ
  exact hF.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- Every tag word of the same reconstruction has a Wilson representative.
Its raw field product is integrable at every finite nonnegative coupling. -/
theorem integrable_tag_lift {C : WilsonFamily g} (R : WilsonRegularity C)
    (T : Hierarchy C) (hT : T.Reconstructed) {n : ℕ} (a : Fin n → T.Tag) :
    ∃ v : Fin n → C.Token, T.project ∘ v = a ∧ ∀ N p (x : Fin n → Site (C.period p * C.denominator N))
      (β : ℝ), 0 ≤ β → Integrable (fun U => ∏ j, C.insertion N p (v j) (x j) U)
        (wilsonLaw g (C.period p * C.denominator N) β C.haar) := by
  classical
  choose v hv using fun j => hT.represents (a j)
  refine ⟨v, funext hv, ?_⟩
  intro N p x β hβ
  apply finite_continuous_integrable C hβ
  exact continuous_finsetProd _ (fun j _ => R.continuous N p (v j) (x j))

theorem connected_continuous {l : ℕ+} (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (ms : List (Mask l)) (hs : ms.Pairwise Separate) (F G : Configuration g l → ℂ)
    (hf : ∀ m ∈ ms, Supported F m true) (hg : ∀ m ∈ ms, Supported G m false)
    (hF : Continuous F) (hG : Continuous G) :
    2 * ((∫ U, F U * G U ∂wilsonLaw g l β C.haar) -
      (∫ U, F U ∂wilsonLaw g l β C.haar) * ∫ U, G U ∂wilsonLaw g l β C.haar) =
      ∫ P, differences F G P * factors β ms P ∂law₂ C l β :=
  connected_replica C hβ ms hs F G hf hg (finite_continuous_integrable C hβ hF)
    (finite_continuous_integrable C hβ hG) (finite_continuous_integrable C hβ (hF.mul hG))

end
end YangMillsReplica
