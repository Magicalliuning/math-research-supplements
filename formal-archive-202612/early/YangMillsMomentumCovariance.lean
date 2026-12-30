import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

namespace YangMillsMomentumCovariance
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

theorem commute (A : PoincareAction H L) (g : A.Symmetry) (y : Spacetime) :
    g * A.pureTranslation y = A.pureTranslation ((A.coordinates g).1.val.val y) * g := by
  apply A.coordinates.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [(A.productCoordinates ..).1,(A.productCoordinates ..).1,
      (A.translationCoordinates _).1,(A.translationCoordinates _).1,mul_one,one_mul]
  · rw [(A.productCoordinates ..).2,(A.productCoordinates ..).2,
      (A.translationCoordinates _).2,(A.translationCoordinates _).1,(A.translationCoordinates _).2]
    exact add_comm _ _

/-- Transport of the actual finite diagonal measures under the Hilbert action.
Fourier coordinates in the problem use the Euclidean inner product. -/
theorem diagonal_map (T : WightmanTheory H L) (w : T.W0) (g : T.poincare.Symmetry)
    (v : H.carrier) :
    T.energyMomentum.diagonal (T.poincare.onStates g v) =
      (T.energyMomentum.diagonal v).map ((T.poincare.coordinates g).1.val.inv.adjoint) := by
  let B := (T.poincare.coordinates g).1.val
  have back (x : Spacetime) : B.val (B.inv x) = x :=
    DFunLike.congr_fun B.val_inv x
  have intertwine (x : Spacetime) :
      T.translations.operator x (T.poincare.onStates g v) =
        T.poincare.onStates g (T.translations.operator (B.inv x) v) := by
    have h := congrArg (fun s => T.poincare.onStates s v) (commute T.poincare g (B.inv x))
    change _ = T.poincare.onStates (T.poincare.pureTranslation (B.val (B.inv x)) * g) v at h
    rw [back,T.poincare.composition,T.poincare.composition,T.translationCompatibility,T.translationCompatibility] at h
    exact h.symm
  let U : H.carrier →ₗᵢ[ℂ] H.carrier := ⟨(T.poincare.onStates g).toLinearMap,T.poincare.unitary g⟩
  apply Measure.ext_of_charFun
  funext x
  rw [w.spectralRepresentation,intertwine]
  change inner ℂ (U v) (U _) = _
  rw [U.inner_map_map,← w.spectralRepresentation]
  change charFun (T.energyMomentum.diagonal v) (B.inv x) =
    charFun ((T.energyMomentum.diagonal v).map B.inv.adjoint) x
  rw [charFun_apply,charFun_apply,integral_map B.inv.adjoint.continuous.aemeasurable]
  · simp only [ContinuousLinearMap.adjoint_inner_left]
  · fun_prop

/-- Union of the scalar supports. Its closure is the joint spectral support;
the union itself suffices for the open-set tests below. -/
def visible (E : EnergyMomentumMeasure H) : Set Spacetime := ⋃ v, (E.diagonal v).support

theorem zero_iff_null (E : EnergyMomentumMeasure H) {s : Set Spacetime} (hs : MeasurableSet s) :
    E.projection s = 0 ↔ ∀ v, E.diagonal v s = 0 := by
  constructor
  · intro h v
    have hv := E.diagonalIdentity hs v
    rw [h] at hv
    have hz : (E.diagonal v).real s = 0 := by exact_mod_cast (by simpa using hv : ((E.diagonal v).real s:ℂ) = 0)
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  · intro h
    ext1 v
    have proj := E.intersection hs hs
    rw [Set.inter_self] at proj
    have hi : E.projection s (E.projection s v) = E.projection s v := DFunLike.congr_fun proj v
    have hh := (E.projection s).adjoint_inner_left (E.projection s v) v
    rw [E.selfAdjoint hs,hi,← E.diagonalIdentity hs] at hh
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (by simpa [Measure.real,h v] using hh)

theorem open_zero (E : EnergyMomentumMeasure H) {s : Set Spacetime} (hs : IsOpen s) :
    E.projection s = 0 ↔ ∀ p ∈ visible E, p ∉ s := by
  rw [zero_iff_null E hs.measurableSet]
  constructor
  · intro h p hp hs'
    obtain ⟨v,hv⟩ := mem_iUnion.mp hp
    exact (ne_of_gt ((Measure.mem_support_iff_forall _).mp hv s (hs.mem_nhds hs'))) (h v)
  · intro h v
    by_contra! hn
    obtain ⟨p,hp,hv⟩ := Measure.nonempty_inter_support_of_pos (μ := E.diagonal v) (pos_iff_ne_zero.mpr hn)
    exact h p (mem_iUnion.mpr ⟨v,hv⟩) hp

theorem push_visible (T : WightmanTheory H L) (w : T.W0) (g : T.poincare.Symmetry)
    {p : Spacetime} (hp : p ∈ visible T.energyMomentum) :
    (T.poincare.coordinates g).1.val.inv.adjoint p ∈ visible T.energyMomentum := by
  obtain ⟨v,hv⟩ := mem_iUnion.mp hp
  apply mem_iUnion.mpr
  refine ⟨T.poincare.onStates g v,?_⟩
  rw [diagonal_map T w g v]
  apply (Measure.mem_support_iff_forall _).mpr
  intro s hs
  obtain ⟨o,hos,ho,hpo⟩ := mem_nhds_iff.mp hs
  apply lt_of_lt_of_le _ (measure_mono hos)
  rw [Measure.map_apply (ContinuousLinearMap.measurable _) ho.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp hv _ ((ho.preimage (ContinuousLinearMap.continuous _)).mem_nhds hpo)

end
end YangMillsMomentumCovariance
