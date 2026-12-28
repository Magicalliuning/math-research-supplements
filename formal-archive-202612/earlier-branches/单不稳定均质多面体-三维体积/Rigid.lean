import Converse

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

variable (T : E ≃ᵃⁱ[ℝ] E) (K : Set E)

theorem moved (x : E) : T x=T.linearIsometryEquiv x + T 0 := by
  simpa using T.map_vadd (0:E) x

theorem motion : MeasurePreserving T volume volume := by
  have h := (measurePreserving_add_right volume (T 0)).comp T.linearIsometryEquiv.measurePreserving
  have e : (T : E → E)=(fun y => y+T 0) ∘ T.linearIsometryEquiv := funext (moved T)
  rw [e];exact h

theorem rigidHull : T '' convexHull ℝ K = convexHull ℝ (T '' K) :=
  T.toAffineEquiv.toAffineMap.image_convexHull _

theorem rigidMass : volume.real (T '' K) = volume.real K := by
  have e := (motion T).setIntegral_image_emb T.toHomeomorph.measurableEmbedding
    (fun _ => (1:ℝ)) K
  simpa [setIntegral_const] using e

theorem rigidCentre (compact : IsCompact K) (pos : 0<volume.real K) :
    centre3 (T '' K) = T (centre3 K) := by
  let L := T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have a : IntegrableOn (fun x => L x) K :=
    ContinuousOn.integrableOn_compact compact L.continuous.continuousOn
  have b : IntegrableOn (fun _ : E => T 0) K :=
    ContinuousOn.integrableOn_compact compact continuous_const.continuousOn
  have c : IntegrableOn (fun x : E => x) K :=
    ContinuousOn.integrableOn_compact compact continuous_id.continuousOn
  have e : (∫ x in T '' K, x) = (∫ x in K, L x + T 0) := by
    refine ((motion T).setIntegral_image_emb T.toHomeomorph.measurableEmbedding
      (fun x => x) K).trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall (moved T))
  have d : (∫ x in K, L x)=L (∫ x in K, x) := L.integral_comp_comm c
  rw [centre3,rigidMass,e,integral_add a b,d,setIntegral_const,smul_add,
    inv_smul_smul₀ pos.ne',← map_smul,moved T (centre3 K)]
  rfl

theorem rigidTouch {g x : E} (h : touch K g x) : touch (T '' K) (T g) (T x) := by
  refine ⟨Set.mem_image_of_mem _ h.1,?_⟩
  rintro _ ⟨y,hy,rfl⟩ ne
  have d (p q : E) : T p-T q=T.linearIsometryEquiv (p-q) :=
    (T.map_vsub p q).symm
  rw [d,d,T.linearIsometryEquiv.inner_map_map]
  exact h.2 y hy (fun e => ne (congrArg T e))

def mono (K : Set E) := ∃! x, unstable K (centre3 K) x

/-- Only the sufficient direction of the strict support test is needed
here. There is no premise about the centre being an interior point. -/
theorem monoPull {S : Set E} (fin : S.Finite)
    (pos : 0<volume.real (convexHull ℝ S))
    (one : mono (T '' convexHull ℝ S)) : single (convexHull ℝ S) := by
  have step (x : E) (h : touch (convexHull ℝ S) (centre3 (convexHull ℝ S)) x) :
      unstable (T '' convexHull ℝ S) (centre3 (T '' convexHull ℝ S)) (T x) := by
    have e := rigidTouch T _ h
    rw [← rigidCentre T _ (fin.isCompact_convexHull ℝ) pos,rigidHull] at e
    rw [rigidHull]
    exact strictMaximum (fin.image T) e
  intro x y hx hy
  exact T.injective (ExistsUnique.unique one (step _ hx) (step _ hy))

end
end Ambient
