import Packing

/-!
The cylinder step is the all-dimensions argument from CriticalLift.lean.
Here its marginal follows from the general product and transport lemmas.
-/
noncomputable section
open MeasureTheory Set Filter
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

def WangProblem : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), 2 ≤ d → IsConvexBody K →
      d + 1 ≤ n → CompletelyMixable n (uniformOn K)

lemma project_mix {d e n : ℕ} {ν : Measure (V e)}
    (h : CompletelyMixable n ν) (L : V e →L[ℝ] V d) :
    CompletelyMixable n (ν.map L) := by
  obtain ⟨π,hπ,hm,s,hs⟩ := h
  have hj : Joint {x : Fin n → V e | ∑ i, x i = s} (fun _ => ν) := ⟨π,hπ,hs,hm⟩
  have he : MeasurableSet {x : Fin n → V d | ∑ i, x i = L s} :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).measurableSet
  have hi (x : Fin n → V e) (hx : ∑ i, x i = s) : ∑ i, L (x i) = L s := by
    rw [← map_sum,hx]
  obtain ⟨σ,hσ,hz,hσm⟩ := hj.push (fun _ => L) (fun _ => L.continuous.measurable) he hi
  exact ⟨σ,hσ,hσm,L s,hz⟩

theorem from_critical {d k : ℕ} {K : Set (V d)} (hk : IsConvexBody K)
    (h : ∀ C : Set (V (d+k)), IsConvexBody C →
      CompletelyMixable (d+k+1) (uniformOn C)) :
    CompletelyMixable (d+k+1) (uniformOn K) := by
  let B : Set (V k) := Metric.closedBall 0 1
  have hb : Body B :=
    ⟨isCompact_closedBall _ _,convex_closedBall _ _,
      0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩
  let e : (V d × V k) ≃L[ℝ] V (d+k) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin])
  let L := (ContinuousLinearMap.fst ℝ (V d) (V k)).comp e.symm.toContinuousLinearMap
  have hp := Body.prod (show Body K from hk) hb
  have hm := project_mix (h _ (hp.image e)) L
  change CompletelyMixable (d+k+1) ((uniform volume (e '' (K ×ˢ B))).map L) at hm
  have he : L ∘ e = Prod.fst := by
    funext p
    change (e.symm (e p)).1 = _
    rw [e.symm_apply_apply]
  have hu := hb.prob volume
  rw [← uniform_image hp (volume.prod volume) volume e,
    Measure.map_map L.continuous.measurable e.continuous.measurable,he,
    ← uniform_prod hk hb,Measure.map_fst_prod,measure_univ,one_smul] at hm
  exact hm

/-- Only the case with d-1 free prefix entries is required in each
dimension. It is enough to construct the relaxed laws of Residual. -/
theorem reduction :
    WangProblem ↔
      ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → Residual (d-1) K := by
  constructor
  · intro h d K hd hk
    apply (residual_iff hk).mpr
    rw [show d-1+2 = d+1 by omega]
    exact h d K _ hd hk le_rfl
  · intro h d K n hd hk hn
    let k := n - (d+1)
    have he : n = d+k+1 := by unfold k; omega
    rw [he]
    apply from_critical hk
    intro C hc
    have hh := (residual_iff hc).mp (h (d+k) C (by omega) hc)
    rwa [show d+k-1+2 = d+k+1 by omega] at hh

/-- Conditional split at any threshold, without importing a high-dimensional theorem. -/
theorem split_at (D : ℕ)
    (hhigh : ∀ d ≥ D, ∀ K : Set (V d), IsConvexBody K →
      CompletelyMixable (d+1) (uniformOn K)) :
    WangProblem ↔
      ∀ d : ℕ, 2 ≤ d → d < D → ∀ K : Set (V d), IsConvexBody K → Residual (d-1) K := by
  rw [reduction]
  constructor
  · exact fun h d hd _ K hk => h d K hd hk
  intro h d K hd hk
  rcases lt_or_ge d D with hlt|hge
  · exact h d hd hlt K hk
  apply (residual_iff hk).mpr
  rw [show d-1+2 = d+1 by omega]
  exact hhigh d hge K hk

end Wang
