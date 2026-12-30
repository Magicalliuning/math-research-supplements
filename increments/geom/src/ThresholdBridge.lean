import PointwiseEndpoint

/-! The high-dimensional input and the finite-plane tests isolate
disjoint dimension ranges. All conclusions here are equivalences,
without assuming a published analytic estimate. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Pointwise

lemma pointwise_checks (d n : ℕ) (hn : 0 < n) :
    AllPointwise d n ↔ Width.FiniteCheck d n := by
  rw [endpoint_iff,Width.finite_check_iff d n hn]
  exact ⟨fun h K hk => (exact_iff K hk n).mpr (h K hk),
    fun h K hk => (exact_iff K hk n).mp (h K hk)⟩

theorem dimension_split (D : ℕ) (hD : 2 ≤ D) :
    WangProblem ↔ (∀ d ≥ D, AllPointwise d (d+1)) ∧
      ∀ d, 2 ≤ d → d < D → Width.FiniteCheck d (d+1) := by
  rw [Width.finite_reduction]
  constructor
  · intro h
    exact ⟨fun d hd => (pointwise_checks _ _ (by omega)).mpr (h d (hD.trans hd)),
      fun d hd _ => h d hd⟩
  · rintro ⟨h,k⟩ d hd
    rcases lt_or_ge d D with hlt|hle
    · exact k d hd hlt
    exact (pointwise_checks _ _ (by omega)).mp (h d hle)

theorem endpoint_lift {D d n : ℕ} (hD : ∀ m ≥ D, AllPointwise m (m+1))
    (hn : max (d+1) (D+1) ≤ n) : AllPointwise d n := by
  rw [endpoint_iff]
  intro K hk
  let k := n-(d+1)
  have he : n = d+k+1 := by unfold k; omega
  rw [he]
  exact from_critical hk ((endpoint_iff _ _).mp (hD (d+k) (by omega)))

theorem critical_9000_iff :
    (∀ d ≥ 9000, AllPointwise d (d+1)) ↔
      ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), 9000 ≤ d → IsConvexBody K →
        CompletelyMixable (d+1) (uniformOn K) := threshold_iff _

theorem residual_9000 (high : ∀ d ≥ 9000, AllPointwise d (d+1)) :
    WangProblem ↔ ∀ d, 2 ≤ d → d < 9000 → Width.FiniteCheck d (d+1) := by
  rw [dimension_split 9000 (by decide),and_iff_right high]

end Wang.Pointwise
