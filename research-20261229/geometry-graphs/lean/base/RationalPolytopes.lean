import IncreasingLimit

/-!
A reduction to finite rational input. We never assume a reflecting symmetry or
a smooth boundary. The increasing hulls need not be full dimensional initially.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set Filter Topology
open scoped ENNReal

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def ratPoint {d : ℕ} (u : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (u i : ℝ))

noncomputable def ratHull {d : ℕ} (S : Set (Fin d → ℚ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (ratPoint '' S)

theorem ratPoint_dense (d : ℕ) : DenseRange (ratPoint (d := d)) := by
  let r : (Fin d → ℚ) → (Fin d → ℝ) := fun q i => (q i : ℝ)
  have hr : DenseRange r := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    have h (i : Fin d) : ∃ q : ℚ, dist (x i) (q : ℝ) < ε :=
      Metric.denseRange_iff.mp Rat.denseRange_cast (x i) ε hε
    choose q hq using h
    exact ⟨q,(dist_pi_lt_iff hε).2 hq⟩
  exact (WithLp.toLp_surjective (V := Fin d → ℝ) 2).denseRange.comp hr
    (PiLp.continuous_toLp 2 (fun _ => ℝ))

private theorem ae_eq_of_inner_dense {d : ℕ} {K U : Set (V d)} (hK : Convex ℝ K)
    (hU : Convex ℝ U) (hus : U ⊆ K) (hcl : interior K ⊆ closure U) :
    U =ᵐ[volume] K := by
  have h₁ : ∀ᵐ x ∂volume, x ∉ frontier K := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hK.addHaar_frontier volume
  have h₂ : ∀ᵐ x ∂volume, x ∉ frontier U := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hU.addHaar_frontier volume
  filter_upwards [h₁,h₂] with x hx hu
  apply propext
  refine ⟨fun h => hus h,fun h => ?_⟩
  have hi : x ∈ interior K := by
    by_contra hn
    exact hx ⟨subset_closure h,hn⟩
  by_contra hn
  exact hu ⟨hcl hi,fun hu' => hn (interior_subset hu')⟩

theorem ratHull_exhaustion {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K) :
    ∃ S : ℕ → Set (Fin d → ℚ), (∀ j, (S j).Finite) ∧
      (∀ j, IsCompact (ratHull (S j))) ∧ Monotone (fun j => ratHull (S j)) ∧
      (∀ j, ratHull (S j) ⊆ K) ∧ (⋃ j, ratHull (S j)) =ᵐ[volume] K ∧
      ∀ᶠ j in atTop, IsConvexBody (ratHull (S j)) := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat (Fin d → ℚ)
  let S (j : ℕ) := (g '' (↑(Finset.range j) : Set ℕ)) ∩ (ratPoint ⁻¹' K)
  let P (j : ℕ) := ratHull (S j)
  have hS (j : ℕ) : (S j).Finite :=
    ((Finset.finite_toSet (Finset.range j)).image g).inter_of_left _
  have hc (j : ℕ) : IsCompact (P j) := ((hS j).image ratPoint).isCompact_convexHull ℝ
  have hcv (j : ℕ) : Convex ℝ (P j) := convex_convexHull ℝ _
  have hm : Monotone P := by
    intro j k hj
    apply convexHull_mono
    apply image_mono
    rintro q ⟨⟨i,hi,rfl⟩,hx⟩
    exact ⟨⟨i,Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hj),rfl⟩,hx⟩
  have hs (j : ℕ) : P j ⊆ K := by
    apply convexHull_min _ hK.2.1
    rintro _ ⟨q,hq,rfl⟩
    exact hq.2
  have hi : interior K ⊆ closure (⋃ j, P j) := by
    intro x hx
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨q,hq,hmq⟩ := (ratPoint_dense d).exists_mem_open (ho.inter isOpen_interior)
      ⟨x,hxo,hx⟩
    obtain ⟨i,hi⟩ := hg q
    refine ⟨ratPoint q,hq,mem_iUnion.mpr ⟨i+1,?_⟩⟩
    apply subset_convexHull ℝ
    exact ⟨q,⟨⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),hi⟩,(show ratPoint q ∈ K from interior_subset hmq)⟩,rfl⟩
  have he : (⋃ j, P j) =ᵐ[volume] K :=
    ae_eq_of_inner_dense hK.2.1 (hm.directed_le.convex_iUnion (fun i => hcv i))
      (iUnion_subset hs) hi
  have hn : ∃ j, (interior (P j)).Nonempty := by
    by_contra hz
    rw [not_exists] at hz
    have hnz (j : ℕ) : volume (P j) = 0 := by
      apply measure_mono_null _ ((hcv j).addHaar_frontier volume)
      exact fun x hx => ⟨subset_closure hx,fun ht => hz j ⟨x,ht⟩⟩
    have hk : 0 < volume K :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2) (measure_mono interior_subset)
    exact hk.ne' ((measure_congr he).symm.trans (measure_iUnion_null hnz))
  obtain ⟨j,hj⟩ := hn
  refine ⟨S,hS,hc,hm,hs,he,?_⟩
  filter_upwards [eventually_ge_atTop j] with i hi
  exact ⟨hc i,hcv i,hj.mono (interior_mono (hm hi))⟩

theorem mix_of_rational_polytopes {d n : ℕ} (hn : 0 < n) {K : Set (V d)} (hK : IsConvexBody K)
    (hr : ∀ S : Set (Fin d → ℚ), S.Finite → ratHull S ⊆ K → IsConvexBody (ratHull S) →
      CompletelyMixable n (uniformOn (ratHull S))) :
    CompletelyMixable n (uniformOn K) := by
  obtain ⟨S,hS,hc,hm,hs,he,hb⟩ := ratHull_exhaustion hK
  exact mix_of_exhaustion hn hK hc hm hs he (hb.mono fun j h => ⟨h,hr _ (hS j) (hs j) h⟩)

theorem rat_critical_iff_all :
    (∀ (d : ℕ) (S : Set (Fin d → ℚ)), 2 ≤ d → S.Finite → IsConvexBody (ratHull S) →
      CompletelyMixable (d+1) (uniformOn (ratHull S))) ↔
    (∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), 2 ≤ d → IsConvexBody K →
      d+1 ≤ n → CompletelyMixable n (uniformOn K)) := by
  rw [← critical_iff_all]
  constructor
  · intro h d K hd hK
    exact mix_of_rational_polytopes (Nat.succ_pos d) hK (fun S hS _ hb => h d S hd hS hb)
  · exact fun h d S hd _ hb => h d _ hd hb

#print axioms ratHull_exhaustion
#print axioms rat_critical_iff_all

end OMA.S_finance_convex_body_complete_mixability
