import Reduction
import Mathlib.Analysis.Normed.Affine.Convex

/-!
If a point lies in the convex hull of an open set, one can choose an
affine basis in that set with the point strictly inside its simplex.
We first find a finite hull with an interior margin. Avoiding the finitely
many sub-hull boundaries and translating back preserves all vertices.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d : ℕ} {S : Set (V d)} {c : V d}

lemma finite_interior_hull (hc : c ∈ interior (convexHull ℝ S)) :
    ∃ B : Finset (V d), (B : Set (V d)) ⊆ S ∧ c ∈ interior (convexHull ℝ (B : Set (V d))) := by
  classical
  obtain ⟨P,hP,hS⟩ := (convex_singleton c).exists_subset_interior_convexHull_finset_of_isCompact
    isCompact_singleton (t := convexHull ℝ S) (by
      rw [nhdsSet_singleton]
      exact mem_interior_iff_mem_nhds.mp hc)
  have hm (p : P) : p.val ∈ convexHull ℝ S := hS (subset_convexHull ℝ _ p.property)
  let T (p : P) := (Caratheodory.minCardFinsetOfMemConvexHull (hm p) : Set (V d))
  have hf : (⋃ p, T p).Finite := finite_iUnion fun p => Finset.finite_toSet _
  obtain ⟨B,hB⟩ := hf.exists_finset_coe
  refine ⟨B,?_,?_⟩
  · rw [hB]
    exact iUnion_subset fun p => Caratheodory.minCardFinsetOfMemConvexHull_subseteq (hm p)
  have ht : (P : Set (V d)) ⊆ convexHull ℝ (B : Set (V d)) := by
    intro x hx
    let p : P := ⟨x,hx⟩
    rw [hB]
    exact convexHull_mono (subset_iUnion T p)
      (Caratheodory.mem_minCardFinsetOfMemConvexHull (hm p))
  exact interior_mono (convexHull_min ht (convex_convexHull ℝ _)) (hP (mem_singleton c))

lemma avoid_frontiers (B : Finset (V d)) :
    Dense {y : V d | ∀ T : Set (V d), T ⊆ B → y ∉ frontier (convexHull ℝ T)} := by
  let I := {T : Set (V d) // T ⊆ B}
  have : Finite I := B.finite_toSet.finite_subsets.to_subtype
  let F (t : I) := (frontier (convexHull ℝ t.val))ᶜ
  have he : ∀ t, Dense (F t) := by
    intro t
    have hcl := (B.finite_toSet.subset t.property).isClosed_convexHull ℝ
    unfold F
    rw [dense_iff_closure_eq,closure_compl,interior_frontier hcl,compl_empty]
  refine (dense_iInter_of_isOpen (f := F) (fun _ => isClosed_frontier.isOpen_compl) he).mono ?_
  exact fun _ hy t ht => mem_iInter.mp hy ⟨t,ht⟩

theorem open_simplex (hs : IsOpen S) (hc : c ∈ convexHull ℝ S) :
    ∃ A : Finset (V d), (A : Set (V d)) ⊆ S ∧
      c ∈ interior (convexHull ℝ (A : Set (V d))) ∧
      AffineIndependent ℝ ((↑) : A → V d) ∧ A.card = d+1 := by
  classical
  have hi : c ∈ interior (convexHull ℝ S) := by rwa [hs.convexHull.interior_eq]
  obtain ⟨B,hB,hcB⟩ := finite_interior_hull hi
  have hu : ∀ᶠ y in 𝓝 c, ∀ x ∈ (B : Set (V d)), c - y + x ∈ S := by
    apply (eventually_all_finite B.finite_toSet).mpr
    intro x hx
    exact (show ContinuousAt (fun y => c-y+x) c by fun_prop).preimage_mem_nhds
      (hs.mem_nhds (by simp [hB hx]))
  obtain ⟨y,hy,hcy,ht⟩ := (avoid_frontiers B).inter_nhds_nonempty
    (inter_mem (mem_interior_iff_mem_nhds.mp hcB) hu)
  let T := Caratheodory.minCardFinsetOfMemConvexHull hcy
  have hsT : (T : Set (V d)) ⊆ B := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hcy
  have hT : y ∈ convexHull ℝ (T : Set (V d)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull hcy
  have hiT : y ∈ interior (convexHull ℝ (T : Set (V d))) :=
    Classical.byContradiction fun h => hy _ hsT ⟨subset_closure hT,h⟩
  have hind : AffineIndependent ℝ ((↑) : T → V d) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hcy
  let e := AffineEquiv.constVAdd ℝ (V d) (c-y)
  let A := T.image e
  have hA : (A : Set (V d)) = e '' (T : Set (V d)) := Finset.coe_image
  have hAs : (A : Set (V d)) ⊆ S := by
    rw [hA]
    rintro _ ⟨x,hx,rfl⟩
    exact ht x (hsT hx)
  have hAc : c ∈ interior (convexHull ℝ (A : Set (V d))) := by
    rw [hA,show (e : V d → V d) = e.toAffineMap from rfl,← e.toAffineMap.image_convexHull]
    change c ∈ interior ((Homeomorph.addLeft (c-y)) '' convexHull ℝ (T : Set (V d)))
    rw [← Homeomorph.image_interior]
    exact ⟨y,hiT,sub_add_cancel c y⟩
  have hAi : AffineIndependent ℝ ((↑) : A → V d) := by
    have hi' := (hind.map' e.toAffineMap e.injective).range
    have heq : range (e.toAffineMap ∘ ((↑) : T → V d)) = (A : Set (V d)) := by
      rw [range_comp, Subtype.range_coe, hA]
      rfl
    exact Eq.mp (congrArg (fun s : Set (V d) => AffineIndependent ℝ ((↑) : s → V d)) heq)
      hi'
  have htop : affineSpan ℝ (A : Set (V d)) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨c,hAc⟩
  have iff' := hAi.affineSpan_eq_top_iff_card_eq_finrank_add_one
  rw [Subtype.range_coe,Fintype.card_coe,finrank_euclideanSpace_fin] at iff'
  exact ⟨A,hAs,hAc,hAi,iff'.mp htop⟩

end Wang
