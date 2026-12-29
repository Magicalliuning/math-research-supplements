import ManyPoints
open Set V13.Orbit
noncomputable section
namespace V13.Tube

variable {ι : Type} [Fintype ι] {v : ι → E} {X : Fin 3 → E}

/-- Each centered vertex is close to a sample point, and each sample
point is close to some point of the centered solid. The latter need
not be a vertex. Repetitions and overlapping balls are allowed. -/
def covered (v : ι → E) (X : Fin 3 → E) :=
  (∀ k, ∃ i, nearPoint sample X i (spoke v k)) ∧
  ∀ i, ∃ x ∈ hull v, nearPoint sample X i (x-centroid (hull v))

theorem blocker (h : Shape v) {r : ι} (m : monoAt (hull v) (v r))
    {x : E} (hx : x ∈ hull v) :
    x = v r ∨ ∃ j, v j ≠ x ∧ blocked (centroid (hull v)) x (v j) := by
  by_cases e : x = v r
  · exact .inl e
  right
  by_contra! z
  have touch' : touch (insert x (range v)) (centroid (hull v)) x := by
    refine ⟨mem_insert _ _,?_⟩
    rintro y (rfl|⟨j,rfl⟩) ne
    · contradiction
    exact lt_of_not_ge (z j ne)
  have eq : convexHull ℝ (insert x (range v)) = hull v := by
    apply le_antisymm
    · apply convexHull_min _ h.body.convex
      exact insert_subset hx (subset_convexHull ℝ _)
    exact convexHull_mono (subset_insert _ _)
  have inside := h.body.inside
  have q := (boundaryIff ((finite_range v).insert x) (eq.symm ▸ inside)).mpr touch'
  rw [eq] at q
  exact e ((m x).mp q)

theorem originTests (h : Shape v) {r : ι} (m : monoAt (hull v) (v r))
    (c : covered v X) :
    ∃ (root : Labels) (p : Labels → Labels), rooted root p ∧
      (∀ i, possible sample X root i i) ∧
      ∀ i, i ≠ root → possible sample X root i (p i) := by
  classical
  obtain ⟨P,W⟩ := works_of_mono h m
  choose f hf using c.1
  choose y mem close using c.2
  let o := centroid (hull v)
  let A (i) := insert (y i) (v '' {j | f j = i})
  have included (i) : A i ⊆ hull v :=
    insert_subset (mem i) ((image_subset_range _ _).trans (subset_convexHull ℝ _))
  have hit (j) : v j ∈ A (f j) := mem_insert_of_mem _ (mem_image_of_mem _ rfl)
  have finite (i) : (A i).Finite :=
    (((Set.toFinite _).image v).insert _)
  have near (i) (z) (hz : z ∈ A i) : nearPoint sample X i (z-o) := by
    rcases hz with e|⟨j,hj,rfl⟩
    · rw [e];exact close i
    change f j = i at hj
    rw [← hj];exact hf j
  have farthest (i) : ∃ a ∈ A i, ∀ z ∈ A i, ‖z-o‖^2 ≤ ‖a-o‖^2 := by
    let s := (finite i).toFinset
    have ms (x) : x ∈ s ↔ x ∈ A i := Set.Finite.mem_toFinset _
    obtain ⟨a,ha,top⟩ := Finset.exists_max_image s (fun x => ‖x-o‖^2)
      ⟨y i,(ms _).mpr (mem_insert _ _)⟩
    exact ⟨a,(ms _).mp ha,fun z hz => top _ ((ms _).mpr hz)⟩
  choose a ha top using farthest
  have upper (z : E) (hz : z ∈ hull v) : ‖z-o‖^2 ≤ ‖v r-o‖^2 := by
    rcases blocker h m hz with eq|⟨j,ne,b⟩
    · rw [eq]
    exact (rise ne b).le.trans (pow_le_pow_left₀ (norm_nonneg _) (rootTop h W j) 2)
  let R := f r
  let V (i) := ‖a i-o‖^2 + if i=R then 1 else 0
  have link (i) (n : i ≠ R) : ∃ j, V i < V j ∧ possible sample X R i j := by
    have q := near i _ (ha i)
    rcases blocker h m (included i (ha i)) with eq|⟨j,ne,b⟩
    · refine ⟨R,?_,?_⟩
      · have t := top R _ (hit r)
        unfold V;rw [if_neg n,if_pos rfl,eq];linarith
      rw [possible,if_neg n]
      rw [eq] at q
      exact ⟨_,_,q,hf r,by simp [spoke,o]⟩
    have up : ‖a i-o‖^2 < ‖a (f j)-o‖^2 := (rise ne b).trans_le (top _ _ (hit j))
    have diff : i ≠ f j := by intro e;rw [← e] at up;exact lt_irrefl _ up
    refine ⟨f j,?_,?_⟩
    · unfold V;rw [if_neg n];split <;> linarith
    rw [possible,if_neg diff]
    refine ⟨_,_,q,hf j,?_⟩
    change inner ℝ (a i-o) (a i-o-(v j-o)) ≤ 0
    rw [sub_sub_sub_cancel_right,show a i-v j = -(v j-a i) by abel,inner_neg_right]
    exact neg_nonpos.mpr b
  have all (i) : ∃ j, i ≠ R → V i < V j ∧ possible sample X R i j := by
    by_cases ne : i ≠ R
    · obtain ⟨j,t⟩ := link i ne;exact ⟨j,fun _ => t⟩
    exact ⟨i,fun e => False.elim (ne e)⟩
  choose p hp using all
  refine ⟨R,p,rootedByValue V (fun i n => (hp i n).1),fun i => ?_,fun i n => (hp i n).2⟩
  rw [possible,if_pos rfl]
  exact ⟨_,_,near i _ (ha i),hf r,le_of_sq_le_sq (upper _ (included i (ha i))) (norm_nonneg _)⟩

end V13.Tube
