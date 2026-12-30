import RobustRows

/-!
At each fixed conditioning parameter a finite cover by open coordinate
boxes with six-row certificates is necessary and sufficient. All variable
lists have the original volume centroid, including on changes of face type.
-/
open Set V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion

variable {ι : Type} [Fintype ι] {r : ι} {p : ι → ι} {k : ℕ}

theorem compactBox (r : ι) : IsCompact {v : ι → E | box v r} := by
  have cl : IsClosed {v : ι → E | box v r} := by
    simp only [box,Set.mem_range,ofPred_and,ofPred_forall,ofPred_exists]
    refine IsClosed.inter (isClosed_eq (continuous_apply r) continuous_const)
      (IsClosed.inter (isClosed_iInter fun j => isClosed_iUnion_of_finite fun i =>
        isClosed_eq (continuous_apply i) continuous_const)
        (isClosed_iInter fun i => isClosed_iInter fun j => ?_))
    exact isClosed_le (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : ι → E) 2).of_isClosed_subset cl
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  exact le_of_sq_le_sq ((squared (hv.2.2 i)).trans (by norm_num)) (by norm_num)

def vicinity (v : ι → E) (δ : ℝ) : Set (ι → E) :=
  {w | ∀ i j, |v i j-w i j| < δ}

theorem vicinityOpen (v : ι → E) (δ : ℝ) : IsOpen (vicinity v δ) := by
  simp only [vicinity,ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) continuous_const

def cover (r : ι) (p : ι → ι) (k : ℕ) :=
  ∃ S : Finset ((ι → E) × ℝ),
    (∀ b ∈ S, box b.1 r ∧ 0 < b.2 ∧ checkAt b.1 r p k b.2) ∧
    ∀ w, box w r → ∃ b ∈ S, w ∈ vicinity b.1 b.2

theorem cover_iff : cover r p k ↔ ∀ v, box v r → ¬conditioned v r p k := by
  classical
  constructor
  · rintro ⟨S,checks,sub⟩ v bv
    obtain ⟨b,hb,near⟩ := sub v bv
    obtain ⟨src,_,cert⟩ := checks b hb
    exact excludesNear src bv (fun i j => (near i j).le) cert
  intro bad
  let T := {b : (ι → E) × ℝ // box b.1 r ∧ 0 < b.2 ∧ checkAt b.1 r p k b.2}
  let U := fun b : T => vicinity b.val.1 b.val.2
  have all : {v : ι → E | box v r} ⊆ ⋃ b, U b := by
    intro v bv
    obtain ⟨d,dp,cert⟩ := (localCheck bv).mp (bad v bv)
    exact mem_iUnion.mpr ⟨⟨(v,d),bv,dp,cert⟩,fun i j => by simpa using dp⟩
  obtain ⟨S,sub⟩ := (compactBox r).elim_finite_subcover U (fun _ => vicinityOpen _ _) all
  refine ⟨S.image Subtype.val,?_,fun w bw => ?_⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact i.property
  obtain ⟨i,h⟩ := mem_iUnion.mp (sub bw)
  obtain ⟨hi,e⟩ := mem_iUnion.mp h
  exact ⟨i.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,e⟩

theorem allCovers_iff :
    (∀ k, cover r p k) ↔ ∀ v, box v r → excludes v r p := by
  constructor
  · intro cov v bv
    by_contra no
    obtain ⟨N,h⟩ := allLarge.mp no
    exact cover_iff.mp (cov N) v bv (h N le_rfl)
  intro h k
  exact cover_iff.mpr fun v bv test => conditionedAllowed test (h v bv)

def certificate (n : ℕ) :=
  ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p → ∀ k : ℕ, cover r p k

theorem lower (n : ℕ) : n < minimum ↔ certificate n := by
  rw [through]
  exact ⟨fun h r p t => allCovers_iff.mpr (h r p t),
    fun h r p t => allCovers_iff.mp (h r p t)⟩

theorem fourteen_iff : minimum = 14 ↔ certificate 13 := by
  rw [← lower]
  have h := interval.2
  omega

theorem thirteen_iff : minimum = 13 ↔ certificate 12 ∧ ¬certificate 13 := by
  rw [← lower,← lower]
  omega

theorem failedCover (tree : rooted r p) (bad : ¬cover r p k) :
    ∃ m ≤ Fintype.card ι, attainable m := by
  rw [cover_iff] at bad
  push Not at bad
  obtain ⟨v,bv,yes⟩ := bad
  exact recover bv tree (conditionedAllowed yes)

theorem pathFailure (j : Fin 7) (bad : ¬cover (pathRoot j) (toward j) k) : minimum ≤ 13 := by
  have t : rooted (pathRoot j) (toward j) :=
    ⟨depth j,fun i ne => by rw [closer j i ne];omega⟩
  exact le_of_not_gt fun h => bad ((lower 13).mp h _ _ t k)

end V13.Orbit.Motion
#check V13.Orbit.Motion.lower
#check V13.Orbit.Motion.failedCover
#print axioms V13.Orbit.Motion.compactBox
#print axioms V13.Orbit.Motion.cover_iff
#print axioms V13.Orbit.Motion.allCovers_iff
#print axioms V13.Orbit.Motion.lower
#print axioms V13.Orbit.Motion.thirteen_iff
#print axioms V13.Orbit.Motion.fourteen_iff
#print axioms V13.Orbit.Motion.failedCover
#print axioms V13.Orbit.Motion.pathFailure
