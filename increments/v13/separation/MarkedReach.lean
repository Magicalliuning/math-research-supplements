import FanCover
import GreedyHull
import CompactWalk
import PositiveRise

/-! Reachable regions with a common starting vertex and a small number
of additional marked labels. Each extra mark has a genuine descendant
string of k steps and is reachable from the root within n-1-k steps. -/
open V13.Orbit V13.Separation Set
noncomputable section
namespace V13.FanCover
variable {ι : Type} {X : ι → E} {r i j : ι} {p : ι → ι} {k : ℕ}

def walk (X : ι → E) (i j : ι) (k : ℕ) := Walk (hull X) 0 k (X i) (X j)

theorem self (X : ι → E) (i : ι) (k : ℕ) : walk X i i k :=
  (Walk.nil (g:=0) (show X i ∈ hull X from subset_convexHull ℝ _ (mem_range_self i))).pad
    (Nat.zero_le k)

theorem oneMore (ok : V13.Separation.allowed X r p) (n : i ≠ r) (h : walk X j (p i) k) :
    walk X j i (k+1) := by
  apply Shell.append h (subset_convexHull ℝ _ (mem_range_self i))
  rw [sub_zero,sub_zero,canStep,real_inner_comm]
  exact ok _ n

theorem rootPath (ok : V13.Separation.allowed X r p) {rank : ι → ℕ}
    (dec : ∀ j, j ≠ r → rank (p j) < rank j) {m : ℕ} (le : rank i ≤ m) :
    walk X r i m := by
  induction m generalizing i with
  | zero =>
    by_cases e : i=r
    · subst i;exact self _ _ _
    exact False.elim ((Nat.not_lt_zero _) ((dec i e).trans_le le))
  | succ m ih =>
    by_cases e : i=r
    · subst i;exact self _ _ _
    exact oneMore ok e (ih (Nat.le_of_lt_succ ((dec i e).trans_le le)))

variable [DecidableEq ι]

theorem fromSegment (ok : V13.Separation.allowed X r p) (hj : j ∈ segment p k i) :
    walk X r i k ∨ walk X j i k := by
  obtain ⟨d,dk,rfl⟩ := mem.mp hj
  have go (a : ι) (m : ℕ) : walk X r a m ∨ walk X (p^[m] a) a m := by
    induction m generalizing a with
    | zero => exact Or.inr (self _ _ _)
    | succ m ih =>
      by_cases e : a=r
      · subst a;exact Or.inl (self _ _ _)
      rw [Function.iterate_succ_apply]
      exact (ih (p a)).imp (oneMore ok e) (oneMore ok e)
  rcases go i d with a|a
  · exact Or.inl (Walk.pad a dk)
  exact Or.inr (Walk.pad a dk)

theorem markRank {rank : ι → ℕ} (dec : ∀ j, j ≠ r → rank (p j) < rank j)
    (far : r ∉ segment p k i) : rank (p^[k] i)+k ≤ rank i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have earlier : r ∉ segment p k i := by
      intro h
      obtain ⟨m,le,e⟩ := mem.mp h
      exact far (mem.mpr ⟨m,by omega,e⟩)
    have d := drops dec far (a:=k) (b:=k+1) (by omega) le_rfl
    have := ih earlier
    omega

variable [Fintype ι]

theorem reachCover (tree : rooted r p) (ok : V13.Separation.allowed X r p) (k : ℕ) :
    ∃ T : Finset ι, T.card*(k+1) < Fintype.card ι ∧
      (∀ j ∈ T, r ∉ segment p k j) ∧
      (T:Set ι).PairwiseDisjoint (segment p k) ∧
      (∀ j ∈ T, walk X r (p^[k] j) (Fintype.card ι-1-k)) ∧
      ∀ i, walk X r i k ∨ ∃ j ∈ T, walk X (p^[k] j) i k := by
  obtain ⟨T,sz,far,dis,cov⟩ := marked tree k
  obtain ⟨rank,dec,le⟩ := heightBound tree
  refine ⟨T,sz,far,dis,fun j h => ?_,fun i => ?_⟩
  · apply rootPath ok dec
    have e := (markRank dec (far _ h)).trans (le j)
    omega
  rcases cov i with h|⟨j,hj,z⟩
  · exact Or.inl ((fromSegment ok h).elim id id)
  exact (fromSegment ok z).imp_right (fun w => ⟨j,hj,w⟩)

theorem twoRegions (tree : rooted r p) (ok : V13.Separation.allowed X r p) (h : Fintype.card ι ≤ 8) :
    ∃ b, walk X r b 4 ∧ ∀ i, walk X r i 3 ∨ walk X b i 3 := by
  obtain ⟨T,sz,_,_,near,cov⟩ := reachCover tree ok 3
  rcases T.eq_empty_or_nonempty with e|⟨j,hj⟩
  · refine ⟨r,self _ _ _,fun i => Or.inl ?_⟩
    rcases cov i with w|⟨a,ha,_⟩
    · exact w
    simp [e] at ha
  refine ⟨p^[3] j,Walk.pad (near j hj) (by omega),fun i => ?_⟩
  rcases cov i with w|⟨a,ha,w⟩
  · exact Or.inl w
  have eq := Finset.card_le_one.mp (show T.card ≤ 1 by omega) a ha j hj
  exact Or.inr (eq ▸ w)

theorem throughThirteen (tree : rooted r p) (ok : V13.Separation.allowed X r p) (h : Fintype.card ι ≤ 13) :
    ∃ T : Finset ι, T.card ≤ 2 ∧
      (∀ j ∈ T, walk X r (p^[4] j) 8) ∧
      ∀ i, walk X r i 4 ∨ ∃ j ∈ T, walk X (p^[4] j) i 4 := by
  obtain ⟨T,sz,_,_,near,cov⟩ := reachCover tree ok 4
  exact ⟨T,by omega,fun j hj => Walk.pad (near j hj) (by omega),cov⟩

end V13.FanCover
#print axioms V13.FanCover.reachCover
#print axioms V13.FanCover.twoRegions
#print axioms V13.FanCover.throughThirteen
