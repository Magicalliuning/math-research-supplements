import BoxAudit
import Minimum

open Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι}

def rooted (r : ι) (p : ι → ι) :=
  ∃ rank : ι → ℕ, ∀ i, i ≠ r → rank (p i) < rank i

def weak (v : ι → E) (r : ι) (p : ι → ι) :=
  ∀ i, i ≠ r → 0 ≤ slack v p i

theorem rootUnique (paths : rooted r p) (ok : weak v r p)
    (A : Set ι) (ne : A.Nonempty) (closed : ∀ i ∈ A, ∀ j, blocked (centroid (hull v))
      (v i) (v j) → j ∈ A) : r ∈ A := by
  obtain ⟨rank,down⟩ := paths
  have fromHere (n : ℕ) (i : ι) (hi : i ∈ A) (le : rank i ≤ n) : r ∈ A := by
    induction n generalizing i with
    | zero =>
      by_cases h : i=r
      · exact h ▸ hi
      exact (Nat.not_lt_zero _ ((down i h).trans_le le)).elim
    | succ n ih =>
      by_cases h : i=r
      · exact h ▸ hi
      exact ih _ (closed i hi _ (ok i h)) (Nat.le_of_lt_succ ((down i h).trans_le le))
  obtain ⟨i,hi⟩ := ne
  exact fromHere _ i hi le_rfl

variable [Fintype ι]

theorem trueCount (h : Body (hull v)) (paths : rooted r p) (ok : weak v r p) :
    ∃ m ≤ Fintype.card ι, attainable m := by
  have mono : ∃! x, unstable (hull v) (centroid (hull v)) x := by
    apply (cuts_iff h).mpr
    rintro s pack' _ ⟨A,B,dis,a,b⟩
    have reach (C : Set ι) (c : sink v s C) : r ∈ C := by
      apply rootUnique paths ok _ c.1
      intro i hi j step
      exact c.2 i hi j (fun _ hk => budget_of_mean h (affHull hk)
        ((affBlock _).mpr step) s pack')
    exact Set.disjoint_left.mp dis (reach A a) (reach B b)
  obtain ⟨m,le,w,H,e⟩ := strip h
  exact ⟨m,le,w,H,H.body.inside,by rw [e];exact mono⟩

theorem fullBox (b : box v r) : Body (hull v) := by
  apply fullBody
  have hx : Tet.X = axis 0 := by ext i;fin_cases i <;> simp [axis,Tet.X,Tet.pt]
  have hy : Tet.Y = axis 1 := by ext i;fin_cases i <;> simp [axis,Tet.Y,Tet.pt]
  have hz : Tet.Z = axis 2 := by ext i;fin_cases i <;> simp [axis,Tet.Z,Tet.pt]
  apply Tet.refFull.mono
  apply interior_mono
  apply convexHull_mono
  simp only [hx,hy,hz,insert_subset_iff,singleton_subset_iff]
  exact ⟨⟨r,b.1⟩,b.2.1 _,b.2.1 _,b.2.1 _⟩

theorem failMetric (none : ¬excludes v r p) :
    ∃ z ∈ positiveMetrics, ∀ i, i ≠ r → testRow v p i z ≤ 0 := by
  classical
  let T := Finset.univ.erase r
  have neq (i) : i ∈ T ↔ i ≠ r := by simp [T]
  by_contra no
  have fail : ¬∃ z ∈ positiveMetrics, Halfspace.accepts T (testRow v p) z :=
    fun ⟨z,hz,ok⟩ => no ⟨z,hz,fun i n => ok _ ((neq i).mpr n)⟩
  obtain ⟨s,sub,size,q,nn,strict⟩ := eitherMetric fail
  apply none
  refine ⟨s,q,size,fun i hi => ⟨(neq i).mp (sub hi),nn i hi⟩,?_,testToRay strict⟩
  simpa only [testRow,eyePair] using strict eye positiveEye

theorem recover (b : box v r) (paths : rooted r p) (none : ¬excludes v r p) :
    ∃ m ≤ Fintype.card ι, attainable m := by
  obtain ⟨z,pos,ok⟩ := failMetric none
  obtain ⟨L,eq⟩ := fullFactor pos
  have body := fullBox b
  have full : Body (hull (L ∘ v)) := by
    apply fullBody
    rw [linearHull]
    change (interior (L.toContinuousLinearEquiv.toHomeomorph '' hull v)).Nonempty
    rw [← Homeomorph.image_interior]
    exact body.full.image _
  apply trueCount full paths
  intro i n
  rw [slack,spoke,linearHull,linearCentroid body,Function.comp_apply,Function.comp_apply,
    ← map_sub,← map_sub,show v (p i)-v i = -(v i-v (p i)) by abel,map_neg,inner_neg_right,eq]
  exact neg_nonneg.mpr (ok i n)

end V13.Orbit
