import MarkedReach

/-! A bound for a whole convex hull from the short walks in a marked cover. -/
open Set V13.Orbit V13.Separation
noncomputable section
namespace V13.FanCover

variable {ι : Type} {X : ι → E} {r i j : ι} {p : ι → ι} {k : ℕ}

def envelope (k : ℕ) (u A : E) (q : ℝ) :=
  ∀ a b c, Bound k a b c → q ≤ a*‖A‖^2+b*inner ℝ u A+c*‖u‖^2

theorem walkEnvelope (h : walk X i j k) (u : E) :
    envelope k u (X i) (inner ℝ u (X j)) := by
  intro a b c test
  have w := test h (-u)
  rw [sub_zero,sub_zero,norm_neg,inner_neg_left,inner_neg_left] at w
  linarith only [w]

theorem envelope.mono {u A : E} {q q' : ℝ} (h : envelope k u A q) (le : q' ≤ q) :
    envelope k u A q' := fun a b c test => le.trans (h a b c test)

variable [Fintype ι]

theorem viaCorner {x : E} (r : ι) (hx : x ∈ hull X) (u : E) :
    ∃ i, inner ℝ u x ≤ inner ℝ u (X i) := by
  obtain ⟨j,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => inner ℝ u (X i))
    ⟨r,Finset.mem_univ _⟩
  have le (i) : 0 ≤ aff (inner ℝ u (X j)) (-u) (X i) := by
    rw [aff,inner_neg_left]
    linarith only [hi i (Finset.mem_univ i)]
  have q := affHull le x hx
  rw [aff,inner_neg_left] at q
  exact ⟨j,by linarith only [q]⟩

variable [DecidableEq ι]

theorem universalCover (tree : rooted r p) (ok : V13.Separation.allowed X r p) (k : ℕ) :
    ∃ T : Finset ι, T.card*(k+1) < Fintype.card ι ∧
      (∀ j ∈ T, walk X r j (Fintype.card ι-1-k)) ∧
      ∀ (u x : E), x ∈ hull X → ∃ i ∈ insert r T, envelope k u (X i) (inner ℝ u x) := by
  obtain ⟨S,sz,_,_,near,cov⟩ := reachCover tree ok k
  let T := S.image (p^[k])
  refine ⟨T,lt_of_le_of_lt (Nat.mul_le_mul_right _ Finset.card_image_le) sz,?_,?_⟩
  · intro j hj
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hj
    exact near _ h
  intro u x hx
  obtain ⟨j,hi⟩ := viaCorner r hx u
  rcases cov j with a|⟨s,hs,w⟩
  · exact ⟨r,Finset.mem_insert_self _ _,(walkEnvelope a u).mono hi⟩
  exact ⟨p^[k] s,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs),
    (walkEnvelope w u).mono hi⟩

theorem noMoreThanEight (tree : rooted r p) (ok : V13.Separation.allowed X r p) (h : Fintype.card ι ≤ 8) :
    ∃ b, walk X r b 4 ∧ ∀ (u x : E), x ∈ hull X →
      envelope 3 u (X r) (inner ℝ u x) ∨ envelope 3 u (X b) (inner ℝ u x) := by
  obtain ⟨b,near,cov⟩ := twoRegions tree ok h
  refine ⟨b,near,fun u x hx => ?_⟩
  obtain ⟨j,hj⟩ := viaCorner r hx u
  exact (cov j).imp (fun w => (walkEnvelope w u).mono hj) (fun w => (walkEnvelope w u).mono hj)

theorem support13 (tree : rooted r p) (ok : V13.Separation.allowed X r p) (h : Fintype.card ι ≤ 13) :
    ∃ T : Finset ι, T.card ≤ 2 ∧
      (∀ j ∈ T, walk X r j 8) ∧
      ∀ (u x : E), x ∈ hull X → ∃ i ∈ insert r T, envelope 4 u (X i) (inner ℝ u x) := by
  obtain ⟨T,sz,near,cert⟩ := universalCover tree ok 4
  exact ⟨T,by omega,fun j hj => Walk.pad (near j hj) (by omega),cert⟩

end V13.FanCover
#print axioms V13.FanCover.walkEnvelope
#print axioms V13.FanCover.universalCover
#print axioms V13.FanCover.noMoreThanEight
#print axioms V13.FanCover.support13
