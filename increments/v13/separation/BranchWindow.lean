import ObservedEscape
import Spine
import WalkLens

/-!
Window about a point three steps before the end of a deepest branch.
Earlier exits inherit a budget from the number of labels outside the
branch and the intermediate points are coupled to the very same mark.
-/
open V13.Orbit V13.Separation V13.Shell Set
noncomputable section
namespace V13.FanCover
variable {ι : Type} [Fintype ι] {X : ι → E} {r : ι} {p : ι → ι}
  {K : Set E} {L : E →ₗ[ℝ] E}

def window (X : ι → E) (r : ι) (d m : ℕ) (A : ℕ → ι) :=
  A 0 = r ∧
  (∀ i j, i ≤ j → j ≤ d → walk X (A i) (A j) (j-i)) ∧
  (∀ i, walk X (A d) i 3 ∨ ∃ t < d, walk X (A t) i m)

theorem terminal (h : Body K) (same : hull X = view K L '' K) (nz : X r ≠ 0)
    (low : V13.Separation.support X 0) (tree : rooted r p) (ok : V13.Separation.allowed X r p) :
    ∃ (d : ℕ) (A : ℕ → ι), 2 ≤ d ∧ d+4 ≤ Fintype.card ι ∧
      window X r d (Fintype.card ι - (d+4)) A := by
  obtain ⟨A,b,root,sz,between,cov⟩ := withSpine tree ok
  obtain ⟨i,far⟩ := liftedFour h same nz low
  have high : 5 ≤ b := by
    by_contra! bad
    rcases cov 0 (Nat.zero_le _) i with w|⟨j,hj,_⟩
    · rw [root] at w
      exact far (Walk.pad w (by omega))
    omega
  let d := b-3
  refine ⟨d,A,by unfold d;omega,by unfold d;omega,root,
    fun i j le up => between _ _ le (by unfold d at up;omega),fun i => ?_⟩
  have q := cov d (by unfold d;omega) i
  rw [show b-d=3 by unfold d;omega,show Fintype.card ι-1-b=Fintype.card ι-(d+4) by
    unfold d;omega] at q
  exact q

theorem smallWindow (h : Body K) (same : hull X = view K L '' K) (nz : X r ≠ 0)
    (low : V13.Separation.support X 0) (tree : rooted r p) (ok : V13.Separation.allowed X r p)
    (small : Fintype.card ι ≤ 8) :
    ∃ (d : ℕ) (A : ℕ → ι), (d=2 ∨ d=3 ∨ d=4) ∧ window X r d (4-d) A := by
  obtain ⟨d,A,lo,hi,root,path,cov⟩ := terminal h same nz low tree ok
  refine ⟨d,A,by omega,root,path,fun i => ?_⟩
  rcases cov i with w|⟨t,lt,w⟩
  · exact Or.inl w
  exact Or.inr ⟨t,lt,Walk.pad w (by omega)⟩

omit [Fintype ι] in
theorem window.intermediateBound {d m t : ℕ} {A : ℕ → ι} (win : window X r d m A) (le : t ≤ d)
    {a b q s l : ℝ} (left : shell t b q) (right : shell (d-t) a s)
    (nn : 0 ≤ l) (pos : 0 < curvature a s l) :
    ‖curvature a s l • X (A t)-offset (X r) (X (A d)) b a l‖^2 ≤
      ‖offset (X r) (X (A d)) b a l‖^2-curvature a s l*((b^2-q)*‖X r‖^2+l*‖X (A d)‖^2) := by
  have first := win.2.1 0 t (Nat.zero_le _) le
  rw [win.1,Nat.sub_zero] at first
  exact intermediate first (win.2.1 _ _ le le_rfl) left right nn pos

theorem window.supportBound {d m : ℕ} {A : ℕ → ι} (win : window X r d m A) (u z : E)
    (mem : z ∈ hull X) : envelope 3 u (X (A d)) (inner ℝ u z) ∨
      ∃ t < d, envelope m u (X (A t)) (inner ℝ u z) := by
  obtain ⟨i,le⟩ := viaCorner r mem u
  rcases win.2.2 i with w|⟨t,lt,w⟩
  · exact Or.inl ((walkEnvelope w u).mono le)
  exact Or.inr ⟨t,lt,(walkEnvelope w u).mono le⟩

end V13.FanCover
#print axioms V13.FanCover.terminal
#print axioms V13.FanCover.smallWindow
#print axioms V13.FanCover.window.intermediateBound
#print axioms V13.FanCover.window.supportBound
