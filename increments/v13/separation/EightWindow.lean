import BranchWindow
import TransverseMark

/-!
Apply the branch restriction to actual image corners, with arbitrary
unseen source labels. A mark occurring three steps before a deepest label
must have a uniformly nonzero transverse component.
-/
open Set V13.Orbit V13.Separation V13.Shell
noncomputable section
namespace V13.FanCover

variable {ι : Type} {X : ι → E} {r : ι} {A : ℕ → ι} {d : ℕ}

theorem joinPaths {K : Set E} {g x y z : E} {m n : ℕ}
    (a : Walk K g m x y) (b : Walk K g n y z) : Walk K g (m+n) x z := by
  induction a with
  | nil => simpa using b
  | cons h e _ ih =>
    rw [Nat.succ_add]
    exact .cons h e (ih b)

theorem oneComparison {x y : E} {K : Set E} (w : Walk K 0 1 x y) : canStep x y := by
  cases w with
  | cons _ step tail =>
    cases tail
    simpa only [sub_zero] using step

theorem mustUse (nr : X r ≠ 0) (low : V13.Separation.support X 0)
    (w : window X r d (4-d) A) (dd : 2 ≤ d ∧ d ≤ 4) :
    ∃ i, walk X (A d) i 3 ∧ ‖X r‖^2 ≤ -3 * inner ℝ (X r) (X i) := by
  obtain ⟨i,h⟩ := low (X r) r
  rw [real_inner_self_eq_norm_sq] at h
  refine ⟨i,?_,by linarith only [h]⟩
  rcases w.2.2 i with a|⟨t,lt,v⟩
  · exact a
  have earlier := w.2.1 0 t (Nat.zero_le _) lt.le
  rw [w.1,Nat.sub_zero] at earlier
  have short : Walk (hull X) 0 3 (X r) (X i) := Walk.pad (joinPaths earlier v) (by omega)
  linarith only [h,threeAxial short,sq_pos_of_pos (norm_pos_iff.mpr nr)]

theorem requiredMark (nr : X r ≠ 0) (low : V13.Separation.support X 0)
    (w : window X r d (4-d) A) (dd : 2 ≤ d ∧ d ≤ 4) :
    ‖X r‖/3 ≤ ‖X (A d)‖ ∧ ‖X r‖/36 ≤ ‖sideways (X r) (X (A d))‖ ∧
    (0 ≤ axialRatio (X r) (X (A d)) → ‖X r‖/6 ≤ ‖sideways (X r) (X (A d))‖) := by
  obtain ⟨i,back,far⟩ := mustUse nr low w dd
  have pred := w.2.1 0 (d-1) (Nat.zero_le _) (by omega)
  rw [w.1,Nat.sub_zero] at pred
  have endStep := w.2.1 (d-1) d (by omega) le_rfl
  rw [show d-(d-1)=1 by omega] at endStep
  have link := oneComparison endStep
  have short : walk X r (A (d-1)) 3 := Walk.pad pred (by omega)
  have top : ‖X (A d)‖ ≤ ‖X r‖ := (stepRadius link).trans (by simpa using walkRadius short)
  refine ⟨(axialSize nr far).trans (by simpa using walkRadius back),
    transverse nr short link back far,fun sign => nonnegativeSide nr top sign back far⟩

def EightProfile (X : ι → E) (r : ι) :=
  ∃ (d : ℕ) (A : ℕ → ι), (d=2 ∨ d=3 ∨ d=4) ∧ window X r d (4-d) A ∧
      ‖X r‖/3 ≤ ‖X (A d)‖ ∧ ‖X r‖/36 ≤ ‖sideways (X r) (X (A d))‖ ∧
      (0 ≤ axialRatio (X r) (X (A d)) → ‖X r‖/6 ≤ ‖sideways (X r) (X (A d))‖)

variable [Fintype ι]

theorem windowOfCorners {v : ι → E} {p : ι → ι} {L : E →ₗ[ℝ] E}
    (bx : box v r) (tree : rooted r p) (nz : L ≠ 0)
    (ok : V13.Separation.allowed (observation v L) r p)
    (small : (Corners (observation v L)).ncard ≤ 8) :
    ∃ a : Corners (observation v L), a.val = observation v L r ∧
      EightProfile (fun j : Corners (observation v L) => j.val) a := by
  classical
  let Y := observation v L
  have fin : (Corners Y).Finite := (finite_range Y).subset extremePoints_convexHull_subset
  let _ := fin.fintype
  have sz : Fintype.card (Corners Y) ≤ 8 := by rw [fintypeCard_eq_ncard];exact small
  obtain ⟨a,q,eq,t,pass⟩ := recoverCorners tree ok
  let Z := fun j : Corners Y => j.val
  have nr : Z a ≠ 0 := by
    change a.val ≠ 0
    rw [eq]
    exact rootNotFlat bx (radius tree ok) nz
  have same : hull Z = view (hull v) L '' hull v := (cornerHull Y).trans (viewed v L)
  have low : V13.Separation.support Z 0 :=
    cornersSupport (observed (zeroSupport (fullBox bx)) L)
  obtain ⟨b,F,bd,win⟩ := smallWindow (fullBox bx) same nr low t pass sz
  exact ⟨a,eq,b,F,bd,win,requiredMark nr low win (by omega)⟩

end V13.FanCover

#print axioms V13.FanCover.mustUse
#print axioms V13.FanCover.requiredMark
#print axioms V13.FanCover.windowOfCorners
