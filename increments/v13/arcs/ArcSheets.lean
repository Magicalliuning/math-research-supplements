import ArcCorner

/-!
Local impossibility and global coverage are separate checks. Both arms of
each cut contain the seam. A single integer test checks both rectangular
subdivisions against the same cut on the original path.

The split between local witnesses and the coverage argument was inspired
by marcusbuffett's A316317 proof, cited in the directory README.
-/
open V13.ShortFan V13.Shell V13.Separation V13.Orbit
namespace V13.Arc

inductive Sheet where
  | tile : Rect → Sheet
  | vertical : ℤ → Sheet → Sheet → Sheet
  | horizontal : ℤ → Sheet → Sheet → Sheet

def equalRect (A B : Rect) :=
  decide (A.xl=B.xl ∧ A.xh=B.xh ∧ A.yl=B.yl ∧ A.yh=B.yh)

def Sheet.test : Sheet → Rect → Bool
  | .tile U,T => equalRect U T && decide (T.xl ≤ T.xh ∧ T.yl ≤ T.yh)
  | .vertical v l r,T => decide (T.xl < v ∧ v < T.xh) &&
      l.test ⟨T.xl,v,T.yl,T.yh⟩ && r.test ⟨v,T.xh,T.yl,T.yh⟩
  | .horizontal v l r,T => decide (T.yl < v ∧ v < T.yh) &&
      l.test ⟨T.xl,T.xh,T.yl,v⟩ && r.test ⟨T.xl,T.xh,v,T.yh⟩

def Sheet.localProofs (d s k : ℕ) : Sheet → Prop
  | .tile U => EmptyCell d s k U
  | .vertical _ l r => Sheet.localProofs d s k l ∧ Sheet.localProofs d s k r
  | .horizontal _ l r => Sheet.localProofs d s k l ∧ Sheet.localProofs d s k r

theorem Sheet.complete {T : Rect} {P : Sheet} {d s k : ℕ} (verified : P.test T = true)
    (rows : P.localProofs d s k) : EmptyCell d s k T := by
  induction P generalizing T with
  | tile U =>
    obtain ⟨l,r,b,t⟩ := T
    obtain ⟨a,c,e,g⟩ := U
    simp only [test,equalRect,Bool.and_eq_true,decide_eq_true_eq] at verified
    obtain ⟨⟨rfl,rfl,rfl,rfl⟩,_⟩ := verified
    exact rows
  | vertical v L R hl hr =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true] at verified
    rw [localProofs] at rows
    exact splitX (hl verified.1.2 rows.1) (hr verified.2 rows.2)
  | horizontal v L R hl hr =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true] at verified
    rw [localProofs] at rows
    exact splitY (hl verified.1.2 rows.1) (hr verified.2 rows.2)

def jointTest (b : ℤ) (early late : Sheet) :=
  decide (b ≤ 0) && early.test (earlyBox b) && late.test (lateBox b)

theorem jointSound {b : ℤ} {early late : Sheet} (test : jointTest b early late = true)
    (one : early.localProofs 3 0 4) (two : late.localProofs 4 0 3) :
    b ≤ 0 ∧ EmptyCell 3 0 4 (earlyBox b) ∧ EmptyCell 4 0 3 (lateBox b) := by
  simp only [jointTest,Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨test.1.1,Sheet.complete test.1.2 one,Sheet.complete test.2 two⟩

theorem jointNine {ι : Type} [Fintype ι] {v : ι → E} {r : ι} {p : ι → ι}
    {L : E →ₗ[ℝ] E} {b : ℤ} {early late : Sheet}
    (test : jointTest b early late = true) (one : early.localProofs 3 0 4)
    (two : late.localProofs 4 0 3) (bx : box v r) (tree : rooted r p)
    (nz : L ≠ 0) (ok : V13.Separation.allowed (observation v L) r p) :
    9 ≤ (Corners (observation v L)).ncard := by
  obtain ⟨neg,a,c⟩ := jointSound test one two
  exact nineFromCells bx tree nz ok neg a c

end V13.Arc
#print axioms V13.Arc.Sheet.complete
#print axioms V13.Arc.jointSound
#print axioms V13.Arc.jointNine
