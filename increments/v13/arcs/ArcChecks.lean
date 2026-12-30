import ArcScene
import ArcFour

/-! Verify the common supporting planes and the availability of all marks
used by a shell certificate on one closed rectangle. -/
open V13.ShortFan V13.Shell Set V13.FanCover
namespace V13.Arc

abbrev Proof := List Data × FourRat

inductive Center where
  | base
  | tip
  | via (i : ℕ) (left right : Data)

def loc (d : ℕ) (T : Rect) (p : ℤ × ℤ) : Center → Bool
  | .base => decide (p=(1000,0))
  | .tip => hitTest T p.1 p.2
  | .via i u v => decide (i ≤ d ∧ 0 < p.2) &&
    line T d i (0,-p.2,p.1) u && line T d i (-p.2,p.2,1000-p.1) v

def locations (d : ℕ) (T : Rect) : List (ℤ × ℤ) → List Center → Bool
  | [],[] => true
  | p::ps,c::cs => loc d T p c && locations d T ps cs
  | _,_ => false

def along (T : Rect) (d : ℕ) (l : Plane) : ℕ → List Data → Bool
  | j,[] => decide (d ≤ j)
  | j,q::qs => line T d j l q && along T d l (j+1) qs

def atStart (l : Plane) : ℕ → Bool
  | 0 => decide (0 ≤ l.1+l.2.1)
  | 1 => band l S 0 1 1 2
  | _ => false

def atTail (k : ℕ) (T : Rect) (l : Plane) (u : FourRat) :=
  terminalTest l T.xl T.yl u.1 k && terminalTest l T.xl T.yh u.2.1 k &&
  terminalTest l T.xh T.yl u.2.2.1 k && terminalTest l T.xh T.yh u.2.2.2 k

def validRow (d s k : ℕ) (T : Rect) (l : Plane) (p : Proof) :=
  atStart l s && along T d l (s+1) p.1 && atTail k T l p.2

def validList (d s k : ℕ) (T : Rect) : List Plane → List Proof → Bool
  | [],[] => true
  | [l],[] => decide (l=(1,0,0))
  | l::ls,u::us => validRow d s k T l u && validList d s k T ls us
  | _,_ => false

noncomputable section
variable {d s k j : ℕ} {T : Rect} {l : Plane} {p : ℤ × ℤ} {c : Center}
  {ps : List (ℤ × ℤ)} {cs : List Center} {L : List Plane} {U : List Proof} {q : Proof}
  {P : Scene d s k}

theorem atLoc (h : T.has P.x P.y) (test : loc d T p c = true) : P.C.atPoint p.1 p.2 := by
  cases c with
  | base =>
    rw [loc,decide_eq_true_eq] at test
    rw [test];exact P.root
  | tip => exact P.terminal h test
  | via i a b =>
    simp only [loc,Bool.and_eq_true,decide_eq_true_eq] at test
    exact P.forced test.1.1.1 test.1.1.2 (plane (P.route h) test.1.2) (plane (P.route h) test.2)

theorem marked (h : T.has P.x P.y) (test : locations d T ps cs = true) : every P.C ps := by
  induction ps generalizing cs with
  | nil => exact fun _ e => (List.not_mem_nil e).elim
  | cons m ms ih =>
    cases cs with
    | nil => simp [locations] at test
    | cons c cs =>
      rw [locations,Bool.and_eq_true] at test
      intro t ht
      rcases List.mem_cons.mp ht with e|e
      · subst t;exact atLoc h test.1
      exact ih test.2 t e

theorem alongPath {qs : List Data} (h : T.has P.x P.y)
    (test : along T d l j qs = true) : ∀ i, j ≤ i → i < d → 0 ≤ P.F.height l (P.A i) := by
  induction qs generalizing j with
  | nil =>
    rw [along,decide_eq_true_eq] at test
    intros;omega
  | cons u us ih =>
    rw [along,Bool.and_eq_true] at test
    intro i ji hi
    rcases eq_or_lt_of_le ji with rfl|lt
    · exact plane (P.route h) test.1
    exact ih test.2 i lt hi

theorem startSafe (F : Axes) (h : atStart l s = true) : safe F s l S 0 := by
  match s with
  | 0 =>
    rw [atStart,decide_eq_true_eq] at h
    have e : 0 ≤ (l.1:ℝ)+l.2.1 := by exact_mod_cast h
    intro f w
    have constantWalk {a b : E} (p : Walk univ 0 0 a b) : b=a := by cases p;rfl
    have fixed (z) : f z = z := constantWalk (w z)
    rw [fixed,Axes.normDir,F.product,mul_zero,add_zero]
    linarith only [mul_nonneg (mul_nonneg e posS.le) (sq_nonneg ‖F.R‖)]
  | 1 =>
    have g : Cap 1 1 1 2 := scaleBall oneBall (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := ofBand F (n:=1) (u:=1) (v:=1) (w:=2) (l:=l) (i:=S) (j:=0)
      (by norm_num;exact g) h
    simpa only [Int.cast_zero] using c
  | _+2 => simp [atStart] at h

theorem endSafe (F : Axes) {x y : ℝ} {u : FourRat} (h : T.has x y)
    (test : atTail k T l u = true) : safe F k l x y := by
  simp only [atTail,Bool.and_eq_true] at test
  exact wholeRect h ⟨terminalValid F test.1.1.1,terminalValid F test.1.1.2,terminalValid F test.1.2,terminalValid F test.2⟩

theorem supportsRow {D : Scene d s k} (h : T.has D.x D.y) (test : validRow d s k T l q = true) :
    (∀ z ∈ D.K, 0 ≤ Shell.value l (D.C.x z) (D.C.y z)) ∧
    ∀ i ≤ d, inner ℝ (D.F.normDir l) (D.A i) ≤ 3*l.1*‖D.F.R‖^2 := by
  rw [validRow,Bool.and_eq_true,Bool.and_eq_true] at test
  exact D.valid l (startSafe D.F test.1.1) (alongPath h test.1.2) (endSafe D.F h test.2)

theorem supportsAll {D : Scene d s k} (h : T.has D.x D.y) (test : validList d s k T L U = true) :
    D.C.supports L := by
  induction L generalizing U with
  | nil => exact fun _ _ _ m => (List.not_mem_nil m).elim
  | cons l L ih =>
    cases U with
    | nil =>
      cases L with
      | nil =>
        simp only [validList,decide_eq_true_eq] at test
        subst l
        intro z _ p hp
        rw [List.mem_singleton] at hp
        subst p
        norm_num [Shell.value]
      | cons => simp [validList] at test
    | cons u us =>
      rw [validList,Bool.and_eq_true] at test
      intro z hz t ht
      rcases List.mem_cons.mp ht with e|e
      · subst t;exact (supportsRow h test.1).1 z hz
      exact ih test.2 _ hz _ e

theorem voidByVolume (test : validList d s k T L U = true)
    (marks : locations d T ps cs = true)
    (bad : ∀ {K : Set E}, Body K → ∀ {C : Chart K}, C.supports L → every C ps → False) :
    EmptyCell d s k T := by
  intro P h
  exact bad P.body (supportsAll h test) (marked h marks)

theorem unreachable {u : Data} (test : line T d d (-1,0,0) u = true) :
    EmptyCell d s k T := by
  intro P h
  have w := plane (P.route h) test
  norm_num [Axes.height,aff,Axes.normDir,Axes.vec] at w
  exact P.F.nz w

theorem rootReject (test : validRow d s k T l q = true) (large : 3*l.1 < l.2.1) :
    EmptyCell d s k T := by
  intro P h
  have v := (supportsRow h test).2 0 (Nat.zero_le _)
  rw [P.start,Axes.normDir,Axes.vec,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm,P.F.ort,mul_zero,add_zero] at v
  have b := (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr P.F.nz))).mp v
  exact large.not_ge (by exact_mod_cast b)

theorem innerReject {u : Data} (test : validRow d s k T l q = true)
    (opp : line T d j (-(3*l.1)-1,l.2.1,l.2.2) u = true) (le : j ≤ d) :
    EmptyCell d s k T := by
  intro P h
  have v := (supportsRow h test).2 j le
  have w := plane (P.route h) opp
  change 0 ≤ (((-(3*l.1)-1:ℤ):ℝ)*‖P.F.R‖^2 + inner ℝ (P.F.normDir l) (P.A j)) at w
  push_cast at w
  linarith only [v,w,sq_pos_of_pos (norm_pos_iff.mpr P.F.nz)]

end
end V13.Arc
#print axioms V13.Arc.startSafe
#print axioms V13.Arc.supportsAll
#print axioms V13.Arc.voidByVolume
#print axioms V13.Arc.unreachable
#print axioms V13.Arc.rootReject
#print axioms V13.Arc.innerReject
