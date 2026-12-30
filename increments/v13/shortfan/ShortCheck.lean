import ShortAxes

/-! Integer tests for a support plane on two sets of starting points. -/
open V13.Shell
namespace V13.ShortFan

abbrev RatPair := ℤ × ℤ
abbrev FourRat := RatPair × RatPair × RatPair × RatPair
abbrev Cert := RatPair × FourRat

def peak (l : Plane) (x y u w : ℤ) := l.1*w*S+u*(l.2.1*x+l.2.2*y)
def band (l : Plane) (x y u v w : ℤ) :=
  decide (0 ≤ peak l x y u w ∧
    v^2*(l.2.1^2+l.2.2^2)*(x^2+y^2) ≤ (peak l x y u w)^2)

def testR (l : Plane) (r : RatPair) :=
  let p := r.1
  let q := r.2
  decide (0 < p ∧ 0 < q ∧ q^2 < 4*p^2) &&
    band l S 0 (p^2*q) (2*p^3) ((4*p^2-q^2)*q)

def testM (l : Plane) (x y : ℤ) (r : RatPair) :=
  let p := r.1
  let q := r.2
  decide (0 < p ∧ 0 < q ∧ 2*q^2 < 4*p^2) &&
    band l x y (p^2*q^2) (p^2*(4*p^2-q^2)) ((8*p^2-4*q^2)*q^2)

def test (T : Rect) (l : Plane) (d : Cert) :=
  testR l d.1 &&
  testM l T.xl T.yl d.2.1 && testM l T.xl T.yh d.2.2.1 &&
  testM l T.xh T.yl d.2.2.2.1 && testM l T.xh T.yh d.2.2.2.2

variable {l : Plane} {n : ℕ} {d : Cert} {T : Rect} {t : RatPair} {x y : ℝ}

theorem ofBand (F : Axes) {i j u v w : ℤ} (p : Cap n u v w)
    (h : band l i j u v w = true) : safe F n l i j := by
  unfold band at h
  have h := of_decide_eq_true h
  unfold peak at h
  exact safeBall F p (by exact_mod_cast h.1) (by exact_mod_cast h.2)

theorem ofRoot (F : Axes) (h : testR l t = true) : safe F 2 l S 0 := by
  rcases t with ⟨p,q⟩
  simp only [testR,Bool.and_eq_true,decide_eq_true_eq] at h
  have cap := capTwo (p:=(p:ℝ)) (q:=(q:ℝ)) (by exact_mod_cast h.1.1)
    (by exact_mod_cast h.1.2.1) (by exact_mod_cast h.1.2.2)
  have v := ofBand F (n:=2) (l:=l) (i:=S) (j:=0) (u:=p^2*q)
    (v:=2*p^3) (w:=(4*p^2-q^2)*q) (by push_cast; exact cap) h.2
  simpa only [Int.cast_zero] using v

theorem ofMark (F : Axes) {i j : ℤ} (h : testM l i j t = true) : safe F 3 l i j := by
  rcases t with ⟨p,q⟩
  simp only [testM,Bool.and_eq_true,decide_eq_true_eq] at h
  have cap := capThree (p:=(p:ℝ)) (q:=(q:ℝ)) (by exact_mod_cast h.1.1)
    (by exact_mod_cast h.1.2.1) (by exact_mod_cast h.1.2.2)
  exact ofBand F (n:=3) (u:=p^2*q^2) (v:=p^2*(4*p^2-q^2)) (w:=(8*p^2-4*q^2)*q^2)
    (by push_cast;exact cap) h.2

theorem both (F : Axes) (ok : T.has x y) (h : test T l d = true) :
    safe F 2 l S 0 ∧ safe F 3 l x y := by
  simp only [test,Bool.and_eq_true] at h
  refine ⟨ofRoot F h.1.1.1.1,wholeRect ok ?_⟩
  exact ⟨ofMark F h.1.1.1.2,ofMark F h.1.1.2,ofMark F h.1.2,ofMark F h.2⟩

end V13.ShortFan
#print axioms V13.ShortFan.ofRoot
#print axioms V13.ShortFan.ofMark
#print axioms V13.ShortFan.both
