import HeightSides

/-!
A complete cell rule for arbitrary height vectors, all roots and all
parent choices. Two upper tables suffice to split the roots into a
designated label and all other labels.
-/
open V13.Orbit V13.ShortFan V13.Screen
namespace V13.Barrier

structure Certificate (ι : Type) where
  N : ℤ
  low : ι → ℤ
  first : ι → ℤ
  other : ι → ℤ
  hit : ι
  tilt : ι → IP × ℤ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def test (P : ι → IP) (s : ι) (T : Rect) (w : Certificate ι) :=
  let C := table P T
  decide (0 < w.N ∧ w.hit ≠ s) && boundTest C w.low &&
  boundTest C w.first && boundTest C w.other &&
  cannotLeave C w.first w.hit && cannotLeave C w.other s &&
  decide (∀ r, budget P T w.low (w.tilt r).1 w.N (w.tilt r).2 r ≤
    w.N * (if r=s then w.first r else w.other r))

noncomputable section

def impossible {ι : Type} (P : ι → IP) (T : Rect) :=
  ∀ (v : ι → E) (a b c : E) (r : ι) (p : ι → ι), View P v a b → inBox v a b T →
    frame a b c → rooted r p → weak v r p → False

variable {T : Rect} {P : ι → IP} {s : ι} {w : Certificate ι}

theorem oriented (size : 3 ≤ Fintype.card ι) (ok : test P s T w = true)
    {v : ι → E} {a b c : E} {r : ι} {p : ι → ι} (h : View P v a b)
    (mem : inBox v a b T) (fr : frame a b c) (tree : rooted r p) (pass : weak v r p)
    (pos : 0 ≤ ht v c r) : False := by
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨nn,l⟩,A⟩,B⟩,f⟩,g⟩,root⟩ := ok
  obtain ⟨n,h1⟩ := of_decide_eq_true nn
  have nv : 0 < (w.N:ℝ) := by exact_mod_cast n
  have paths := vertical h fr pass mem
  have lo := negative tree paths l pos
  have up := tilted size h mem lo n (w.tilt r).1 (w.tilt r).2 r
  have e := of_decide_eq_true root r
  by_cases eq : r=s
  · subst r
    rw [if_pos rfl] at e
    have q : (budget P T w.low (w.tilt s).1 w.N (w.tilt s).2 s:ℝ) ≤
        w.N*(w.first s:ℝ) := by exact_mod_cast e
    exact blocked tree paths A (by rw [abs_of_nonneg pos];exact (mul_le_mul_iff_right₀ nv).mp (up.trans q)) h1 f
  rw [if_neg eq] at e
  have q : (budget P T w.low (w.tilt r).1 w.N (w.tilt r).2 r:ℝ) ≤
      w.N*(w.other r:ℝ) := by exact_mod_cast e
  exact blocked tree paths B (by rw [abs_of_nonneg pos];exact (mul_le_mul_iff_right₀ nv).mp (up.trans q)) (Ne.symm eq) g

theorem reject (size : 3 ≤ Fintype.card ι) (ok : test P s T w = true) :
    impossible P T := by
  intro v a b c r p h mem fr tree pass
  rcases le_total 0 (ht v c r) with lo|hi
  · exact oriented size ok h mem fr tree pass lo
  exact oriented size ok h mem fr.flip tree pass (by
    rw [ht,inner_neg_left];exact neg_nonneg.mpr hi)

omit [Fintype ι] [DecidableEq ι] in
theorem splitX {a b c d e : ℤ} (left : impossible P ⟨a,e,c,d⟩)
    (right : impossible P ⟨e,b,c,d⟩) : impossible P ⟨a,b,c,d⟩ := by
  intro v x y z r p h mem
  rcases le_total (inner ℝ x (centroid (hull v))) (e:ℝ) with l|l
  · exact left v x y z r p h ⟨mem.1,l,mem.2.2⟩
  exact right v x y z r p h ⟨l,mem.2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem splitY {a b c d e : ℤ} (left : impossible P ⟨a,b,c,e⟩)
    (right : impossible P ⟨a,b,e,d⟩) : impossible P ⟨a,b,c,d⟩ := by
  intro v x y z r p h mem
  rcases le_total (inner ℝ y (centroid (hull v))) (e:ℝ) with l|l
  · exact left v x y z r p h ⟨mem.1,mem.2.1,mem.2.2.1,l⟩
  exact right v x y z r p h ⟨mem.1,mem.2.1,l,mem.2.2.2⟩

end
end V13.Barrier
#print V13.Barrier.test
#print axioms V13.Barrier.oriented
#print axioms V13.Barrier.reject
#print axioms V13.Barrier.splitX
#print axioms V13.Barrier.splitY
