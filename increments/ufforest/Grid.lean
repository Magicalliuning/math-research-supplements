import Match
namespace ForestWords.Four
variable {V : Type}

lemma addUnder (x y : Vec) (i : Contact) :
    push i (fun j => x j + y j) = fun j => push i x j + push i y j := by
  funext j
  unfold push
  split
  · unfold full
    split <;> first | rfl | ring
  · exact (add_zero _).symm

lemma commuteOn (p : Port → V) (l : List (Edge V)) (i j : Contact) :
    add i (add j (signature p l)) = add j (add i (signature p l)) := by
  simp only [← addSignature]
  funext k
  unfold signature vec
  rw [perm_optional eqEquiv _ (List.Perm.swap _ _ _)]

lemma mixedOn (p : Port → V) (l : List (Edge V)) (i j : Contact) :
    push i (add j (signature p l)) = add j (push i (signature p l)) := by
  let x := signature p l
  funext k
  have a : add j x k + push i (add j x) k = add i x k + push j (add i x) k :=
    congrFun (commuteOn p l i j) k
  have b : push j (add i x) k = push j x k + push j (push i x) k :=
    congrFun (addUnder x (push i x) j) k
  change push i (add j x) k = push i x k + push j (push i x) k
  rw [b] at a
  change x k + push j x k + _ = x k + push i x k + _ at a
  omega

lemma twice (i : Contact) (x : Vec) :
    defect (add i (add i x)) + defect x = 2 * (defect (add i x) + defect (push i x)) := by
  have z : ∀ j : Idx, j = 0 ∨ j = 1 ∨ j = 6 ∨ j = 11 → push i (push i x) j = 0 := by
    rintro j (rfl|rfl|rfl|rfl) <;> fin_cases i <;> rfl
  have h (j : Idx) (p : j = 0 ∨ j = 1 ∨ j = 6 ∨ j = 11) :
      add i (add i x) j = x j + push i x j + push i x j := by
    have b : push i (add i x) j = push i x j + push i (push i x) j :=
      congrFun (addUnder x (push i x) i) j
    rw [z j p,add_zero] at b
    exact congrArg (fun v => add i x j + v) b
  unfold defect
  rw [h 0 (by decide),h 1 (by decide),h 6 (by decide),h 11 (by decide)]
  simp only [add]
  ring

def times (i : Contact) (n : ℕ) (x : Vec) := (add i)^[n] x
def line (x y : Vec) (i : Contact) : Prop :=
  ∀ n : ℕ, n ≤ 2 → defect (times i n x) = defect (times i n y)
def grid (x y : Vec) (i j : Contact) : Prop :=
  ∀ n : ℕ, n ≤ 2 → line (times j n x) (times j n y) i

lemma line0 {x y : Vec} {i : Contact} (h : line x y i) : defect x = defect y := h 0 (by decide)
lemma line1 {x y : Vec} {i : Contact} (h : line x y i) :
    defect (add i x) = defect (add i y) := h 1 (by decide)

lemma lineForced {x y : Vec} {i : Contact} (h : line x y i) :
    defect (push i x) = defect (push i y) := by
  have d : defect (add i (add i x)) = defect (add i (add i y)) := h 2 (by decide)
  linarith only [d,line0 h,line1 h,twice i x,twice i y]

lemma gridRow {x y : Vec} {i j : Contact} (h : grid x y i j) : line x y i := h 0 (by decide)

lemma gridForced (p : Port → V) (l k : List (Edge V)) (i j : Contact)
    (h : grid (signature p l) (signature p k) i j) :
    line (push i (signature p l)) (push i (signature p k)) j := by
  intro n hn
  have a := lineForced (h n hn)
  have comm (t : List (Edge V)) :
      push i (times j n (signature p t)) = times j n (push i (signature p t)) := by
    interval_cases n
    · rfl
    · exact mixedOn p t i j
    · change push i (add j (add j (signature p t))) = add j (add j (push i (signature p t)))
      rw [← addSignature p t j, mixedOn, addSignature, mixedOn]
  rwa [comm l,comm k] at a

lemma gridHigh (p : Port → V) (l k : List (Edge V)) (i j : Contact)
    (h : grid (signature p l) (signature p k) i j) :
    high (signature p l) i j = high (signature p k) i j := by
  have h' := gridForced p l k i j h
  unfold high probe2
  rw [line1 h',line0 h',lineForced h']

end ForestWords.Four
