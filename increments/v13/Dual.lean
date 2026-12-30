import Certificate

open V13.Partition
noncomputable section
namespace V13.Gram
variable {n : ℕ}

def rejected (r : Fin n) (ts : List (Term n)) :=
  ∀ v : Fin n → E, Body (hull v) → centerLabel v r ≠ 0 →
    (∀ t ∈ ts, signed (centerLabel v) t) → False

def cornerTest (d : Row n) (r : Fin n) := prod (d,one r)

def baseTest (d : Row n) (t : ℤ) (H : Mat n) (S : Finset (Fin n)) := minus (cone d t S) H

def corrected (d : Row n) (t : ℤ) (H : Mat n) (T : Finset (Fin n)) (z : Row n)
    (q : Fin n) (D : Mat n) (S : Finset (Fin n)) :=
  if S = T then plus (baseTest d t H S) (minus (cornerTest z q) D) else baseTest d t H S

theorem cornerEq (X : Fin n → E) (d : Row n) (i : Fin n) :
    form X (cornerTest d i) = 2*inner ℝ (lin X d) (X i) := by
  rw [cornerTest,value];simp

theorem single (r : Fin n) (ts : List (Term n)) (d : Row n)
    (tests : ∀ s : Finset (Fin n), s.card = 4 → r ∈ s →
      positiveGiven r ts (prod (d,characteristic s))) : rejected r ts := by
  classical
  intro v h nz ok
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have m := fractionSum h r
  rw [tsum_fintype] at m
  have ne : (Finset.univ : Finset (Cells v r)).Nonempty := by
    by_contra! emp
    rw [emp,Finset.sum_empty] at m
    exact zero_ne_one m
  have q := sumField h r (lin (centerLabel v) d)
  rw [tsum_fintype] at q
  apply (ne_of_gt (Finset.sum_pos (s:= Finset.univ) _ ne)) q
  intro s _
  have test := tests _ s.property.2.2 s.property.1 _ nz ok
  unfold positive at test
  rw [value] at test
  simp only [charSum] at test
  exact mul_pos (div_pos (cellBody s).pos h.pos) (by linarith only [test])

theorem double (r p : Fin n) (ts : List (Term n)) (d e : Row n)
    (t : ℤ) (A B : Mat n)
    (start : positiveGiven r ts (plus A B))
    (first : ∀ s : Finset (Fin n), s.card = 4 → r ∈ s → positiveGiven r ts (baseTest d t A s))
    (second : ∀ s : Finset (Fin n), s.card = 4 → p ∈ s → positiveGiven r ts (baseTest e (-t) B s)) :
    rejected r ts := by
  intro v h nz ok
  let X := centerLabel v
  have a := start X nz ok
  unfold positive at a
  rw [addForm] at a
  apply a.not_ge
  apply twoFans h r p (lin X d) (lin X e) (t:ℝ)
  · intro s c y
    have z := first s c y X nz ok
    rw [positive,baseTest,subForm,coneForm] at z
    exact (sub_pos.mp z).le
  · intro s c y
    have z := second s c y X nz ok
    rw [positive,baseTest,subForm,coneForm,Int.cast_neg] at z
    exact (sub_pos.mp z).le

theorem special (r p q : Fin n) (ts : List (Term n)) (d e z : Row n)
    (t : ℤ) (A B C D : Mat n) (T : Finset (Fin n)) (has : r ∈ T)
    (start : positiveGiven r ts (plus (plus (plus A B) C) D))
    (low : ∀ i ∈ T, positiveGiven r ts (minus (cornerTest z i) D))
    (high : ∀ i ∈ T, positiveGiven r ts (minus (scale (-1) (cornerTest z i)) C))
    (first : ∀ s : Finset (Fin n), s.card = 4 → r ∈ s →
      positiveGiven r ts (corrected d t A T z q D s))
    (second : ∀ s : Finset (Fin n), s.card = 4 → p ∈ s →
      positiveGiven r ts (baseTest e (-t) B s)) :
    rejected r ts := by
  intro v h nz ok
  let X := centerLabel v
  have a := start X nz ok
  unfold positive at a
  rw [addForm,addForm,addForm] at a
  apply a.not_ge
  refine compensated h r p q (lin X d) (lin X e) (lin X z) (t:ℝ)
    (form X A) (form X B) (form X C) (form X D) T has ?_ ?_ ?_ ?_
  · intro i hi
    have l := low i hi X nz ok
    rw [positive,subForm,cornerEq] at l
    exact (sub_pos.mp l).le
  · intro i hi
    have l := high i hi X nz ok
    rw [positive,subForm,scaleForm,cornerEq,Int.cast_neg,Int.cast_one] at l
    change 2 * inner ℝ (lin X z) (X i) ≤ -form X C
    linarith only [l]
  · intro s c y
    have b := first s c y X nz ok
    change form X A ≤ expr X (lin X d) t s + if s = T then 2*inner ℝ (lin X z) (X q) - form X D else 0
    rw [positive,corrected] at b
    by_cases st : s=T
    · rw [if_pos st,addForm,baseTest,subForm,coneForm,subForm,cornerEq] at b
      rw [if_pos st];linarith only [b]
    · rw [if_neg st,baseTest,subForm,coneForm] at b
      rw [if_neg st,add_zero]
      exact (sub_pos.mp b).le
  · intro s c y
    have b := second s c y X nz ok
    rw [positive,baseTest,subForm,coneForm,Int.cast_neg] at b
    exact (sub_pos.mp b).le

end V13.Gram
