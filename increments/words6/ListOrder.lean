import Finite
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-! Relate the finite position inequalities to the two-letter projection
of an ordinary list, using counts in each prefix. The definitions of
alternation and uniform representation follow the formulation of
wp-bipartite-graph in lefttosolve2/open-math-agents. -/

namespace Words6.ListWord
variable {V : Type} [DecidableEq V]

def projection (w : List V) (a b : V) := w.filter fun x => decide (x = a ∨ x = b)

def Alternate (w : List V) (a b : V) : Prop :=
  List.IsChain (· ≠ ·) (projection w a b)

def countAt (w : List V) (a : V) (t : ℕ) := (w.take t).count a

def Ahead (w : List V) (a b : V) : Prop :=
  ∀ t, countAt w b t ≤ countAt w a t ∧ countAt w a t ≤ countAt w b t + 1

theorem swap (w : List V) (a b : V) : projection w b a = projection w a b := by
  unfold projection
  congr 1
  funext x
  simp only [or_comm]

theorem ahead_cons {a b c : V} (w : List V) :
    Ahead (c::w) a b ↔
    ∀ t, countAt w b t + (if c=b then 1 else 0) ≤ countAt w a t + (if c=a then 1 else 0) ∧
         countAt w a t + (if c=a then 1 else 0) ≤ countAt w b t + (if c=b then 1 else 0) + 1 := by
  constructor
  · intro h t
    simpa only [countAt,List.take_succ_cons,List.count_cons,beq_iff_eq] using h (t+1)
  · intro h
    rintro (_|t)
    · simp [countAt]
    simpa only [countAt,List.take_succ_cons,List.count_cons,beq_iff_eq] using h t

theorem ahead_iff (w : List V) {a b : V} (ne : a ≠ b) :
    Ahead w a b ↔ List.IsChain (· ≠ ·) (b :: projection w a b) := by
  induction w generalizing a b with
  | nil => simp [Ahead,countAt,projection]
  | cons c w ih =>
    rw [ahead_cons]
    have step : projection (c::w) a b =
        if c = a ∨ c = b then c :: projection w a b else projection w a b := by
      simp [projection,List.filter_cons]
    rw [step]
    by_cases ca : c = a
    · subst c
      simp only [ne,true_or,↓reduceIte,Nat.add_zero,List.isChain_cons_cons]
      rw [and_iff_right ne.symm,← swap w a b, ← ih ne.symm]
      unfold Ahead
      apply forall_congr'
      intro t
      omega
    by_cases cb : c = b
    · subst c
      simp only [ca,or_true,↓reduceIte,Nat.add_zero,List.isChain_cons_cons,ne_eq,
        not_true_eq_false,false_and,iff_false]
      intro h
      have z := (h 0).1
      simp [countAt] at z
    simp only [ca,cb,or_false,↓reduceIte,Nat.add_zero]
    exact ih ne

theorem alternate_iff (w : List V) {a b : V} (ne : a ≠ b) :
    Alternate w a b ↔ Ahead w a b ∨ Ahead w b a := by
  rw [ahead_iff w ne,ahead_iff w ne.symm,swap w a b]
  unfold Alternate
  constructor
  · intro h
    cases e : projection w a b with
    | nil => exact .inl (.singleton b)
    | cons x xs =>
      rw [e] at h
      by_cases t : b = x
      · exact .inr (.cons_cons (ne.trans_eq t) h)
      exact .inl (.cons_cons t h)
  exact fun h => h.elim (fun g => g.tail) (fun g => g.tail)

variable {w : List V} {a b : V} {k : ℕ} {x y : Col}

/-- The first t letters contain the occurrence of rank i exactly when
its position is less than t. Ranks and positions both start at zero. -/
structure Chart (w : List V) (a : V) (k : ℕ) (x : Col) : Prop where
  size : w.count a = k
  rank : ∀ i : Fin k, ∀ t, x i.val < t ↔ i.val < countAt w a t

theorem Chart.le (h : Chart w a k x) (t : ℕ) : countAt w a t ≤ k :=
  h.size ▸ (List.take_sublist t w).count_le a

theorem starts {a b : V} (p : Chart w a k x) (q : Chart w b k y) (d : Apart k x y) :
    Starts k x y ↔ Ahead w a b := by
  constructor
  · intro h t
    constructor
    · by_contra! e
      let i : Fin k := ⟨countAt w a t,lt_of_lt_of_le e (q.le t)⟩
      exact (lt_irrefl _) ((p.rank i t).mp (lt_trans (h i).1 ((q.rank i t).mpr e)))
    · by_contra! e
      let i : Fin k := ⟨countAt w b t,by have := p.le t; omega⟩
      have hi : i.val+1 < k := lt_of_lt_of_le e (p.le t)
      have l := (p.rank ⟨i.val+1,hi⟩ t).mpr e
      exact (lt_irrefl _) ((q.rank i t).mp (lt_trans ((h i).2 hi) l))
  · intro h i
    constructor
    · have e := (q.rank i (y i.val+1)).mp (Nat.lt_succ_self _)
      have l := (p.rank i _).mpr (lt_of_lt_of_le e (h _).1)
      exact lt_of_le_of_ne (Nat.le_of_lt_succ l) (d i i)
    intro hi
    let j : Fin k := ⟨i.val+1,hi⟩
    have e := (p.rank j (x j.val+1)).mp (Nat.lt_succ_self _)
    have g := (h (x j.val+1)).2
    have l := (q.rank i (x j.val+1)).mpr (by dsimp [j] at e g ⊢; omega)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ l) (d j i).symm

theorem charts_alt (p : Chart w a k x) (q : Chart w b k y) (ne : a ≠ b)
    (d : Apart k x y) : Alternates k x y ↔ Alternate w a b :=
  (or_congr (starts p q d) (starts q p (fun i j => (d j i).symm))).trans
    (alternate_iff w ne).symm

#print axioms charts_alt
end Words6.ListWord
