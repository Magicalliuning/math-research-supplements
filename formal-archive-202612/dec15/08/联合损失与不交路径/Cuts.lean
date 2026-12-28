import Std

/- Arithmetic and cut bookkeeping. The graph decomposition and Gallai's
   disjoint-path theorem are used in the written argument. -/
namespace TuzaCuts

structure Piece where
  marks : Nat
  slack : Nat
  loss : Nat
  bound : 2 * loss ≤ marks + slack

def marksCost (xs : List Piece) : Nat := (xs.map (fun p => p.marks / 2)).sum
def slackSum (xs : List Piece) : Nat := (xs.map Piece.slack).sum
def lossSum (xs : List Piece) : Nat := (xs.map Piece.loss).sum
def rebate (xs : List Piece) : Nat :=
  (xs.map (fun p => (p.slack + 1 - p.marks % 2) / 2)).sum

theorem combine (xs : List Piece) :
    lossSum xs + rebate xs ≤ marksCost xs + slackSum xs := by
  induction xs with
  | nil => simp [lossSum, rebate, marksCost, slackSum]
  | cons p xs ih =>
    have hp := p.bound
    simp only [lossSum, rebate, marksCost, slackSum, List.map_cons,
      List.sum_cons] at *
    omega

/-- neg = 1 in a minimal failure, 0 in the nonnegative-slack case.
    pos = initial nonnegative slack, 0 in a minimal failure.
    The x contracted cut vertices expand to x + 2 * pins resources. -/
theorem cut_bound (xs : List Piece)
    (base after full pins x pos neg tau tauAfter : Nat)
    (init : 2 * base + neg = tau + pos)
    (parts : 2 * after = tauAfter + slackSum xs)
    (buy : tau ≤ x + 2 * pins + tauAfter)
    (append : after + pins ≤ base)
    (feasible : base ≤ full + (base - (after + pins)) + lossSum xs)
    (full_le : full ≤ base) :
    base - full + (base - (after + pins)) + rebate xs + neg ≤
      pos + x + marksCost xs := by
  have h := combine xs
  omega

/-- Equality for a tight system and a minimum cut forces each component
    with nonzero slack to have exactly one slack unit and odd mark count. -/
theorem equality_shape (xs : List Piece) (h : rebate xs = 0) :
    ∀ p ∈ xs, p.slack = 0 ∨ (p.slack = 1 ∧ p.marks % 2 = 1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h0 : (a.slack + 1 - a.marks % 2) / 2 + rebate xs = 0 := by
      simpa only [rebate, List.map_cons, List.sum_cons] using h
    intro p hp
    rcases List.mem_cons.mp hp with ha | hx
    · subst p
      omega
    · exact ih (by omega) p hx

/-- A cut attaining Gallai's formula for old marks also bounds new marks.
    In the same components we may add one mark to any even part at no cost.
    Fresh marks on the cut itself do not enter the list. -/
theorem even_extension (xs : List (Nat × Nat))
    (safe : ∀ p ∈ xs, p.2 = 0 ∨ (p.2 = 1 ∧ p.1 % 2 = 0)) :
    (xs.map (fun p => (p.1 + p.2) / 2)).sum =
    (xs.map (fun p => p.1 / 2)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := safe a (by simp)
    have h := ih (fun p hp => safe p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons, h]
    omega

#print axioms combine
#print axioms cut_bound
#print axioms equality_shape
#print axioms even_extension
end TuzaCuts
