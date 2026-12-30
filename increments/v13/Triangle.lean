import TenTable
namespace V13.Gram
variable {n : ℕ}

def symm (M : Mat n) := ∀ i j, M i j = M j i

theorem prodSymm (t : Term n) : symm (prod t) := by
  intro i j
  exact add_comm _ _

theorem combineSymm (ts : List (Term n)) (qs : List ℕ) : symm (combine ts qs) := by
  induction ts generalizing qs with
  | nil => intro i j;rfl
  | cons t ts ih =>
    cases qs with
    | nil => intro i j;rfl
    | cons q qs =>
      intro i j
      simp only [combine];rw [prodSymm t i j,ih qs i j]

theorem symm.plus' {A B : Mat n} (a : symm A) (b : symm B) : symm (plus A B) :=
  fun i j => congrArg₂ (·+·) (a i j) (b i j)

theorem symm.scale' {A : Mat n} (a : symm A) (c : ℤ) : symm (scale c A) :=
  fun i j => congrArg (fun t => c*t) (a i j)

theorem symm.minus' {A B : Mat n} (a : symm A) (b : symm B) : symm (minus A B) :=
  a.plus' (b.scale' _)

theorem coneSymm (d : Row n) (t : ℤ) (s : Finset (Fin n)) : symm (cone d t s) := by
  have dia : symm (diag s) := by
    intro i j
    by_cases e : i=j
    · rw [e]
    simp [diag,e,Ne.symm e]
  exact (prodSymm _).plus' (((prodSymm _).plus' dia).scale' t)

theorem fastPivot (r : Fin n) (ts : List (Term n)) (M : Mat n) (qs : List ℕ)
    (sym : symm M) (pass : pivots (plus M (combine ts qs)) = true) :
    positiveGiven r ts M := by
  apply checkPivot _ _ _ qs
  rw [validMatrix,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨sym.plus' (combineSymm ts qs),pass⟩

end V13.Gram

namespace V13.TenTable
open Gram

def isPos (r : N) (ts : List (Term 10)) (f : Finset N → Mat 10) (e : Item) :=
  pivots (plus (f (make r e.1)) (combine ts e.2))

theorem sufficesList (r : N) (ts : List (Term 10)) (f : Finset N → Mat 10)
    (sym : ∀ s, Gram.symm (f s)) (L : List Item) (pass : L.all (isPos r ts f) = true) :
    ∀ e ∈ L, positiveGiven 0 ts (f (make r e.1)) :=
  fun _ he => fastPivot _ _ _ _ (sym _) (List.all_eq_true.mp pass _ he)

end V13.TenTable
