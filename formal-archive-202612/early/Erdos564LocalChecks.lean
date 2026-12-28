import Mathlib.Tactic

namespace Erdos564LocalChecks

variable {A : Type*} [AddCommGroup A]

/-- The sum of differences in at most `budget` variables, based at all zeros.
Every input at which `f` is read has at most `budget` true bits. -/
def expand : ℕ → ℕ → (List Bool → A) → A
  | 0, _, f => f []
  | n+1, 0, f => expand n 0 (fun xs => f (false :: xs))
  | n+1, b+1, f =>
    expand n (b+1) (fun xs => f (false :: xs)) +
    expand n b (fun xs => f (true :: xs) - f (false :: xs))

private theorem expand_zero (n budget : ℕ) :
    expand n budget (fun _ => (0 : A)) = 0 := by
  induction n generalizing budget with
  | zero => rfl
  | succ n ih => cases budget <;> simp [expand, ih]

/-- If the observable only reads positions marked true in `flags`, the sparse
expansion recovers its value with every marked position active. -/
theorem sparse_recovery (flags : List Bool) (budget : ℕ) (f : List Bool → A)
    (hb : flags.count true ≤ budget) :
    expand flags.length budget (fun xs => f (flags.zipWith (· && ·) xs)) = f flags := by
  induction flags generalizing budget f with
  | nil => rfl
  | cons bit flags ih =>
    cases bit <;> cases budget with
    | zero =>
      simp_all [expand, List.zipWith] <;> exact ih 0 (fun xs => f (false :: xs))
    | succ b =>
      simp only [List.length_cons, expand, List.zipWith, Bool.false_and, Bool.true_and]
      first
      | simp only [sub_self, expand_zero, add_zero]
        exact ih _ (fun xs => f (false :: xs)) (by simpa using hb)
      | have ht : flags.count true ≤ b := by simpa using hb
        rw [ih (b+1) (fun xs => f (false :: xs)) (by omega),
          ih b (fun xs => f (true :: xs) - f (false :: xs)) ht]
        abel

end Erdos564LocalChecks
