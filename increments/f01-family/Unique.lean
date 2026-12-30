import OMAStatements.S_oeis_a284024

namespace F01

/-- The only required initial data for the order-eleven tail start at 22. -/
def Law (u v w p q r s : ℚ) (f : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 33 ≤ n → (f n : ℚ) =
    u*f (n-1) - v*f (n-2) + w*f (n-3) + p*f (n-8) -
    q*f (n-9) + r*f (n-10) - s*f (n-11)

theorem unique {u v w p q r s : ℚ} {f g : ℕ → ℤ}
    (hf : Law u v w p q r s f) (hg : Law u v w p q r s g)
    (h : ∀ i, 22 ≤ i → i < 33 → f i = g i) :
    ∀ n, 22 ≤ n → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n < 33
    · exact h n hn small
    have eq (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ 11) :
        f (n-j) = g (n-j) := ih _ (by omega) (by omega)
    apply Int.cast_injective (α := ℚ)
    rw [hf n (by omega), hg n (by omega), eq 1 (by decide) (by decide),
      eq 2 (by decide) (by decide), eq 3 (by decide) (by decide),
      eq 8 (by decide) (by decide), eq 9 (by decide) (by decide),
      eq 10 (by decide) (by decide), eq 11 (by decide) (by decide)]

open OMA.S_oeis_a284024 in
theorem recover24 (h : type_of% @OMA.S_oeis_a284024.main) (g : ℕ → ℤ)
    (hg : Law 1 1 1 100000000 100000000 100000000 100000000 g)
    (seed : ∀ i, 22 ≤ i → i < 33 → a i = g i) :
    ∀ n, 22 ≤ n → a n = g n :=
  unique (by simpa only [Law, one_mul] using h.1) hg seed

end F01
#print axioms F01.unique
#print axioms F01.recover24
